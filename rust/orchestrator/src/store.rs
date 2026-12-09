//! Persistent mathematical knowledge graph ("Noosphere").
//!
//! Storage is a single, versioned JSON document plus an append-only JSONL
//! audit journal. Writes are atomic (temp file + rename), so a crash cannot
//! leave a half-written graph. No external database is required: the artefact
//! is diffable, portable, and auditable by hand.

use crate::json::{Json, JsonError};
use crate::model::{normalize_statement, Edge, Kind, Node, Relation, Revision, Status};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fs;
use std::io::Write as _;
use std::path::{Path, PathBuf};

#[derive(Debug)]
pub enum StoreError {
    Io(std::io::Error),
    Json(JsonError),
    DuplicateId(String),
    DuplicateStatement { kind: Kind, statement: String },
    UnknownNode(String),
    UnknownEndpoint(String),
    IllegalTransition { from: Status, to: Status },
    MissingFormalStatement(String),
    MissingProofArtifact(String),
    Corrupt(String),
}

impl std::fmt::Display for StoreError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            StoreError::Io(e) => write!(f, "io error: {e}"),
            StoreError::Json(e) => write!(f, "json error: {e}"),
            StoreError::DuplicateId(id) => write!(f, "duplicate node id: {id}"),
            StoreError::DuplicateStatement { kind, statement } => {
                write!(f, "duplicate {} statement: {statement}", kind.tag())
            }
            StoreError::UnknownNode(id) => write!(f, "unknown node: {id}"),
            StoreError::UnknownEndpoint(id) => write!(f, "edge endpoint does not exist: {id}"),
            StoreError::IllegalTransition { from, to } => {
                write!(
                    f,
                    "illegal epistemic transition: {} -> {}",
                    from.tag(),
                    to.tag()
                )
            }
            StoreError::MissingFormalStatement(id) => {
                write!(
                    f,
                    "node {id} cannot be marked verified without a formal statement"
                )
            }
            StoreError::MissingProofArtifact(id) => {
                write!(
                    f,
                    "node {id} cannot be marked verified without a proof artifact"
                )
            }
            StoreError::Corrupt(msg) => write!(f, "corrupt graph: {msg}"),
        }
    }
}

impl std::error::Error for StoreError {}

impl From<std::io::Error> for StoreError {
    fn from(e: std::io::Error) -> Self {
        StoreError::Io(e)
    }
}

impl From<JsonError> for StoreError {
    fn from(e: JsonError) -> Self {
        StoreError::Json(e)
    }
}

pub type Result<T> = std::result::Result<T, StoreError>;

pub const SCHEMA_VERSION: i128 = 1;

#[derive(Clone, Debug, Default)]
pub struct Graph {
    pub nodes: Vec<Node>,
    pub edges: Vec<Edge>,
}

impl Graph {
    pub fn to_json(&self) -> Json {
        Json::obj()
            .with("schema_version", Json::int(SCHEMA_VERSION))
            .with("nodes", Json::arr(self.nodes.iter().map(|n| n.to_json())))
            .with("edges", Json::arr(self.edges.iter().map(|e| e.to_json())))
    }

    pub fn from_json(v: &Json) -> Result<Graph> {
        let obj = v
            .as_obj()
            .ok_or_else(|| StoreError::Corrupt("graph root must be object".into()))?;
        let version = obj
            .get("schema_version")
            .and_then(|x| x.as_i128())
            .ok_or_else(|| StoreError::Corrupt("missing schema_version".into()))?;
        if version != SCHEMA_VERSION {
            return Err(StoreError::Corrupt(format!(
                "unsupported schema version {version} (expected {SCHEMA_VERSION})"
            )));
        }
        let nodes = obj
            .get("nodes")
            .and_then(|x| x.as_arr())
            .ok_or_else(|| StoreError::Corrupt("missing nodes".into()))?
            .iter()
            .map(Node::from_json)
            .collect::<std::result::Result<Vec<_>, _>>()
            .map_err(StoreError::Corrupt)?;
        let edges = obj
            .get("edges")
            .and_then(|x| x.as_arr())
            .ok_or_else(|| StoreError::Corrupt("missing edges".into()))?
            .iter()
            .map(Edge::from_json)
            .collect::<std::result::Result<Vec<_>, _>>()
            .map_err(StoreError::Corrupt)?;
        Ok(Graph { nodes, edges })
    }
}

pub struct Store {
    dir: PathBuf,
    graph: Graph,
}

impl Store {
    pub fn open(dir: impl AsRef<Path>) -> Result<Store> {
        let dir = dir.as_ref().to_path_buf();
        fs::create_dir_all(&dir)?;
        let path = dir.join("graph.json");
        let graph = if path.exists() {
            let text = fs::read_to_string(&path)?;
            let json = Json::parse(&text)?;
            Graph::from_json(&json)?
        } else {
            Graph::default()
        };
        Ok(Store { dir, graph })
    }

    pub fn dir(&self) -> &Path {
        &self.dir
    }

    pub fn graph(&self) -> &Graph {
        &self.graph
    }

    pub fn graph_mut(&mut self) -> &mut Graph {
        &mut self.graph
    }

    pub fn save(&self) -> Result<()> {
        let path = self.dir.join("graph.json");
        let tmp = self.dir.join("graph.json.tmp");
        fs::write(&tmp, self.graph.to_json().to_pretty())?;
        if path.exists() {
            fs::remove_file(&path)?;
        }
        fs::rename(&tmp, &path)?;
        Ok(())
    }

    fn audit(&self, event: Json) -> Result<()> {
        let path = self.dir.join("events.jsonl");
        let mut f = fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(path)?;
        writeln!(f, "{event}")?;
        Ok(())
    }

    pub fn events(&self) -> Result<Vec<Json>> {
        let path = self.dir.join("events.jsonl");
        if !path.exists() {
            return Ok(Vec::new());
        }
        let text = fs::read_to_string(path)?;
        let mut out = Vec::new();
        for line in text.lines().filter(|l| !l.trim().is_empty()) {
            out.push(Json::parse(line)?);
        }
        Ok(out)
    }

    pub fn node(&self, id: &str) -> Option<&Node> {
        self.graph.nodes.iter().find(|n| n.id == id)
    }

    pub fn node_mut(&mut self, id: &str) -> Option<&mut Node> {
        self.graph.nodes.iter_mut().find(|n| n.id == id)
    }

    pub fn add_node(&mut self, node: Node) -> Result<()> {
        if self.node(&node.id).is_some() {
            return Err(StoreError::DuplicateId(node.id));
        }
        let normalized = normalize_statement(&node.statement);
        if node
            .metadata
            .get("allow_duplicate")
            .and_then(|v| v.as_bool())
            != Some(true)
        {
            for existing in &self.graph.nodes {
                if existing.kind == node.kind
                    && !normalized.is_empty()
                    && normalize_statement(&existing.statement) == normalized
                {
                    return Err(StoreError::DuplicateStatement {
                        kind: node.kind,
                        statement: node.statement.clone(),
                    });
                }
            }
        }
        for dep in &node.deps {
            if self.node(dep).is_none() {
                return Err(StoreError::UnknownEndpoint(dep.clone()));
            }
        }
        self.audit(
            Json::obj()
                .with("at", Json::str(now_utc()))
                .with("event", Json::str("add_node"))
                .with("id", Json::str(&node.id))
                .with("kind", Json::str(node.kind.tag()))
                .with("status", Json::str(node.status.tag())),
        )?;
        self.graph.nodes.push(node);
        Ok(())
    }

    pub fn add_edge(&mut self, edge: Edge) -> Result<()> {
        if self.node(&edge.from).is_none() {
            return Err(StoreError::UnknownEndpoint(edge.from));
        }
        if self.node(&edge.to).is_none() {
            return Err(StoreError::UnknownEndpoint(edge.to));
        }
        let exists = self
            .graph
            .edges
            .iter()
            .any(|e| e.from == edge.from && e.to == edge.to && e.relation == edge.relation);
        if exists {
            return Ok(());
        }
        if edge.relation == Relation::DependsOn {
            if let Some(n) = self.node_mut(&edge.from) {
                if !n.deps.contains(&edge.to) {
                    n.deps.push(edge.to.clone());
                    n.deps.sort();
                }
            }
        }
        self.audit(
            Json::obj()
                .with("at", Json::str(now_utc()))
                .with("event", Json::str("add_edge"))
                .with("from", Json::str(&edge.from))
                .with("to", Json::str(&edge.to))
                .with("relation", Json::str(edge.relation.tag())),
        )?;
        self.graph.edges.push(edge);
        Ok(())
    }

    /// Checked status transition. Verification cannot be recorded without a
    /// formal statement.
    pub fn set_status(&mut self, id: &str, to: Status, note: &str, actor: &str) -> Result<()> {
        let now = now_utc();
        let node = self
            .node_mut(id)
            .ok_or_else(|| StoreError::UnknownNode(id.to_string()))?;
        if !node.status.can_transition(to) {
            return Err(StoreError::IllegalTransition {
                from: node.status,
                to,
            });
        }
        if to == Status::FormallyVerified && node.lean_statement.is_none() {
            return Err(StoreError::MissingFormalStatement(id.to_string()));
        }
        if to == Status::FormallyVerified && node.artifacts.is_empty() {
            return Err(StoreError::MissingProofArtifact(id.to_string()));
        }
        let from = node.status;
        node.status = to;
        node.updated_at = now.clone();
        node.revisions.push(Revision {
            at: now.clone(),
            from: Some(from),
            to,
            note: note.to_string(),
            actor: actor.to_string(),
        });
        self.audit(
            Json::obj()
                .with("at", Json::str(now))
                .with("event", Json::str("status"))
                .with("id", Json::str(id))
                .with("from", Json::str(from.tag()))
                .with("to", Json::str(to.tag()))
                .with("note", Json::str(note))
                .with("actor", Json::str(actor)),
        )?;
        Ok(())
    }

    /// Direct dependencies declared by `depends_on` / `derived_from` edges.
    pub fn dependencies(&self, id: &str) -> Vec<&Node> {
        self.graph
            .edges
            .iter()
            .filter(|e| {
                e.from == id
                    && matches!(
                        e.relation,
                        Relation::DependsOn | Relation::DerivedFrom | Relation::UsesDefinition
                    )
            })
            .filter_map(|e| self.node(&e.to))
            .collect()
    }

    /// Reverse lookup: who depends on `id`.
    pub fn dependents(&self, id: &str) -> Vec<&Node> {
        self.graph
            .edges
            .iter()
            .filter(|e| {
                e.to == id
                    && matches!(
                        e.relation,
                        Relation::DependsOn | Relation::DerivedFrom | Relation::UsesDefinition
                    )
            })
            .filter_map(|e| self.node(&e.from))
            .collect()
    }

    /// Theorems/lemmas that use a given definition.
    pub fn users_of_definition(&self, def_id: &str) -> Vec<&Node> {
        self.graph
            .edges
            .iter()
            .filter(|e| e.to == def_id && e.relation == Relation::UsesDefinition)
            .filter_map(|e| self.node(&e.from))
            .collect()
    }

    /// Transitive dependency closure (depends_on + derived_from), excluding
    /// the starting node. Cycles are tolerated by the traversal but reported
    /// by `integrity`.
    pub fn transitive_dependencies(&self, id: &str) -> Vec<&Node> {
        let mut seen: BTreeSet<String> = BTreeSet::new();
        let mut stack = vec![id.to_string()];
        let mut out = Vec::new();
        while let Some(cur) = stack.pop() {
            for dep in self.dependencies(&cur) {
                if seen.insert(dep.id.clone()) {
                    stack.push(dep.id.clone());
                    out.push(dep);
                }
            }
        }
        out
    }

    pub fn nodes_by_domain(&self, domain: crate::model::Domain) -> Vec<&Node> {
        self.graph
            .nodes
            .iter()
            .filter(|n| n.domain == Some(domain))
            .collect()
    }

    /// Nodes with dependencies that do not exist, or with an unfinished
    /// formalisation.
    pub fn unresolved(&self) -> Vec<&Node> {
        self.graph
            .nodes
            .iter()
            .filter(|n| {
                let dangling = n.deps.iter().any(|d| self.node(d).is_none());
                let unformalised = matches!(
                    n.status,
                    Status::Formalized | Status::UnderInvestigation | Status::ProofAttempted
                ) && n.lean_statement.is_none();
                dangling || unformalised
            })
            .collect()
    }

    /// All nodes whose verification transitively rests on the given axiom.
    pub fn axiom_dependents(&self, axiom_id: &str) -> Vec<&Node> {
        let mut seen: BTreeSet<String> = BTreeSet::new();
        let mut stack = vec![axiom_id.to_string()];
        let mut out = Vec::new();
        while let Some(cur) = stack.pop() {
            for d in self.dependents(&cur) {
                if seen.insert(d.id.clone()) {
                    stack.push(d.id.clone());
                    out.push(d);
                }
            }
        }
        out
    }

    /// Pairs connected by an explicit `contradicts` edge where both sides are
    /// conclusive (verified or refuted).
    pub fn contradictions(&self) -> Vec<(&Node, &Node)> {
        self.graph
            .edges
            .iter()
            .filter(|e| e.relation == Relation::Contradicts)
            .filter_map(|e| {
                let a = self.node(&e.from)?;
                let b = self.node(&e.to)?;
                if a.status.is_conclusive() && b.status.is_conclusive() {
                    Some((a, b))
                } else {
                    None
                }
            })
            .collect()
    }

    pub fn statements_with_axioms(&self) -> Vec<(&Node, Vec<String>)> {
        self.graph
            .nodes
            .iter()
            .filter_map(|n| {
                let axioms = n
                    .metadata
                    .get("axioms")
                    .and_then(|v| v.as_arr())
                    .map(|arr| {
                        arr.iter()
                            .filter_map(|x| x.as_str().map(|s| s.to_string()))
                            .collect::<Vec<_>>()
                    })
                    .unwrap_or_default();
                if axioms.is_empty() {
                    None
                } else {
                    Some((n, axioms))
                }
            })
            .collect()
    }

    pub fn duplicates(&self) -> Vec<Vec<&Node>> {
        let mut groups: HashMap<(Kind, String), Vec<&Node>> = HashMap::new();
        for n in &self.graph.nodes {
            groups
                .entry((n.kind, normalize_statement(&n.statement)))
                .or_default()
                .push(n);
        }
        groups
            .into_values()
            .filter(|group| group.len() > 1)
            .collect()
    }

    /// Full structural integrity check. Returns an empty vector if the graph
    /// is coherent.
    pub fn integrity(&self) -> Vec<String> {
        let mut issues = Vec::new();
        let mut ids = HashSet::new();
        for n in &self.graph.nodes {
            if !ids.insert(&n.id) {
                issues.push(format!("duplicate node id: {}", n.id));
            }
            if normalize_statement(&n.statement).is_empty() {
                issues.push(format!("node {} has an empty statement", n.id));
            }
            if n.status == Status::FormallyVerified && n.lean_statement.is_none() {
                issues.push(format!("verified node {} has no Lean statement", n.id));
            }
            if n.status == Status::FormallyVerified && n.artifacts.is_empty() {
                issues.push(format!("verified node {} has no proof artifact", n.id));
            }
            if n.status.requires_formal_statement() && n.lean_statement.is_none() {
                issues.push(format!(
                    "node {} is {} without a Lean statement",
                    n.id,
                    n.status.tag()
                ));
            }
            if n.kind == Kind::Axiom
                && n.metadata.get("trusted").and_then(|v| v.as_bool()) == Some(true)
            {
                issues.push(format!(
                    "node {} claims a trusted axiom; trust is policy, not data",
                    n.id
                ));
            }
            // Revision chain: starts from the initial status, is contiguous,
            // and every step is legal.
            if let Some(first) = n.revisions.first() {
                // The first revision may be a creation record (`from = None`)
                // or the first transition away from the default `Proposed`.
                if let Some(from) = first.from {
                    if from != Status::Proposed {
                        issues.push(format!(
                            "node {} first revision starts from {}, not Proposed",
                            n.id,
                            from.tag()
                        ));
                    } else if !from.can_transition(first.to) {
                        issues.push(format!(
                            "node {} records illegal initial transition {} -> {}",
                            n.id,
                            from.tag(),
                            first.to.tag()
                        ));
                    }
                }
                let mut prev = first.to;
                for rev in n.revisions.iter().skip(1) {
                    if rev.from != Some(prev) {
                        issues.push(format!(
                            "node {} revision chain broken at {} (expected from {:?})",
                            n.id, rev.at, prev
                        ));
                    }
                    if let Some(from) = rev.from {
                        if !from.can_transition(rev.to) {
                            issues.push(format!(
                                "node {} records illegal transition {} -> {}",
                                n.id,
                                from.tag(),
                                rev.to.tag()
                            ));
                        }
                    }
                    prev = rev.to;
                }
                if prev != n.status {
                    issues.push(format!(
                        "node {} status {} disagrees with last revision {}",
                        n.id,
                        n.status.tag(),
                        prev.tag()
                    ));
                }
            } else if n.status != Status::Proposed {
                issues.push(format!(
                    "node {} is {} but has no revision history",
                    n.id,
                    n.status.tag()
                ));
            }
            if n.created_at.len() != 20 || n.updated_at.len() != 20 {
                issues.push(format!("node {} has a malformed timestamp", n.id));
            }
        }
        for e in &self.graph.edges {
            if self.node(&e.from).is_none() {
                issues.push(format!(
                    "edge {} -{}-> {} has missing source",
                    e.from,
                    e.relation.tag(),
                    e.to
                ));
            }
            if self.node(&e.to).is_none() {
                issues.push(format!(
                    "edge {} -{}-> {} has missing target",
                    e.from,
                    e.relation.tag(),
                    e.to
                ));
            }
        }
        // Denormalised deps must match depends_on edges exactly.
        for n in &self.graph.nodes {
            let mut edge_deps: Vec<String> = self
                .graph
                .edges
                .iter()
                .filter(|e| e.from == n.id && e.relation == Relation::DependsOn)
                .map(|e| e.to.clone())
                .collect();
            edge_deps.sort();
            let mut declared = n.deps.clone();
            declared.sort();
            if edge_deps != declared {
                issues.push(format!(
                    "node {} dependency list disagrees with edges (declared {:?}, edges {:?})",
                    n.id, declared, edge_deps
                ));
            }
        }
        issues.extend(self.cycle_issues());
        issues.extend(self.duplicate_issues());
        issues
    }

    fn duplicate_issues(&self) -> Vec<String> {
        self.duplicates()
            .into_iter()
            .map(|group| {
                format!(
                    "duplicate statements among {} nodes: {}",
                    group.len(),
                    group
                        .iter()
                        .map(|n| n.id.clone())
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            })
            .collect()
    }

    fn cycle_issues(&self) -> Vec<String> {
        let mut adjacency: HashMap<&str, Vec<&str>> = HashMap::new();
        for e in &self.graph.edges {
            if matches!(
                e.relation,
                Relation::DependsOn | Relation::DerivedFrom | Relation::UsesDefinition
            ) {
                adjacency.entry(&e.from).or_default().push(&e.to);
            }
        }
        fn visit<'a>(
            node: &'a str,
            adjacency: &HashMap<&'a str, Vec<&'a str>>,
            color: &mut HashMap<&'a str, u8>,
            stack: &mut Vec<&'a str>,
            issues: &mut Vec<String>,
        ) {
            color.insert(node, 1);
            stack.push(node);
            for next in adjacency.get(node).into_iter().flatten() {
                match color.get(next).copied().unwrap_or(0) {
                    0 => visit(next, adjacency, color, stack, issues),
                    1 => {
                        let start = stack.iter().position(|x| x == next).unwrap_or(0);
                        let cycle: Vec<&str> = stack[start..].to_vec();
                        issues.push(format!("dependency cycle: {}", cycle.join(" -> ")));
                    }
                    _ => {}
                }
            }
            stack.pop();
            color.insert(node, 2);
        }
        let mut color: HashMap<&str, u8> = HashMap::new();
        let mut issues = Vec::new();
        let keys: Vec<&str> = adjacency.keys().copied().collect();
        for k in keys {
            if color.get(k).copied().unwrap_or(0) == 0 {
                visit(k, &adjacency, &mut color, &mut Vec::new(), &mut issues);
            }
        }
        issues
    }

    pub fn stats(&self) -> Json {
        let mut by_status: BTreeMap<String, i128> = BTreeMap::new();
        let mut by_kind: BTreeMap<String, i128> = BTreeMap::new();
        let mut by_domain: BTreeMap<String, i128> = BTreeMap::new();
        for n in &self.graph.nodes {
            *by_status.entry(n.status.tag().to_string()).or_insert(0) += 1;
            *by_kind.entry(n.kind.tag().to_string()).or_insert(0) += 1;
            if let Some(d) = n.domain {
                *by_domain.entry(d.tag().to_string()).or_insert(0) += 1;
            }
        }
        Json::obj()
            .with("nodes", Json::int(self.graph.nodes.len() as i128))
            .with("edges", Json::int(self.graph.edges.len() as i128))
            .with(
                "by_status",
                Json::Obj(
                    by_status
                        .into_iter()
                        .map(|(k, v)| (k, Json::int(v)))
                        .collect(),
                ),
            )
            .with(
                "by_kind",
                Json::Obj(
                    by_kind
                        .into_iter()
                        .map(|(k, v)| (k, Json::int(v)))
                        .collect(),
                ),
            )
            .with(
                "by_domain",
                Json::Obj(
                    by_domain
                        .into_iter()
                        .map(|(k, v)| (k, Json::int(v)))
                        .collect(),
                ),
            )
            .with(
                "integrity_issues",
                Json::int(self.integrity().len() as i128),
            )
    }

    pub fn export(&self, path: impl AsRef<Path>) -> Result<()> {
        let path = path.as_ref();
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent)?;
        }
        fs::write(path, self.graph.to_json().to_pretty())?;
        Ok(())
    }

    pub fn import(&mut self, path: impl AsRef<Path>) -> Result<()> {
        let text = fs::read_to_string(path.as_ref())?;
        let json = Json::parse(&text)?;
        let graph = Graph::from_json(&json)?;
        let mut candidate = Store {
            dir: self.dir.clone(),
            graph,
        };
        let issues = candidate.integrity();
        if !issues.is_empty() {
            return Err(StoreError::Corrupt(format!(
                "imported graph fails integrity: {}",
                issues.join("; ")
            )));
        }
        std::mem::swap(&mut self.graph, &mut candidate.graph);
        self.save()
    }
}

/// UTC timestamp formatted as `YYYY-MM-DDTHH:MM:SSZ` without external crates.
pub fn now_utc() -> String {
    let secs = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_secs() as i64)
        .unwrap_or(0);
    format_utc(secs)
}

pub fn format_utc(secs: i64) -> String {
    let days = secs.div_euclid(86_400);
    let rem = secs.rem_euclid(86_400);
    let (y, m, d) = civil_from_days(days);
    let hh = rem / 3600;
    let mm = (rem % 3600) / 60;
    let ss = rem % 60;
    format!("{y:04}-{m:02}-{d:02}T{hh:02}:{mm:02}:{ss:02}Z")
}

/// Howard Hinnant's civil-from-days algorithm (public domain).
fn civil_from_days(z: i64) -> (i64, u32, u32) {
    let z = z + 719_468;
    let era = if z >= 0 { z } else { z - 146_096 } / 146_097;
    let doe = z - era * 146_097;
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let y = yoe + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    (if m <= 2 { y + 1 } else { y }, m as u32, d as u32)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn timestamp_epoch() {
        assert_eq!(format_utc(0), "1970-01-01T00:00:00Z");
        assert_eq!(format_utc(1_700_000_000), "2023-11-14T22:13:20Z");
    }

    #[test]
    fn roundtrip_graph_through_json() {
        let now = now_utc();
        let mut g = Graph::default();
        g.nodes.push(
            Node::new("thm:1", Kind::Theorem, "one", "1 = 1", "test", &now)
                .with_status(Status::FormallyVerified)
                .with_lean("theorem one : 1 = 1 := rfl"),
        );
        g.nodes[0].artifacts.push("artifacts/proof.lean".into());
        g.nodes[0].revisions.push(Revision {
            at: now.clone(),
            from: None,
            to: Status::FormallyVerified,
            note: "verified".into(),
            actor: "test".into(),
        });
        let json = g.to_json();
        let parsed = Graph::from_json(&json).unwrap();
        assert_eq!(parsed.nodes.len(), 1);
        assert_eq!(parsed.nodes[0].id, "thm:1");
    }
}
