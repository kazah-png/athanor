//! Lean verification service — the only source of mathematical truth.
//!
//! A claim is accepted if and only if:
//!   1. the generated source contains no banned token (`sorry`, `axiom`, ...);
//!   2. `lean` accepts the file (exit code 0);
//!   3. `#print axioms` reports a set of axioms contained in the trust policy;
//!   4. the axiom report is actually present (a silently absent report rejects).
//!
//! The policy itself is read from the trusted Lean CLI, so the Rust side never
//! defines its own notion of "trusted axiom".

use crate::json::Json;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

#[derive(Debug)]
pub enum LeanError {
    NotFound(String),
    Io(std::io::Error),
    Policy(String),
}

impl std::fmt::Display for LeanError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            LeanError::NotFound(msg) => write!(f, "Lean toolchain not found: {msg}"),
            LeanError::Io(e) => write!(f, "io error: {e}"),
            LeanError::Policy(msg) => write!(f, "trust policy error: {msg}"),
        }
    }
}

impl std::error::Error for LeanError {}

impl From<std::io::Error> for LeanError {
    fn from(e: std::io::Error) -> Self {
        LeanError::Io(e)
    }
}

pub type Result<T> = std::result::Result<T, LeanError>;

/// Location of the Lean project and the executable used to run it.
#[derive(Clone, Debug)]
pub struct Toolchain {
    pub lean_root: PathBuf,
    pub lake: PathBuf,
}

impl Toolchain {
    /// Detect the project root and a usable `lake`.
    ///
    /// Resolution order for `lake`: `$ATHANOR_LAKE`, `lake` on PATH, then
    /// `$HOME/.elan/bin/lake[.exe]`.
    pub fn detect(lean_root: Option<&Path>) -> Result<Toolchain> {
        let root = match lean_root {
            Some(p) => p.to_path_buf(),
            None => find_project_root()?,
        };
        if !root.join("lakefile.lean").exists() {
            return Err(LeanError::NotFound(format!(
                "no lakefile.lean in {}",
                root.display()
            )));
        }
        let mut candidates: Vec<PathBuf> = Vec::new();
        if let Ok(p) = std::env::var("ATHANOR_LAKE") {
            candidates.push(PathBuf::from(p));
        }
        candidates.push(PathBuf::from(if cfg!(windows) {
            "lake.exe"
        } else {
            "lake"
        }));
        if let Some(home) = std::env::var_os("USERPROFILE").or_else(|| std::env::var_os("HOME")) {
            let bin = PathBuf::from(home).join(".elan").join("bin");
            candidates.push(bin.join(if cfg!(windows) { "lake.exe" } else { "lake" }));
        }
        for candidate in candidates {
            let works = if candidate.components().count() == 1 {
                Command::new(&candidate)
                    .arg("--version")
                    .stdout(Stdio::null())
                    .stderr(Stdio::null())
                    .status()
                    .map(|s| s.success())
                    .unwrap_or(false)
            } else {
                candidate.exists()
            };
            if works {
                return Ok(Toolchain {
                    lean_root: root,
                    lake: candidate,
                });
            }
        }
        Err(LeanError::NotFound(
            "lake not found (set ATHANOR_LAKE or install elan)".into(),
        ))
    }

    fn cli(&self) -> PathBuf {
        self.lean_root
            .join(".lake")
            .join("build")
            .join("bin")
            .join(if cfg!(windows) {
                "athanor-cli.exe"
            } else {
                "athanor-cli"
            })
    }

    pub fn lean_version(&self) -> String {
        Command::new(&self.lake)
            .arg("env")
            .arg("lean")
            .arg("--version")
            .current_dir(&self.lean_root)
            .output()
            .ok()
            .and_then(|o| String::from_utf8(o.stdout).ok())
            .map(|s| s.trim().to_string())
            .unwrap_or_else(|| "unknown".to_string())
    }

    /// Read the trust policy from the trusted CLI, with an explicit fallback.
    pub fn policy(&self) -> Result<TrustPolicy> {
        let cli = self.cli();
        if cli.exists() {
            // Bounded retry: on Windows, spawning the CLI can fail transiently
            // while a scanner holds the executable (observed as an intermittent
            // failure when integration tests start verifiers in parallel). The
            // last error is propagated unchanged; nothing is assumed.
            let mut attempt = 0;
            let out = loop {
                match Command::new(&cli)
                    .arg("axiom-policy")
                    .current_dir(&self.lean_root)
                    .output()
                {
                    Ok(out) => break out,
                    Err(_) if attempt < 2 => {
                        attempt += 1;
                        std::thread::sleep(std::time::Duration::from_millis(250));
                    }
                    Err(e) => return Err(e.into()),
                }
            };
            if out.status.success() {
                let text = String::from_utf8_lossy(&out.stdout);
                let json = Json::parse(text.trim())
                    .map_err(|e| LeanError::Policy(format!("bad policy JSON: {e}")))?;
                let strings = |key: &str| -> Vec<String> {
                    json.get(key)
                        .and_then(|v| v.as_arr())
                        .map(|arr| {
                            arr.iter()
                                .filter_map(|x| x.as_str().map(|s| s.to_string()))
                                .collect()
                        })
                        .unwrap_or_default()
                };
                let trusted = strings("trusted_axioms");
                if trusted.is_empty() {
                    return Err(LeanError::Policy("empty trusted axiom list".into()));
                }
                return Ok(TrustPolicy {
                    trusted_axioms: trusted,
                    forbidden_tokens: strings("forbidden_tokens"),
                    source: "lean-cli".to_string(),
                });
            }
        }
        Ok(TrustPolicy {
            trusted_axioms: vec![
                "propext".into(),
                "Classical.choice".into(),
                "Quot.sound".into(),
            ],
            forbidden_tokens: vec![
                "sorry".into(),
                "admit".into(),
                "axiom".into(),
                "unsafe".into(),
                "implemented_by".into(),
                "extern".into(),
                "native_decide".into(),
                "opaque".into(),
            ],
            source: "builtin-fallback".to_string(),
        })
    }
}

fn find_project_root() -> Result<PathBuf> {
    let mut dir = std::env::current_dir()?;
    loop {
        if dir.join("lakefile.lean").exists() {
            return Ok(dir);
        }
        if !dir.pop() {
            return Err(LeanError::NotFound(
                "no lakefile.lean in any parent directory".into(),
            ));
        }
    }
}

#[derive(Clone, Debug)]
pub struct TrustPolicy {
    pub trusted_axioms: Vec<String>,
    pub forbidden_tokens: Vec<String>,
    pub source: String,
}

impl TrustPolicy {
    pub fn allows_axioms(&self, axioms: &[String]) -> bool {
        axioms.iter().all(|a| self.trusted_axioms.contains(a))
    }
}

#[derive(Clone, Debug)]
pub struct ProofRequest {
    /// Bare theorem name (a valid Lean identifier fragment).
    pub theorem_name: String,
    /// Full Lean type, e.g. `∀ n : Nat, 2 * n = n + n`.
    pub statement: String,
    /// Tactic script for `by ...` (without the `by`).
    pub script: String,
}

#[derive(Clone, Debug)]
pub struct VerificationReport {
    pub accepted: bool,
    pub rejected_reason: Option<String>,
    pub exit_code: Option<i32>,
    pub timed_out: bool,
    pub duration_ms: u128,
    pub axioms: Vec<String>,
    pub diagnostics: String,
    pub source: String,
    pub source_path: String,
    pub source_hash: String,
    pub lean_version: String,
    pub policy_source: String,
    pub forbidden_hits: Vec<String>,
    pub theorem_name: String,
    /// Number of axiom reports found for this theorem. Must be exactly one.
    pub axiom_reports: usize,
}

impl VerificationReport {
    pub fn to_json(&self) -> Json {
        Json::obj()
            .with("accepted", Json::bool(self.accepted))
            .with(
                "rejected_reason",
                self.rejected_reason
                    .as_ref()
                    .map(Json::str)
                    .unwrap_or(Json::Null),
            )
            .with(
                "exit_code",
                self.exit_code
                    .map(|c| Json::int(c as i128))
                    .unwrap_or(Json::Null),
            )
            .with("timed_out", Json::bool(self.timed_out))
            .with("duration_ms", Json::int(self.duration_ms as i128))
            .with("axioms", Json::arr(self.axioms.iter().map(Json::str)))
            .with("diagnostics", Json::str(&self.diagnostics))
            .with("source_path", Json::str(&self.source_path))
            .with("source_hash", Json::str(&self.source_hash))
            .with("lean_version", Json::str(&self.lean_version))
            .with("policy_source", Json::str(&self.policy_source))
            .with(
                "forbidden_hits",
                Json::arr(self.forbidden_hits.iter().map(Json::str)),
            )
            .with("theorem_name", Json::str(&self.theorem_name))
            .with("axiom_reports", Json::int(self.axiom_reports as i128))
    }
}

pub struct Verifier {
    pub toolchain: Toolchain,
    pub policy: TrustPolicy,
    pub artifacts_dir: PathBuf,
    pub timeout: Duration,
}

impl Verifier {
    pub fn new(toolchain: Toolchain, artifacts_dir: impl Into<PathBuf>) -> Result<Verifier> {
        let policy = toolchain.policy()?;
        let artifacts_dir = artifacts_dir.into();
        fs::create_dir_all(&artifacts_dir)?;
        Ok(Verifier {
            toolchain,
            policy,
            artifacts_dir,
            timeout: Duration::from_secs(180),
        })
    }

    /// Scan for banned tokens using identifier boundaries.
    pub fn scan_tokens(&self, text: &str) -> Vec<String> {
        let mut hits = Vec::new();
        for token in &self.policy.forbidden_tokens {
            if contains_word(text, token) {
                hits.push(token.clone());
            }
        }
        hits
    }

    /// Build the complete generated Lean module for a proof request.
    pub fn build_source(&self, req: &ProofRequest) -> String {
        format!(
            "/- Generated by ATHANOR. Untrusted until the kernel accepts it. -/\n\
             import Athanor\n\
             \n\
             set_option maxRecDepth 200000\n\
             set_option maxHeartbeats 1000000\n\
             \n\
             namespace Athanor.Generated\n\
             \n\
             theorem {name} : {stmt} := by\n\
             {script}\n\
             \n\
             end Athanor.Generated\n\
             \n\
             #print axioms Athanor.Generated.{name}\n",
            name = req.theorem_name,
            stmt = req.statement,
            script = indent_script(&req.script),
        )
    }

    /// Run `lake env lean <path>` with a bounded timeout and a small number of
    /// retries for transient Windows "access denied" races (antivirus/indexer).
    fn run_lean_file(&self, path: &Path) -> Result<(Option<i32>, String, bool, u128)> {
        let mut last: Option<(Option<i32>, String, bool, u128)> = None;
        for attempt in 0..3u32 {
            let started = Instant::now();
            let mut child = match Command::new(&self.toolchain.lake)
                .arg("env")
                .arg("lean")
                .arg(path)
                .current_dir(&self.toolchain.lean_root)
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
            {
                Ok(child) => child,
                Err(e) => {
                    if attempt < 2 && e.kind() == std::io::ErrorKind::PermissionDenied {
                        std::thread::sleep(Duration::from_millis(250));
                        continue;
                    }
                    return Err(e.into());
                }
            };
            let mut timed_out = false;
            let status = loop {
                if let Some(status) = child.try_wait()? {
                    break Some(status);
                }
                if started.elapsed() > self.timeout {
                    let _ = child.kill();
                    let _ = child.wait();
                    timed_out = true;
                    break None;
                }
                std::thread::sleep(Duration::from_millis(40));
            };
            let output = child.wait_with_output()?;
            let duration_ms = started.elapsed().as_millis();
            let combined = format!(
                "{}{}",
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            );
            let code = status.map(|s| s.code().unwrap_or(-1));
            let transient = !timed_out && is_transient_denial(&combined);
            last = Some((code, combined, timed_out, duration_ms));
            if transient && attempt < 2 {
                std::thread::sleep(Duration::from_millis(250));
                continue;
            }
            break;
        }
        Ok(last.expect("at least one attempt"))
    }

    /// Type-check a formal statement without proving it.
    ///
    /// The generated module defines `name : Prop := <statement>`; elaboration
    /// of the proposition is required, but no proof term is produced. This is
    /// the Knowledge Compiler's formalisation check: it can fail, and a
    /// failure is recorded, never hidden.
    pub fn check_prop(&self, statement: &str, name: &str) -> Result<VerificationReport> {
        let source = format!(
            "/- Generated by ATHANOR: formalisation check only (no proof). -/\n\
             import Athanor\n\
             \n\
             namespace Athanor.Generated\n\
             \n\
             def {name} : Prop := {statement}\n\
             \n\
             end Athanor.Generated\n"
        );
        let forbidden_hits = self.scan_tokens(statement);
        let path = self.artifacts_dir.join(format!(
            "check-{}-{}.lean",
            sanitize_ident(name),
            short_hash(&source)
        ));
        fs::write(&path, &source)?;
        let lean_version = self.toolchain.lean_version();
        let (code, combined, _timed_out, duration_ms) = self.run_lean_file(&path)?;
        let accepted = code == Some(0) && forbidden_hits.is_empty();
        Ok(VerificationReport {
            accepted,
            rejected_reason: if accepted {
                None
            } else if !forbidden_hits.is_empty() {
                Some(format!("banned tokens: {}", forbidden_hits.join(", ")))
            } else {
                Some(format!(
                    "formal statement failed to elaborate (exit {code:?})"
                ))
            },
            exit_code: code,
            timed_out: false,
            duration_ms,
            axioms: Vec::new(),
            diagnostics: tail(&combined, 4000),
            source,
            source_path: path.display().to_string(),
            source_hash: crate::artifact_hash(statement.as_bytes()),
            lean_version,
            policy_source: self.policy.source.clone(),
            forbidden_hits,
            theorem_name: name.to_string(),
            axiom_reports: 0,
        })
    }

    pub fn verify(&self, req: &ProofRequest) -> Result<VerificationReport> {
        let source = self.build_source(req);
        let scanned = format!("{}\n{}", req.statement, req.script);
        let forbidden_hits = self.scan_tokens(&scanned);
        let file_name = format!(
            "{}.lean",
            sanitize_ident(&format!("{}-{}", req.theorem_name, short_hash(&source)))
        );
        let path = self.artifacts_dir.join(&file_name);
        fs::write(&path, &source)?;
        let lean_version = self.toolchain.lean_version();
        let source_hash = crate::artifact_hash(source.as_bytes());

        if !forbidden_hits.is_empty() {
            return Ok(VerificationReport {
                accepted: false,
                rejected_reason: Some(format!(
                    "generated source contains banned tokens: {}",
                    forbidden_hits.join(", ")
                )),
                exit_code: None,
                timed_out: false,
                duration_ms: 0,
                axioms: Vec::new(),
                diagnostics: "rejected before compilation".into(),
                source,
                source_path: path.display().to_string(),
                source_hash,
                lean_version,
                policy_source: self.policy.source.clone(),
                forbidden_hits,
                theorem_name: req.theorem_name.clone(),
                axiom_reports: 0,
            });
        }

        let (exit_code, combined, timed_out, duration_ms) = self.run_lean_file(&path)?;

        let full_name = format!("Athanor.Generated.{}", req.theorem_name);
        let report = parse_axioms(&combined, &full_name);
        let axioms = report.axioms.clone();
        let compiled = exit_code == Some(0) && !timed_out;
        let rejected_reason = if timed_out {
            Some("verification timed out".to_string())
        } else if !compiled {
            Some(format!("Lean rejected the proof (exit {:?})", exit_code))
        } else if report.found == 0 {
            Some("axiom report missing: cannot certify the proof".to_string())
        } else if report.found > 1 {
            Some(format!(
                "ambiguous axiom report ({} matches): possible tampering",
                report.found
            ))
        } else if !self.policy.allows_axioms(&axioms) {
            Some(format!(
                "proof depends on untrusted axioms: {:?}",
                axioms
                    .iter()
                    .filter(|a| !self.policy.trusted_axioms.contains(a))
                    .collect::<Vec<_>>()
            ))
        } else {
            None
        };

        Ok(VerificationReport {
            accepted: rejected_reason.is_none(),
            rejected_reason,
            exit_code,
            timed_out,
            duration_ms,
            axioms,
            diagnostics: tail(&combined, 6000),
            source,
            source_path: path.display().to_string(),
            source_hash,
            lean_version,
            policy_source: self.policy.source.clone(),
            forbidden_hits,
            theorem_name: req.theorem_name.clone(),
            axiom_reports: report.found,
        })
    }
}

/// Outcome of auditing one trusted-library theorem against the registry.
#[derive(Clone, Debug)]
pub struct FoundationAudit {
    pub proof_name: String,
    /// The registered statement elaborated and the proof term has that type.
    pub statement_matches: bool,
    /// Axioms reported by the kernel (empty if the check failed).
    pub axioms: Vec<String>,
    /// Kernel axioms equal the registered axioms (as sets).
    pub axioms_match: bool,
    /// Kernel axioms are within the trust policy.
    pub axioms_trusted: bool,
    pub diagnostics: String,
    pub duration_ms: u128,
}

impl FoundationAudit {
    pub fn consistent(&self) -> bool {
        self.statement_matches && self.axioms_match && self.axioms_trusted
    }

    pub fn to_json(&self) -> Json {
        Json::obj()
            .with("proof_name", Json::str(&self.proof_name))
            .with("statement_matches", Json::bool(self.statement_matches))
            .with("axioms", Json::arr(self.axioms.iter().map(Json::str)))
            .with("axioms_match", Json::bool(self.axioms_match))
            .with("axioms_trusted", Json::bool(self.axioms_trusted))
            .with("consistent", Json::bool(self.consistent()))
            .with("duration_ms", Json::int(self.duration_ms as i128))
            .with("diagnostics", Json::str(&self.diagnostics))
    }
}

impl Verifier {
    /// Re-check a registry entry for a theorem of the trusted library.
    ///
    /// The kernel must accept `example : <statement> := <proof_name>`, so the
    /// statement stored in the knowledge graph is exactly what was proved, and
    /// `#print axioms` must report the registered axiom set. Nothing about the
    /// seeded foundations is taken on faith.
    pub fn audit_foundation(
        &self,
        proof_name: &str,
        statement: &str,
        recorded_axioms: &[String],
    ) -> Result<FoundationAudit> {
        let source = format!(
            "/- Generated by ATHANOR: foundation audit. -/\n\
             import Athanor\n\
             \n\
             example : {statement} := {proof_name}\n\
             \n\
             #print axioms {proof_name}\n"
        );
        let hits = self.scan_tokens(statement);
        let path = self.artifacts_dir.join(format!(
            "audit-{}-{}.lean",
            sanitize_ident(proof_name),
            short_hash(&source)
        ));
        fs::write(&path, &source)?;
        let (code, combined, timed_out, duration_ms) = self.run_lean_file(&path)?;
        let report = parse_axioms(&combined, proof_name);
        let statement_matches = code == Some(0) && !timed_out && hits.is_empty();
        let reported = statement_matches && report.found == 1;
        let axioms = if reported { report.axioms } else { Vec::new() };
        let mut kernel_set = axioms.clone();
        kernel_set.sort();
        let mut recorded = recorded_axioms.to_vec();
        recorded.sort();
        recorded.dedup();
        Ok(FoundationAudit {
            proof_name: proof_name.to_string(),
            statement_matches,
            axioms_match: reported && kernel_set == recorded,
            axioms_trusted: reported && self.policy.allows_axioms(&axioms),
            axioms,
            diagnostics: tail(&combined, 2000),
            duration_ms,
        })
    }
}

fn indent_script(script: &str) -> String {
    script
        .lines()
        .map(|l| format!("  {l}"))
        .collect::<Vec<_>>()
        .join("\n")
}

fn sanitize_ident(s: &str) -> String {
    s.chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect()
}

fn short_hash(s: &str) -> String {
    let hash = crate::artifact_hash(s.as_bytes());
    hash.trim_start_matches("fnv1a64:")
        .chars()
        .take(8)
        .collect()
}

/// Identifier-boundary token search.
pub fn contains_word(haystack: &str, needle: &str) -> bool {
    let bytes = haystack.as_bytes();
    let n = needle.as_bytes();
    if n.is_empty() || n.len() > bytes.len() {
        return false;
    }
    let mut i = 0;
    while i + n.len() <= bytes.len() {
        if &bytes[i..i + n.len()] == n {
            let before_ok = i == 0 || !is_ident_byte(bytes[i - 1]);
            let after_ok = i + n.len() == bytes.len() || !is_ident_byte(bytes[i + n.len()]);
            if before_ok && after_ok {
                return true;
            }
        }
        i += 1;
    }
    false
}

fn is_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'\''
}

#[derive(Debug, Default)]
struct AxiomReport {
    axioms: Vec<String>,
    /// Number of matching reports. Exactly one is required; a proof script that
    /// prints a forged report would produce more than one and be rejected.
    found: usize,
}

fn parse_axioms(output: &str, full_name: &str) -> AxiomReport {
    let quoted = format!("'{full_name}'");
    let mut report = AxiomReport::default();
    for line in output.lines() {
        let line = line.trim();
        if !line.starts_with(&quoted) {
            continue;
        }
        if line.contains("does not depend on any axioms") {
            report.found += 1;
            continue;
        }
        if line.contains("depends on axioms:") {
            if let (Some(start), Some(end)) = (line.find('['), line.rfind(']')) {
                if end > start {
                    let body = &line[start + 1..end];
                    report.found += 1;
                    report.axioms = body
                        .split(',')
                        .map(|s| s.trim().to_string())
                        .filter(|s| !s.is_empty())
                        .collect();
                }
            }
        }
    }
    report
}

/// Detect the transient Windows access-denied diagnostics emitted by Lean or
/// the OS when a just-created artifact is briefly locked by a scanner.
fn is_transient_denial(text: &str) -> bool {
    let t = text.to_lowercase();
    t.contains("acceso denegado") || t.contains("access is denied") || t.contains("error code: 5")
}

fn tail(s: &str, n: usize) -> String {
    let chars: Vec<char> = s.chars().collect();
    if chars.len() <= n {
        s.to_string()
    } else {
        chars[chars.len() - n..].iter().collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn word_boundaries() {
        assert!(contains_word("by sorry", "sorry"));
        assert!(!contains_word("sorryAx", "sorry"));
        assert!(contains_word("-- sorry", "sorry"));
        assert!(!contains_word("axioms", "axiom"));
        assert!(contains_word("axiom foo", "axiom"));
    }

    #[test]
    fn axiom_parsing() {
        let out = "'Athanor.Generated.t' depends on axioms: [propext, Quot.sound]
";
        let report = parse_axioms(out, "Athanor.Generated.t");
        assert_eq!(report.found, 1);
        assert_eq!(report.axioms, vec!["propext", "Quot.sound"]);
        let out2 = "'Athanor.Generated.t' does not depend on any axioms
";
        let report2 = parse_axioms(out2, "Athanor.Generated.t");
        assert_eq!(report2.found, 1);
        assert!(report2.axioms.is_empty());
        assert_eq!(parse_axioms("error: boom", "Athanor.Generated.t").found, 0);
    }

    #[test]
    fn forged_reports_are_detected() {
        let spoof = "'Athanor.Generated.t' depends on axioms: [sorryAx]
                     'Athanor.Generated.t' depends on axioms: [propext]
";
        let report = parse_axioms(spoof, "Athanor.Generated.t");
        assert_eq!(report.found, 2);
        let other = "'Evil.t' depends on axioms: [sorryAx]
";
        assert_eq!(parse_axioms(other, "Athanor.Generated.t").found, 0);
    }
}
