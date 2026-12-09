//! Shared term/formula language, structurally mirroring
//! `Athanor/Logic/Formula.lean`.
//!
//! Evaluation is exact integer arithmetic with overflow detection: any
//! overflow yields `None`, which is never upgraded to a verdict. The Lean
//! kernel proves (see `evalB_correct`) that a `true`/`false` verdict is a
//! semantic fact; differential compilation checks that both implementations
//! agree on concrete terms.

use crate::json::Json;
use std::collections::BTreeMap;

pub type Env = Vec<u128>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Term {
    Var(u32),
    Lit(u128),
    Add(Box<Term>, Box<Term>),
    Mul(Box<Term>, Box<Term>),
    Pow(Box<Term>, u32),
    Mod(Box<Term>, Box<Term>),
    Div(Box<Term>, Box<Term>),
    Sub(Box<Term>, Box<Term>),
}

pub fn var(i: u32) -> Term {
    Term::Var(i)
}

pub fn lit(n: u128) -> Term {
    Term::Lit(n)
}

pub fn add(a: Term, b: Term) -> Term {
    Term::Add(Box::new(a), Box::new(b))
}

pub fn mul(a: Term, b: Term) -> Term {
    Term::Mul(Box::new(a), Box::new(b))
}

pub fn pow(a: Term, k: u32) -> Term {
    Term::Pow(Box::new(a), k)
}

pub fn modulo(a: Term, b: Term) -> Term {
    Term::Mod(Box::new(a), Box::new(b))
}

pub fn div(a: Term, b: Term) -> Term {
    Term::Div(Box::new(a), Box::new(b))
}

pub fn sub(a: Term, b: Term) -> Term {
    Term::Sub(Box::new(a), Box::new(b))
}

impl Term {
    pub fn eval(&self, env: &[u128]) -> Option<u128> {
        match self {
            Term::Var(i) => env.get(*i as usize).copied(),
            Term::Lit(n) => Some(*n),
            Term::Add(a, b) => a.eval(env)?.checked_add(b.eval(env)?),
            Term::Mul(a, b) => a.eval(env)?.checked_mul(b.eval(env)?),
            Term::Pow(a, k) => a.eval(env)?.checked_pow(*k),
            Term::Mod(a, b) => {
                let b = b.eval(env)?;
                let a = a.eval(env)?;
                // Lean: n % 0 = n
                if b == 0 {
                    Some(a)
                } else {
                    Some(a % b)
                }
            }
            Term::Div(a, b) => {
                let b = b.eval(env)?;
                let a = a.eval(env)?;
                // Lean: n / 0 = 0
                if b == 0 {
                    Some(0)
                } else {
                    a.checked_div(b)
                }
            }
            Term::Sub(a, b) => Some(a.eval(env)?.saturating_sub(b.eval(env)?)),
        }
    }

    pub fn render(&self, vars: &[&str]) -> String {
        match self {
            Term::Var(i) => vars.get(*i as usize).copied().unwrap_or("?v").to_string(),
            Term::Lit(n) => n.to_string(),
            Term::Add(a, b) => format!("({} + {})", a.render(vars), b.render(vars)),
            Term::Mul(a, b) => format!("({} * {})", a.render(vars), b.render(vars)),
            Term::Pow(a, k) => format!("({} ^ {})", a.render(vars), k),
            Term::Mod(a, b) => format!("({} % {})", a.render(vars), b.render(vars)),
            Term::Div(a, b) => format!("({} / {})", a.render(vars), b.render(vars)),
            Term::Sub(a, b) => format!("({} - {})", a.render(vars), b.render(vars)),
        }
    }

    pub fn to_json(&self) -> Json {
        match self {
            Term::Var(i) => Json::obj()
                .with("t", Json::str("var"))
                .with("i", Json::int(*i as i128)),
            Term::Lit(n) => Json::obj()
                .with("t", Json::str("lit"))
                .with("n", Json::str(n.to_string())),
            Term::Add(a, b) => Json::obj()
                .with("t", Json::str("add"))
                .with("a", a.to_json())
                .with("b", b.to_json()),
            Term::Mul(a, b) => Json::obj()
                .with("t", Json::str("mul"))
                .with("a", a.to_json())
                .with("b", b.to_json()),
            Term::Pow(a, k) => Json::obj()
                .with("t", Json::str("pow"))
                .with("a", a.to_json())
                .with("k", Json::int(*k as i128)),
            Term::Mod(a, b) => Json::obj()
                .with("t", Json::str("mod"))
                .with("a", a.to_json())
                .with("b", b.to_json()),
            Term::Div(a, b) => Json::obj()
                .with("t", Json::str("div"))
                .with("a", a.to_json())
                .with("b", b.to_json()),
            Term::Sub(a, b) => Json::obj()
                .with("t", Json::str("sub"))
                .with("a", a.to_json())
                .with("b", b.to_json()),
        }
    }

    pub fn from_json(v: &Json) -> Result<Term, String> {
        let obj = v.as_obj().ok_or("term must be object")?;
        let tag = obj
            .get("t")
            .and_then(|x| x.as_str())
            .ok_or("term missing tag")?;
        let child = |k: &str| -> Result<Term, String> {
            Term::from_json(obj.get(k).ok_or("term missing child")?)
        };
        match tag {
            "var" => Ok(Term::Var(
                obj.get("i").and_then(|x| x.as_i128()).ok_or("bad var")? as u32,
            )),
            "lit" => Ok(Term::Lit(
                obj.get("n")
                    .and_then(|x| x.as_str())
                    .and_then(|s| s.parse::<u128>().ok())
                    .ok_or("bad literal")?,
            )),
            "add" => Ok(Term::Add(Box::new(child("a")?), Box::new(child("b")?))),
            "mul" => Ok(Term::Mul(Box::new(child("a")?), Box::new(child("b")?))),
            "pow" => Ok(Term::Pow(
                Box::new(child("a")?),
                obj.get("k")
                    .and_then(|x| x.as_i128())
                    .ok_or("bad pow exponent")? as u32,
            )),
            "mod" => Ok(Term::Mod(Box::new(child("a")?), Box::new(child("b")?))),
            "div" => Ok(Term::Div(Box::new(child("a")?), Box::new(child("b")?))),
            "sub" => Ok(Term::Sub(Box::new(child("a")?), Box::new(child("b")?))),
            other => Err(format!("unknown term tag {other}")),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Formula {
    Tru,
    Fls,
    Eq(Term, Term),
    Le(Term, Term),
    Lt(Term, Term),
    Dvd(Term, Term),
    Prime(Term),
    Neg(Box<Formula>),
    Conj(Box<Formula>, Box<Formula>),
    Disj(Box<Formula>, Box<Formula>),
    Impl(Box<Formula>, Box<Formula>),
    Iff(Box<Formula>, Box<Formula>),
    AllBelow {
        x: u32,
        lo: u32,
        count: u32,
        body: Box<Formula>,
    },
    ExistsBelow {
        x: u32,
        lo: u32,
        count: u32,
        body: Box<Formula>,
    },
    AllNat {
        x: u32,
        body: Box<Formula>,
    },
    ExistsNat {
        x: u32,
        body: Box<Formula>,
    },
}

pub fn eq(a: Term, b: Term) -> Formula {
    Formula::Eq(a, b)
}

pub fn le(a: Term, b: Term) -> Formula {
    Formula::Le(a, b)
}

pub fn lt(a: Term, b: Term) -> Formula {
    Formula::Lt(a, b)
}

pub fn dvd(a: Term, b: Term) -> Formula {
    Formula::Dvd(a, b)
}

pub fn conj(a: Formula, b: Formula) -> Formula {
    Formula::Conj(Box::new(a), Box::new(b))
}

pub fn disj(a: Formula, b: Formula) -> Formula {
    Formula::Disj(Box::new(a), Box::new(b))
}

pub fn all_nat(x: u32, body: Formula) -> Formula {
    Formula::AllNat {
        x,
        body: Box::new(body),
    }
}

pub fn exists_nat(x: u32, body: Formula) -> Formula {
    Formula::ExistsNat {
        x,
        body: Box::new(body),
    }
}

pub fn all_below(x: u32, lo: u32, count: u32, body: Formula) -> Formula {
    Formula::AllBelow {
        x,
        lo,
        count,
        body: Box::new(body),
    }
}

/// Executable primality test, mirroring `Athanor.Logic.isPrimeB`.
pub fn is_prime_b(n: u128) -> bool {
    if n < 2 {
        return false;
    }
    let mut m: u128 = 2;
    while m < n {
        if n % m == 0 {
            return false;
        }
        m += 1;
    }
    true
}

impl Term {
    /// First-order pattern matching: variables in `self` may be bound to
    /// arbitrary target subterms, consistently. Used to decide whether a lemma
    /// applies, independently of the variable names used in the statement.
    pub fn match_pattern(&self, target: &Term, subst: &mut BTreeMap<u32, Term>) -> bool {
        match self {
            Term::Var(i) => match subst.get(i) {
                Some(bound) => bound == target,
                None => {
                    subst.insert(*i, target.clone());
                    true
                }
            },
            Term::Lit(n) => matches!(target, Term::Lit(m) if m == n),
            Term::Add(a, b) => matches!(target, Term::Add(x, y)
                if a.match_pattern(x, subst) && b.match_pattern(y, subst)),
            Term::Mul(a, b) => matches!(target, Term::Mul(x, y)
                if a.match_pattern(x, subst) && b.match_pattern(y, subst)),
            Term::Mod(a, b) => matches!(target, Term::Mod(x, y)
                if a.match_pattern(x, subst) && b.match_pattern(y, subst)),
            Term::Div(a, b) => matches!(target, Term::Div(x, y)
                if a.match_pattern(x, subst) && b.match_pattern(y, subst)),
            Term::Sub(a, b) => matches!(target, Term::Sub(x, y)
                if a.match_pattern(x, subst) && b.match_pattern(y, subst)),
            Term::Pow(a, k) => matches!(target, Term::Pow(x, j)
                if j == k && a.match_pattern(x, subst)),
        }
    }

    /// Does `pattern` match this term or any of its subterms?
    pub fn occurs_as_instance(&self, pattern: &Term) -> bool {
        if pattern.match_pattern(self, &mut BTreeMap::new()) {
            return true;
        }
        match self {
            Term::Add(a, b)
            | Term::Mul(a, b)
            | Term::Mod(a, b)
            | Term::Div(a, b)
            | Term::Sub(a, b) => a.occurs_as_instance(pattern) || b.occurs_as_instance(pattern),
            Term::Pow(a, _) => a.occurs_as_instance(pattern),
            Term::Var(_) | Term::Lit(_) => false,
        }
    }

    /// Structural occurrence check over terms.
    pub fn contains(&self, needle: &Term) -> bool {
        if self == needle {
            return true;
        }
        match self {
            Term::Add(a, b)
            | Term::Mul(a, b)
            | Term::Mod(a, b)
            | Term::Div(a, b)
            | Term::Sub(a, b) => a.contains(needle) || b.contains(needle),
            Term::Pow(a, _) => a.contains(needle),
            Term::Var(_) | Term::Lit(_) => false,
        }
    }
}

impl Formula {
    /// Left-hand side of an equation, if this formula is one.
    pub fn lhs_term(&self) -> Option<&Term> {
        match self {
            Formula::Eq(a, _) => Some(a),
            _ => None,
        }
    }

    /// Does the formula contain an instance of `pattern` (unification)?
    pub fn contains_term_instance(&self, pattern: &Term) -> bool {
        match self {
            Formula::Eq(a, b) | Formula::Le(a, b) | Formula::Lt(a, b) | Formula::Dvd(a, b) => {
                a.occurs_as_instance(pattern) || b.occurs_as_instance(pattern)
            }
            Formula::Prime(t) => t.occurs_as_instance(pattern),
            Formula::Neg(p) => p.contains_term_instance(pattern),
            Formula::Conj(p, q)
            | Formula::Disj(p, q)
            | Formula::Impl(p, q)
            | Formula::Iff(p, q) => {
                p.contains_term_instance(pattern) || q.contains_term_instance(pattern)
            }
            Formula::AllBelow { body, .. }
            | Formula::ExistsBelow { body, .. }
            | Formula::AllNat { body, .. }
            | Formula::ExistsNat { body, .. } => body.contains_term_instance(pattern),
            Formula::Tru | Formula::Fls => false,
        }
    }

    /// Structural occurrence check for a term anywhere in the formula.
    pub fn contains_term(&self, needle: &Term) -> bool {
        match self {
            Formula::Eq(a, b) | Formula::Le(a, b) | Formula::Lt(a, b) | Formula::Dvd(a, b) => {
                a.contains(needle) || b.contains(needle)
            }
            Formula::Prime(t) => t.contains(needle),
            Formula::Neg(p) => p.contains_term(needle),
            Formula::Conj(p, q)
            | Formula::Disj(p, q)
            | Formula::Impl(p, q)
            | Formula::Iff(p, q) => p.contains_term(needle) || q.contains_term(needle),
            Formula::AllBelow { body, .. }
            | Formula::ExistsBelow { body, .. }
            | Formula::AllNat { body, .. }
            | Formula::ExistsNat { body, .. } => body.contains_term(needle),
            Formula::Tru | Formula::Fls => false,
        }
    }

    /// Three-valued evaluation: `None` means undecided (unbounded quantifier
    /// or arithmetic overflow). Mirrors `Athanor.Logic.evalB` exactly,
    /// including short-circuit order.
    pub fn eval_b(&self, env: &[u128]) -> Option<bool> {
        match self {
            Formula::Tru => Some(true),
            Formula::Fls => Some(false),
            Formula::Eq(a, b) => Some(a.eval(env)? == b.eval(env)?),
            Formula::Le(a, b) => Some(a.eval(env)? <= b.eval(env)?),
            Formula::Lt(a, b) => Some(a.eval(env)? < b.eval(env)?),
            Formula::Dvd(a, b) => {
                let a = a.eval(env)?;
                let b = b.eval(env)?;
                if a == 0 {
                    Some(b == 0)
                } else {
                    Some(b % a == 0)
                }
            }
            Formula::Prime(t) => Some(is_prime_b(t.eval(env)?)),
            Formula::Neg(p) => p.eval_b(env).map(|b| !b),
            Formula::Conj(p, q) => match p.eval_b(env)? {
                false => Some(false),
                true => q.eval_b(env),
            },
            Formula::Disj(p, q) => match p.eval_b(env)? {
                true => Some(true),
                false => q.eval_b(env),
            },
            Formula::Impl(p, q) => match p.eval_b(env)? {
                false => Some(true),
                true => q.eval_b(env),
            },
            Formula::Iff(p, q) => {
                let a = p.eval_b(env)?;
                let b = q.eval_b(env)?;
                Some(a == b)
            }
            Formula::AllBelow { x, lo, count, body } => {
                for i in 0..*count {
                    let mut env2 = env.to_vec();
                    set_var(&mut env2, *x, (*lo as u128) + (i as u128));
                    match body.eval_b(&env2)? {
                        true => continue,
                        false => return Some(false),
                    }
                }
                Some(true)
            }
            Formula::ExistsBelow { x, lo, count, body } => {
                for i in 0..*count {
                    let mut env2 = env.to_vec();
                    set_var(&mut env2, *x, (*lo as u128) + (i as u128));
                    match body.eval_b(&env2)? {
                        false => continue,
                        true => return Some(true),
                    }
                }
                Some(false)
            }
            Formula::AllNat { .. } | Formula::ExistsNat { .. } => None,
        }
    }

    /// Structural size, used for search bookkeeping only.
    pub fn size(&self) -> usize {
        match self {
            Formula::Tru | Formula::Fls => 1,
            Formula::Eq(a, b) | Formula::Le(a, b) | Formula::Lt(a, b) | Formula::Dvd(a, b) => {
                1 + term_size(a) + term_size(b)
            }
            Formula::Prime(t) => 1 + term_size(t),
            Formula::Neg(p) => 1 + p.size(),
            Formula::Conj(p, q)
            | Formula::Disj(p, q)
            | Formula::Impl(p, q)
            | Formula::Iff(p, q) => 1 + p.size() + q.size(),
            Formula::AllBelow { body, .. } | Formula::ExistsBelow { body, .. } => 1 + body.size(),
            Formula::AllNat { body, .. } | Formula::ExistsNat { body, .. } => 1 + body.size(),
        }
    }

    /// Render as a Lean proposition. `vars` gives the display name of each
    /// variable index.
    pub fn render_lean(&self, vars: &[&str]) -> String {
        match self {
            Formula::Tru => "True".to_string(),
            Formula::Fls => "False".to_string(),
            Formula::Eq(a, b) => format!("({} = {})", a.render(vars), b.render(vars)),
            Formula::Le(a, b) => format!("({} ≤ {})", a.render(vars), b.render(vars)),
            Formula::Lt(a, b) => format!("({} < {})", a.render(vars), b.render(vars)),
            Formula::Dvd(a, b) => format!("({} ∣ {})", a.render(vars), b.render(vars)),
            Formula::Prime(t) => format!("Athanor.Logic.IsPrime {}", t.render(vars)),
            Formula::Neg(p) => format!("(¬{})", p.render_lean(vars)),
            Formula::Conj(p, q) => format!("({} ∧ {})", p.render_lean(vars), q.render_lean(vars)),
            Formula::Disj(p, q) => format!("({} ∨ {})", p.render_lean(vars), q.render_lean(vars)),
            Formula::Impl(p, q) => format!("({} → {})", p.render_lean(vars), q.render_lean(vars)),
            Formula::Iff(p, q) => format!("({} ↔ {})", p.render_lean(vars), q.render_lean(vars)),
            Formula::AllBelow { x, lo, count, body } => {
                let name = vars.get(*x as usize).copied().unwrap_or("v");
                format!(
                    "(∀ {name} : Nat, {} ≤ {name} → {name} < {} + {} → {})",
                    lo,
                    lo,
                    count,
                    body.render_lean(vars)
                )
            }
            Formula::ExistsBelow { x, lo, count, body } => {
                let name = vars.get(*x as usize).copied().unwrap_or("v");
                format!(
                    "(∃ {name} : Nat, {} ≤ {name} ∧ {name} < {} + {} ∧ {})",
                    lo,
                    lo,
                    count,
                    body.render_lean(vars)
                )
            }
            Formula::AllNat { x, body } => {
                let name = vars.get(*x as usize).copied().unwrap_or("v");
                format!("(∀ {name} : Nat, {})", body.render_lean(vars))
            }
            Formula::ExistsNat { x, body } => {
                let name = vars.get(*x as usize).copied().unwrap_or("v");
                format!("(∃ {name} : Nat, {})", body.render_lean(vars))
            }
        }
    }

    pub fn to_json(&self) -> Json {
        let tag = |t: &str| Json::obj().with("f", Json::str(t));
        match self {
            Formula::Tru => tag("tru"),
            Formula::Fls => tag("fls"),
            Formula::Eq(a, b) => tag("eq").with("a", a.to_json()).with("b", b.to_json()),
            Formula::Le(a, b) => tag("le").with("a", a.to_json()).with("b", b.to_json()),
            Formula::Lt(a, b) => tag("lt").with("a", a.to_json()).with("b", b.to_json()),
            Formula::Dvd(a, b) => tag("dvd").with("a", a.to_json()).with("b", b.to_json()),
            Formula::Prime(t) => tag("prime").with("a", t.to_json()),
            Formula::Neg(p) => tag("neg").with("a", p.to_json()),
            Formula::Conj(p, q) => tag("conj").with("a", p.to_json()).with("b", q.to_json()),
            Formula::Disj(p, q) => tag("disj").with("a", p.to_json()).with("b", q.to_json()),
            Formula::Impl(p, q) => tag("impl").with("a", p.to_json()).with("b", q.to_json()),
            Formula::Iff(p, q) => tag("iff").with("a", p.to_json()).with("b", q.to_json()),
            Formula::AllBelow { x, lo, count, body } => tag("all_below")
                .with("x", Json::int(*x as i128))
                .with("lo", Json::int(*lo as i128))
                .with("count", Json::int(*count as i128))
                .with("body", body.to_json()),
            Formula::ExistsBelow { x, lo, count, body } => tag("exists_below")
                .with("x", Json::int(*x as i128))
                .with("lo", Json::int(*lo as i128))
                .with("count", Json::int(*count as i128))
                .with("body", body.to_json()),
            Formula::AllNat { x, body } => tag("all_nat")
                .with("x", Json::int(*x as i128))
                .with("body", body.to_json()),
            Formula::ExistsNat { x, body } => tag("exists_nat")
                .with("x", Json::int(*x as i128))
                .with("body", body.to_json()),
        }
    }

    pub fn from_json(v: &Json) -> Result<Formula, String> {
        let obj = v.as_obj().ok_or("formula must be object")?;
        let tag = obj
            .get("f")
            .and_then(|x| x.as_str())
            .ok_or("formula missing tag")?;
        let child = |k: &str| -> Result<Formula, String> {
            Formula::from_json(obj.get(k).ok_or("formula missing child")?)
        };
        let term = |k: &str| -> Result<Term, String> {
            Term::from_json(obj.get(k).ok_or("formula missing term")?)
        };
        let int = |k: &str| -> Result<u32, String> {
            obj.get(k)
                .and_then(|x| x.as_i128())
                .map(|n| n as u32)
                .ok_or_else(|| format!("formula missing integer {k}"))
        };
        match tag {
            "tru" => Ok(Formula::Tru),
            "fls" => Ok(Formula::Fls),
            "eq" => Ok(Formula::Eq(term("a")?, term("b")?)),
            "le" => Ok(Formula::Le(term("a")?, term("b")?)),
            "lt" => Ok(Formula::Lt(term("a")?, term("b")?)),
            "dvd" => Ok(Formula::Dvd(term("a")?, term("b")?)),
            "prime" => Ok(Formula::Prime(term("a")?)),
            "neg" => Ok(Formula::Neg(Box::new(child("a")?))),
            "conj" => Ok(Formula::Conj(Box::new(child("a")?), Box::new(child("b")?))),
            "disj" => Ok(Formula::Disj(Box::new(child("a")?), Box::new(child("b")?))),
            "impl" => Ok(Formula::Impl(Box::new(child("a")?), Box::new(child("b")?))),
            "iff" => Ok(Formula::Iff(Box::new(child("a")?), Box::new(child("b")?))),
            "all_below" => Ok(Formula::AllBelow {
                x: int("x")?,
                lo: int("lo")?,
                count: int("count")?,
                body: Box::new(child("body")?),
            }),
            "exists_below" => Ok(Formula::ExistsBelow {
                x: int("x")?,
                lo: int("lo")?,
                count: int("count")?,
                body: Box::new(child("body")?),
            }),
            "all_nat" => Ok(Formula::AllNat {
                x: int("x")?,
                body: Box::new(child("body")?),
            }),
            "exists_nat" => Ok(Formula::ExistsNat {
                x: int("x")?,
                body: Box::new(child("body")?),
            }),
            other => Err(format!("unknown formula tag {other}")),
        }
    }
}

impl Term {
    /// Render the term as a Lean *syntax tree* (not as mathematical
    /// notation). Used for `evalB` differential/counterexample certificates.
    pub fn render_ast(&self) -> String {
        match self {
            Term::Var(i) => format!("(Athanor.Logic.Term.var {i})"),
            Term::Lit(n) => format!("(Athanor.Logic.Term.lit {n})"),
            Term::Add(a, b) => format!(
                "(Athanor.Logic.Term.add {} {})",
                a.render_ast(),
                b.render_ast()
            ),
            Term::Mul(a, b) => format!(
                "(Athanor.Logic.Term.mul {} {})",
                a.render_ast(),
                b.render_ast()
            ),
            Term::Pow(a, k) => format!("(Athanor.Logic.Term.pow {} {k})", a.render_ast()),
            Term::Mod(a, b) => format!(
                "(Athanor.Logic.Term.mod {} {})",
                a.render_ast(),
                b.render_ast()
            ),
            Term::Div(a, b) => format!(
                "(Athanor.Logic.Term.div {} {})",
                a.render_ast(),
                b.render_ast()
            ),
            Term::Sub(a, b) => format!(
                "(Athanor.Logic.Term.sub {} {})",
                a.render_ast(),
                b.render_ast()
            ),
        }
    }
}

impl Formula {
    /// Render the formula as a Lean syntax tree, for evaluator certificates.
    pub fn render_ast(&self) -> String {
        match self {
            Formula::Tru => "Athanor.Logic.Formula.tru".to_string(),
            Formula::Fls => "Athanor.Logic.Formula.fls".to_string(),
            Formula::Eq(a, b) => format!(
                "(Athanor.Logic.Formula.eq {} {})",
                a.render_ast(),
                b.render_ast()
            ),
            Formula::Le(a, b) => format!(
                "(Athanor.Logic.Formula.le {} {})",
                a.render_ast(),
                b.render_ast()
            ),
            Formula::Lt(a, b) => format!(
                "(Athanor.Logic.Formula.lt {} {})",
                a.render_ast(),
                b.render_ast()
            ),
            Formula::Dvd(a, b) => format!(
                "(Athanor.Logic.Formula.dvd {} {})",
                a.render_ast(),
                b.render_ast()
            ),
            Formula::Prime(t) => format!("(Athanor.Logic.Formula.prime {})", t.render_ast()),
            Formula::Neg(p) => format!("(Athanor.Logic.Formula.neg {})", p.render_ast()),
            Formula::Conj(p, q) => format!(
                "(Athanor.Logic.Formula.conj {} {})",
                p.render_ast(),
                q.render_ast()
            ),
            Formula::Disj(p, q) => format!(
                "(Athanor.Logic.Formula.disj {} {})",
                p.render_ast(),
                q.render_ast()
            ),
            Formula::Impl(p, q) => format!(
                "(Athanor.Logic.Formula.impl {} {})",
                p.render_ast(),
                q.render_ast()
            ),
            Formula::Iff(p, q) => format!(
                "(Athanor.Logic.Formula.iff {} {})",
                p.render_ast(),
                q.render_ast()
            ),
            Formula::AllBelow { x, lo, count, body } => format!(
                "(Athanor.Logic.Formula.allBelow {x} {lo} {count} {})",
                body.render_ast()
            ),
            Formula::ExistsBelow { x, lo, count, body } => format!(
                "(Athanor.Logic.Formula.existsBelow {x} {lo} {count} {})",
                body.render_ast()
            ),
            Formula::AllNat { x, body } => {
                format!("(Athanor.Logic.Formula.allNat {x} {})", body.render_ast())
            }
            Formula::ExistsNat { x, body } => {
                format!(
                    "(Athanor.Logic.Formula.existsNat {x} {})",
                    body.render_ast()
                )
            }
        }
    }
}

/// Render a concrete environment as a Lean function `Nat → Nat`.
pub fn render_env_fn(env: &[u128]) -> String {
    if env.is_empty() {
        return "(fun _ => 0)".to_string();
    }
    let mut out = String::from("(fun i => ");
    for (idx, value) in env.iter().enumerate() {
        out.push_str(&format!("if i = {idx} then {value} else "));
    }
    out.push_str("0)");
    out
}

pub fn set_var(env: &mut Env, x: u32, value: u128) {
    let i = x as usize;
    if env.len() <= i {
        env.resize(i + 1, 0);
    }
    env[i] = value;
}

fn term_size(t: &Term) -> usize {
    match t {
        Term::Var(_) | Term::Lit(_) => 1,
        Term::Add(a, b) | Term::Mul(a, b) | Term::Mod(a, b) | Term::Div(a, b) | Term::Sub(a, b) => {
            1 + term_size(a) + term_size(b)
        }
        Term::Pow(a, _) => 1 + term_size(a),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn eval_square_identity() {
        // 2 * sum + n = n*n with the sum supplied as variable 1.
        let f = eq(add(mul(lit(2), var(1)), var(0)), mul(var(0), var(0)));
        let env = vec![10, 45];
        assert_eq!(f.eval_b(&env), Some(true));
    }

    #[test]
    fn bounded_universal_finds_violation() {
        // ∀ n ∈ [0,10), n*n = n  -> false at n = 2.
        let f = all_below(0, 0, 10, eq(mul(var(0), var(0)), var(0)));
        assert_eq!(f.eval_b(&[]), Some(false));
    }

    #[test]
    fn unbounded_is_undecided() {
        let f = all_nat(0, eq(add(var(0), var(0)), mul(lit(2), var(0))));
        assert_eq!(f.eval_b(&[]), None);
    }

    #[test]
    fn lean_rendering() {
        let f = all_nat(0, le(var(0), add(mul(var(0), var(0)), lit(1))));
        assert_eq!(f.render_lean(&["n"]), "(∀ n : Nat, (n ≤ ((n * n) + 1)))");
    }

    #[test]
    fn prime_checker_matches_known_values() {
        let nums = [2u128, 3, 5, 7, 11, 13, 41, 1681];
        let expected = [true, true, true, true, true, true, true, false];
        for (p, e) in nums.iter().zip(expected.iter()) {
            assert_eq!(is_prime_b(*p), *e, "primality of {p}");
        }
    }

    #[test]
    fn first_order_matching_renames_variables() {
        // pattern (x + 1) * (x + 1), target (y + 1) * (y + 1)
        let pattern = mul(add(var(0), lit(1)), add(var(0), lit(1)));
        let target = mul(add(var(1), lit(1)), add(var(1), lit(1)));
        assert!(target.occurs_as_instance(&pattern));
        let inconsistent = mul(add(var(1), lit(1)), add(var(2), lit(1)));
        assert!(!inconsistent.occurs_as_instance(&pattern));
    }

    #[test]
    fn formula_matching_finds_nested_instance() {
        let pattern = mul(add(var(0), lit(1)), add(var(0), lit(1)));
        let f = eq(
            add(mul(add(var(1), lit(1)), add(var(1), lit(1))), lit(1)),
            add(add(mul(var(1), var(1)), mul(lit(2), var(1))), lit(2)),
        );
        assert!(f.contains_term_instance(&pattern));
    }

    #[test]
    fn json_roundtrip_formula() {
        let f = all_nat(0, dvd(lit(6), sub(pow(var(0), 3), var(0))));
        let parsed = Formula::from_json(&f.to_json()).unwrap();
        assert_eq!(f, parsed);
    }
}
