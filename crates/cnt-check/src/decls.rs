//! Declarations: bounds on labels of external functions whose bodies are not in an export, given
//! by hand (like a `.d.ts` file for plain JavaScript). They are trusted, not checked: a verdict
//! that uses one lists it (`LabelResult::trusted`).
//!
//! A declaration only gives labels other than `alloc` and `dealloc` (Verus checks those), and only
//! where the function's own record states no bound for the label.

use cnt_exchange::Interval;
use serde::Deserialize;
use std::collections::BTreeMap;

pub const VERSION: &str = "cnt-decls-1";

#[derive(Debug, Clone, Deserialize)]
pub struct Decls {
    pub version: String,
    pub declarations: Vec<Decl>,
}

#[derive(Debug, Clone, Deserialize)]
pub struct Decl {
    /// The function's rust path (`FunctionRec::rust_path`), which does not depend on the order
    /// of impls in their module; or else
    #[serde(default)]
    pub rust_path: Option<String>,
    /// the function's id, as in exports
    #[serde(default)]
    pub id: Option<String>,
    /// The instantiations it holds for: alternatives, each a pattern per type argument (`*`
    /// matches any text). None: every instantiation
    #[serde(default)]
    pub typ_args: Option<Vec<Vec<String>>>,
    /// Bounds per label, over the function's parameters
    pub row: BTreeMap<String, Interval>,
    /// What the bound rests on (source file and line, documentation)
    pub why: String,
}

/// Whether `text` matches `pat`, where `*` in `pat` matches any text
fn glob(pat: &str, text: &str) -> bool {
    let parts: Vec<&str> = pat.split('*').collect();
    if parts.len() == 1 {
        return pat == text;
    }
    let (first, last) = (parts[0], parts[parts.len() - 1]);
    if !text.starts_with(first) || text.len() < first.len() + last.len() || !text.ends_with(last) {
        return false;
    }
    let mut rest = &text[first.len()..text.len() - last.len()];
    for p in &parts[1..parts.len() - 1] {
        match rest.find(p) {
            Some(i) => rest = &rest[i + p.len()..],
            None => return false,
        }
    }
    true
}

impl Decl {
    /// The name the declaration is for (its rust path, or else its id)
    pub fn name(&self) -> &str {
        self.rust_path
            .as_deref()
            .or(self.id.as_deref())
            .unwrap_or("")
    }

    /// Whether the declaration holds for a call with these type arguments
    pub fn applies(&self, typ_args: &[String]) -> bool {
        match &self.typ_args {
            None => true,
            Some(alts) => alts.iter().any(|pats| {
                pats.len() == typ_args.len()
                    && pats.iter().zip(typ_args.iter()).all(|(p, t)| glob(p, t))
            }),
        }
    }
}

/// Reads a declarations file
pub fn read(text: &str) -> Result<Decls, String> {
    let d: Decls = serde_json::from_str(text).map_err(|e| e.to_string())?;
    if d.version != VERSION {
        return Err(format!(
            "declarations version `{}`, expected `{VERSION}`",
            d.version
        ));
    }
    for decl in d.declarations.iter() {
        if decl.rust_path.is_some() == decl.id.is_some() {
            return Err(format!(
                "`{}`: give one of `rust_path` and `id`",
                decl.name()
            ));
        }
        for l in ["alloc", "dealloc"] {
            if decl.row.contains_key(l) {
                return Err(format!(
                    "`{}`: a declaration cannot give `{l}`",
                    decl.name()
                ));
            }
        }
    }
    Ok(d)
}

/// The declarations for the standard library and vstd that come with the checker
pub fn std() -> Decls {
    read(include_str!("../../../decls/std.json")).expect("decls/std.json")
}

#[cfg(test)]
mod tests {
    use super::glob;

    #[test]
    fn globs() {
        assert!(glob("a*", "abc"));
        assert!(glob(
            "core::ops::range::Range<*>",
            "core::ops::range::Range<u64>"
        ));
        assert!(!glob(
            "core::ops::range::Range<*>",
            "core::ops::range::RangeInclusive<u64>"
        ));
        assert!(glob("*x*y", "axbxy"));
        assert!(!glob("ab*ba", "aba"));
        assert!(glob("u64", "u64"));
        assert!(!glob("u64", "u32"));
    }
}
