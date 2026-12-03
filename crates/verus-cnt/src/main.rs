//! `verus-cnt check <export.json>...`: check the bounds in exports written by the Verus fork's
//! `-V emit-cnt=<path>`, and print a verdict per function and label

use cnt_check::{FunctionResult, Verdict};

fn usage() -> ! {
    eprintln!("usage: verus-cnt check [--json] <export.json>...");
    std::process::exit(2)
}

fn main() {
    let mut args = std::env::args().skip(1);
    if args.next().as_deref() != Some("check") {
        usage();
    }
    let mut json = false;
    let mut files = Vec::new();
    for a in args {
        if a == "--json" {
            json = true;
        } else {
            files.push(a);
        }
    }
    if files.is_empty() {
        usage();
    }
    let mut refuted = 0;
    let mut all: Vec<(String, Vec<FunctionResult>)> = Vec::new();
    for f in files {
        let text = std::fs::read_to_string(&f).unwrap_or_else(|e| {
            eprintln!("{f}: {e}");
            std::process::exit(2)
        });
        let ex = cnt_exchange::read(&text).unwrap_or_else(|e| {
            eprintln!("{f}: {e}");
            std::process::exit(2)
        });
        let results = cnt_check::check(&ex);
        for r in results.iter() {
            for l in r.labels.iter().flatten() {
                if matches!(l.verdict, Verdict::Refuted { .. }) {
                    refuted += 1;
                }
            }
        }
        all.push((f, results));
    }
    if json {
        let v: Vec<_> = all
            .iter()
            .map(|(f, r)| serde_json::json!({ "file": f, "functions": r }))
            .collect();
        println!("{}", serde_json::to_string_pretty(&v).unwrap());
    } else {
        for (f, results) in all.iter() {
            println!("{f}");
            for r in results {
                match (&r.labels, &r.skipped) {
                    (Some(ls), _) => {
                        for l in ls {
                            match &l.verdict {
                                Verdict::Proved => println!("  {} {}: proved", r.id, l.label),
                                Verdict::Refuted { reason } => {
                                    println!("  {} {}: REFUTED: {}", r.id, l.label, reason)
                                }
                                Verdict::Unknown { reasons } => {
                                    println!(
                                        "  {} {}: unknown: {}",
                                        r.id,
                                        l.label,
                                        reasons.join("; ")
                                    )
                                }
                            }
                        }
                    }
                    (None, s) => println!("  {}: skipped ({})", r.id, s.as_deref().unwrap_or("")),
                }
            }
        }
    }
    std::process::exit(if refuted > 0 { 1 } else { 0 })
}
