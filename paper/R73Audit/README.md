# exact_article73 recursive audit

Audit target

    GoldbachBelowTwo.Hydra051.Cut59.exact_article73

Root source

    paper/article73/Article73.lean

This audit separates three layers that must not be conflated.

1. Source import recursion over the available Lean files.
2. Kernel axiom output recorded for the previously built theorem object.
3. Declaration-level recursive traversal, provided as R73RecursiveAudit.lean.

## Current result

The source scan reached 480 source files and 709 source-to-source import edges.

The source files came from these locations.

| location | files |
|---|---:|
| release/paper/article73 | 402 |
| journal051/source/agentwork | 72 |
| release/support | 6 |

The journal051/source/agentwork files are remote build inputs. They are not all present in the public release tree.

The recursive source scan also found 65 unique custom modules available only as .olean objects and 77 .olean import edges. Their sizes and SHA-256 values are in olean_hashes.tsv. The most direct unresolved chain is

    Article73 -> Article72 / Article65 -> ... -> EKHolRead051 -> Kernel236 -> Arch236

Kernel236.lean is present in a remote agentwork directory. Arch236 is available only as

    journal051/evidence76/peer1/mesh108u/hot/Arch236.olean

No matching Arch236.lean was found in the audited source roots.

A second unresolved custom import is

    Normalization255.lean -> CommonOrd255

No CommonOrd255.lean or CommonOrd255.olean was found in the audited roots.

## Axiom evidence

The existing recorded theorem output is in paper/verification/article73.txt.

    'GoldbachBelowTwo.Hydra051.Cut59.exact_article73' depends on axioms: [propext, Classical.choice, Quot.sound]

The source declaration scan, after removing Lean comments, found zero declarations or tokens for

    axiom, opaque, constant, sorry, admit tactic, native_decide,
    implemented_by, unsafe

The word admit still occurs in two ordinary ways. SeedMeasure60 has a theorem whose name is admit, and Kernel236 calls a field named Petersson.admit. Neither is a Lean proof-hole token. The raw hits are retained in source_declaration_hits.json.

The standard-axiom output does not establish source completeness. It only describes the theorem object that was previously built with its imported environment.

## Fresh replay status

A fresh source replay of the complete closure was not accepted. The available snapshot lacks the custom source/object inputs listed above. Consequently this audit does not certify that exact_article73 has no hidden black-box dependency.

R73RecursiveAudit.lean is the kernel-level checker to run after all missing source modules and their dependencies are restored. It rejects unsafe or partial declarations, proof placeholders, and axioms other than propext, Classical.choice, and Quot.sound.

## Conclusion

The available evidence proves a conditional theorem object with the recorded three standard axioms. It does not prove a complete source-level, recursively reproducible formalization. The absence of source for Arch236, the unresolved CommonOrd255, and 65 custom .olean-only modules are concrete audit findings.
