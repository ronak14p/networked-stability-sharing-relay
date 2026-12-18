Verdict: APPROVE
Blockers: 0

# Referee Review R2: Diff-Check and Sign-Off

**Manuscript:** *Networked Stability Sharing in Coupled Games: Rank Obstructions and Sharp Gyroscopic Relay Capacities*
**Scope:** I checked each R1 finding (P2-1, P2-2, P2-3 and minor notes 1–8) against the revised `manuscript.tex`, `lakefile.toml`, `lake-manifest.json`, `README.md`, `zenodo-metadata.json`, `lean_check.log`, `primary.log`, `independent.log`, `Manuscript.pdf` and `SHA256SUMS.txt`. I then re-ran every release gate from a clean shell. R1 cleared the mathematics, and the R2 edits are wording and packaging changes only, so I did not re-derive the mathematics.

**Result:** All three P2 findings are resolved. All minor notes except note 8, which needed no action, are applied. I found no new regressions.

---

## 1. Status of the R1 findings

| R1 item | Required change | R2 status |
|---|---|---|
| **P2-1** Build-configuration hygiene | Clean package names; exclude `.lake/` | **Resolved.** `lakefile.toml:1` reads `name = "stability_sharing"`. The top-level `"name"` in `lake-manifest.json` is `"stability_sharing"`, and the unrelated inherited name is gone. `SHA256SUMS.txt` has no `.lake` entry. The README tells packagers to exclude all of `.lake/`, including the dependency symlink, from release archives and from the checksum list. `lean_check.log` was regenerated after the rename (see §2). |
| **P2-2** Determinant expansions not disclosed | Table rows for star and capacity | **Resolved.** Star row (`manuscript.tex:427`): "The text expands the 3×3 determinant by hand. Lean takes the star cubic as input." Capacity row (`manuscript.tex:429`): "Lean takes χ as input. Its 3×3 determinant expansion, the matrix shift and boundary optimization are in the text." The README's "Proof coverage" list now makes the same disclosure. |
| **P2-3** Abstract overstates nonlinear check | "concrete nonlinear dissipation estimate" | **Resolved.** `manuscript.tex:25` now reads "… a variational crossing theorem and the concrete nonlinear dissipation estimate." This agrees with table row 9 ("concrete derivative inequality … General norm estimate … in the text"). |
| Minor 1 (Thm. 2 wording) | Clarify monotone range | Applied (`manuscript.tex:108–110`): "As \|k\| increases from √(ma) to h, the decay rate −α(M) increases strictly from zero to (m−a)/2." |
| Minor 2 (Cor. 5 proof) | "generally" → "therefore" | Applied (`manuscript.tex:206–208`), with the supporting reason stated. |
| Minor 3 (Intro) | Mention trace condition | Applied (`manuscript.tex:42`): "requires the trace condition 3r<m−a−b and one strict inequality per edge." |
| Minor 4 (Table row 4) | "proved in the text" | Applied (`manuscript.tex:425`). |
| Minor 5 (Cor. 8 hypotheses) | Scalar vertices; path with donor at end | Applied (`manuscript.tex:328–333`). |
| Minor 6 (Lyapunov DOI) | Add DOI | Applied (`manuscript.tex:477`). |
| Minor 7 ("independent" script) | "companion script" | Applied (`manuscript.tex:441`). The referee-written script is now cited separately as the independent check (`manuscript.tex:447`). |
| Note 8 (single-population remark) | No action required | Unchanged, as expected. |

## 2. Re-run release gates

All commands were run from the package directory in Bash after `source env.sh`. Outputs were written to a scratch location, so I did not modify any shipped file.

| Gate | Result |
|---|---|
| `nice -n 15 lake build --offline` | exit 0, `Build completed successfully (8716 jobs).`, 0 warnings, 0 errors |
| `lean --version` | 4.33.1 (commit 819816b2), as pinned |
| Regenerated `lean_check.log` | Byte-identical to the shipped log |
| Axiom report | 48 `depends on axioms` lines, every one exactly `[propext, Classical.choice, Quot.sound]` (0 others) |
| Coverage | The 48 `theorem` names in `StabilitySharing/*.lean` equal the 48 printed targets (set difference empty) |
| Forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `partial`, `opaque`, `@[extern]`, `set_option`, `decide`) | none |
| `python3 verify_primary.py` | exit 0, `PASS total 6389 in 16 groups`, byte-identical to `primary.log` |
| `python3 verify_independent.py` | exit 0, `TOTAL 26536/26536 checks passed in 98 groups`, `ALL PASS`, 0 FAIL; output matches `independent.log` |
| `sha256sum -c SHA256SUMS.txt` | all 24 entries OK. No `.lake/` path listed. The only unlisted files are the checksum file itself and the referee reports. |

## 3. PDF and leak hygiene

- `Manuscript.pdf`: 8 pages, US letter.
- `pdftotext Manuscript.pdf -` contains 0 `??` and 0 "undefined" references or citations.
- **The PDF matches the source.** A clean scratch recompile of `manuscript.tex` with tectonic exits 0, and its extracted text is identical to the shipped PDF's.
- **The recompile is clean.** It gives 0 Overfull, Underfull or LaTeX warnings. The only messages are host font-configuration notices that do not come from the document.
- **No leaks.** I scanned the PDF text, `manuscript.tex`, `README.md`, `zenodo-metadata.json`, `lakefile.toml`, `lake-manifest.json`, all logs, all Lean sources, both Python scripts, `env.sh` and `SHA256SUMS.txt`. The search covered internal ticket codes (`D-####`, `C-####`), the workspace lane code, home-directory paths, host nicknames, private `100.x.x.x` addresses and the stale inherited package name. There were **zero matches**.

## 4. Residual notes (non-blocking)

- The local `.lake/packages` is still a symlink into the build machine's home directory. This is acceptable because `.lake/` is local build state: it is excluded from `SHA256SUMS.txt`, and the README says to keep it out of every release archive. Packagers must follow that instruction when they create the deposit archive.

---

Verdict: APPROVE
Blockers: 0

(0 P0, 0 P1, 0 P2 remaining. All R1 P2 findings are resolved and I found no regressions.)
