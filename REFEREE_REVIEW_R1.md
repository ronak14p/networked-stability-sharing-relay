# Referee Review R1: Independent Mathematical and Lean 4 Audit

**Manuscript:** *Networked Stability Sharing in Coupled Games: Rank Obstructions and Sharp Gyroscopic Relay Capacities*
**Artifacts audited:** `manuscript.tex`, `Manuscript.pdf`, `StabilitySharing.lean`, `StabilitySharing/*.lean` (9 modules), `verify_primary.py`, `primary.log`, `lean_check.log`, `README.md`, `zenodo-metadata.json`, `lakefile.toml`, `lake-manifest.json`
**Referee artifacts:** `verify_independent.py`, `independent.log`, this file

**Summary:** I found no mathematical or formal errors (0 P0, 0 P1). I also found no gap in the rank/multiplicity argument. Three P2 items need edits before release: one packaging/hygiene fix and two wording fixes to the formalization scope.

---

## 1. Lean 4.33.1 build and trust base

| Check | Result |
|---|---|
| `lean --version` | 4.33.1 (commit 819816b2), as pinned in `lean-toolchain` |
| `source env.sh && nice -n 15 lake build --offline` | exit 0, `Build completed successfully (8716 jobs)`, no warnings or errors |
| Each module re-elaborated from source (`lake env lean StabilitySharing/<M>.lean`, all 9) | zero output: no errors, warnings or linter messages |
| Root module `StabilitySharing.lean` re-elaborated | 48 `#print axioms` lines, all exactly `[propext, Classical.choice, Quot.sound]` |
| Coverage | The 48 `theorem` declarations in `StabilitySharing/` match the 48 `#print axioms` targets exactly (set diff empty) |
| Forbidden tokens (`sorry`, `admit`, `axiom `, `native_decide`, `unsafe`, `implemented_by`, `partial`, `opaque`, `@[extern]`, `set_option`, `decide`) | none in any `.lean` file |

**Signature audit (vacuity / hidden hypotheses).** I read every main signature.
- No hypothesis is contradictory, and no conclusion is tautological.
- `pooling` takes `traceEq` (trace = sum of root real parts) as a hypothesis. `negativeTrace` separately proves the complex-matrix version, and the table says "averaging … in the text". The boundary is honest.
- `branchCount` assumes continuity and the min–max sandwich. The table discloses this ("Indexed crossings assume continuity and sandwich bounds").
- `network`/`starNetwork` are stated in diagonal coordinates with `finrank (range K) < card ι`. That is the rank hypothesis with no extra assumption, and the conclusion is a genuine eigenpair with `‖v‖ = 1`.
- `capacity`/`rateCapacity` assume `0 < a`, `0 < b`, `0 ≤ r`, as in the paper's standing model.
- `stable3` exactly encodes "every complex root x+iy satisfies x<0", through the real part and (imaginary part)/y equations.
- `gramCertificate` is the derivative of the Gram form along `N − sI = M`.
- `synthesis` instantiates `N` with `A=m−r`, `C=b+r`, so `A−C=a+r` and `N = M + rI`.

All of this is correct.

## 2. Mathematical correctness and statement-to-prose fidelity

I checked every numbered result line by line, and re-derived each by hand before the computer checks.

- **Prop. 1 (Component law)**:
  - Skew cancellation, the trace identity and α ≥ −Σg/n are all correct.
  - H-skew maps become Euclidean-skew under x = H^{1/2}ξ (verified: H^{1/2}ZH^{−1/2} is skew).
  - The gauge identities are correct.
- **Thm. 2 (Threshold and saturation)**:
  - The characteristic polynomial is t² + (m−a)t + δ, the abscissa formula is correct, and h² − ma = (m−a)²/4.
  - The decay rate increases strictly on |k| ∈ [√(ma), h] and plateaus at (m−a)/2 beyond h.
  - At |k| = h the double root is defective (rank(M−λI)=1, verified exactly).
  - Lyapunov certificate: adj(M)M = δI and M + adj(M) = (tr M)I give M^⊤P + PM = −2(m−a)δI exactly. P ≻ 0 holds iff δ > 0.
- **Cor. 3 (Matched capacity)**:
  - The per-channel criterion and the Frobenius budget B > Σ mᵢaᵢ are correct.
  - The isotropic σ_min(K) > √(ma) criterion follows from the SVD reduction. I tested it against exact Sylvester positivity of KᵀK − maI, for 150 random non-diagonal K.
- **Thm. 4 (Rank and localization)**:
  - The Schur reduction B(t) = D − tI − Kᵀ(A+tI)⁻¹K is correct. The null-space isomorphism is correct (injective because x is determined by y, surjective by construction).
  - Upper bound fᵢ ≤ λᵢ − t: correct.
  - Lower bound from dim(span(e₁..e_{i+r}) ∩ ker K) ≥ i: correct.
  - **Multiplicity:** if indices i₁ < … < i_s select one value t, then f_{i₁}(t) = f_{i_s}(t) = 0. Ordering forces every intermediate slot to zero, so nullity B(t) = geometric multiplicity ≥ s. The argument is correct and complete.
  - **General basis:** the min–max proof never uses diagonal coordinates, so it holds for general SPD A and D. Lean is diagonal, and the table says so.
  - **Variational paragraph:** correct. The case t* = λ₁ is covered by B(λ₁) ⪯ 0, and the max(t, λ_d) regularization matches `network`.
  - **Sharpness:** correct.
  - **Subtle-gap search:** I tested repeated receiver eigenvalues with non-isotropic A and generic rank-r K (exact nullity of M − λI ≥ mult − r). I also tested a Hall-condition check on every consecutive window, with exact Sturm counts that include multiplicity. I found no gap.
- **Cor. 5 (Donor-centered star)**:
  - The cubic (t+m)(t−a)(t−b) + X(t−b) + Y(t−a) is correct, with sign change on [min(a,b), max(a,b)].
  - The coefficient argument bX + aY ≥ a(X+Y) > mab + a²(m−b) is correct.
  - With distinct rates the root lies strictly between them. For k ≥ 3, the k−1 count follows from Thm. 4 (verified for k = 2..6).
- **Cubic criterion (Sec. 5)**:
  - The necessity factorization is correct.
  - The substitution identity 8x³ + 8dx² + 2(d²+q)x + dq − c = 0 is verified exactly.
- **Thm. 6 (Exact capacity region)**:
  - The inverse formulas (1) are correct.
  - 0 < c < dq < mq gives both strict lower bounds.
  - Construction: q = e, c = de/2; the increments sum to e and both are positive.
  - The shift to (m−r, a+r, b+r) keeps the denominator m+b.
  - F and G match the shifted walls exactly.
- **Best-rate paragraph**:
  - (m+b)F′ = 2(m−r)(d−3r) and (m+b)G′ = 2(b+r)(d−3r) are verified exactly.
  - The wall gains give χ = (t+r*)²(t+r*+d−3r*) exactly.
  - Random designs inside the cap box never beat r*.
- **Orientation remark**:
  - F+G = (m−r)(a+b+2r) − (a+r)(b+r) is symmetric in a and b, and it is the infimum of X+Y.
  - Worked numbers (27/2, 5/2), (108/7, 4/7), (14,3) and (16,1) are all correct.
  - The opening example (5,1,1) with gains (9,1) gives t³+3t²+t+1, which is stable. Gains (8,1) are unstable, and no direct star allocation works.
- **Thm. 7 (Trace-optimal relay)**:
  - X* = F(s) and Y* = G(s); L = H = 0; N³ = 0; (N²)₁₃ = kw ≠ 0. The Hurwitz margin is 8s³.
  - The completed-square identity −d/dt(vᵀPv) = s⁵|v|² + s|z|² + s³|sv−u|² + s|su−z|² is verified as an exact matrix identity in the field ℚ(√X*, √Y*). The check does not use the coordinate change in `verify_primary.py`.
  - λ_min(P) ≥ s⁴ and λ_min(Q) ≥ s⁵.
  - Minimality holds: the trace-limit family has q′ = ω² ≥ 0 and c′ = 0, which forces X ≥ X* and Y ≥ Y*.
  - Defectiveness: the transient prefactor grows like t².
- **Cor. 8 (Cover)**: correct (block-diagonal spectrum, summed certificates, Lyapunov integral).
- **Sec. 6 / Prop. 9 (Nonlinear)**:
  - ṗ = 2p(1−p)f and ẋ = (1−x²)f are correct.
  - The own-game payoff matrix gives (Sx, −Sx).
  - x·f = xᵀSx holds pointwise.
  - The general bound is correct, since ‖diag(xᵢ²)‖ ≤ ‖x‖².
  - Example (3,1,2): V = 6x² − 16xy + 14y² is correct. The quartic expansion and the SOS certificate are verified as exact polynomial identities.
  - V̇ ≤ −2R on R ≤ 1/36 is verified exactly on a 2,820-point rational grid.
  - R ≤ V ≤ 20R holds, and invariance with V(t) ≤ V(0)e^{−t/10} follows. An RK4 integration agrees.
  - Local and global claims are stated honestly (Sec. 7: "local interior equilibrium").

**Formalization boundary:** generally accurate and candid. The exceptions are P2-2 and P2-3 below.

## 3. Independent verification (`verify_independent.py` → `independent.log`)

`verify_independent.py` is pure standard-library Python, written from the manuscript statements without reusing `verify_primary.py`. It uses:
- Exact `Fraction` arithmetic for Faddeev–LeVerrier characteristic polynomials, Sturm sequences with square-free iteration (real-root counts with multiplicity on closed intervals), exact rank, Sylvester criteria and exact Hurwitz determinants.
- Exact matrix identities over ℚ(√X, √Y).
- Numerical checks: Durand–Kerner roots, Jacobi eigenvalues and RK4, all with explicit tolerances.

Negative controls violate each hypothesis in turn:
- k² ≤ ma (a positive real root, found by exact Sturm count)
- symmetric (non-skew) coupling (always unstable; energy leaks)
- a star K₁,ₖ with distinct rates, every gain choice, and m ≤ a+b
- relay with m ≤ a+b
- relay gain w = 0
- each gain exactly on its wall
- undercutting X* or Y*
- a full-rank interface r = d (removes every positive mode, so r < d is necessary)
- one underfunded matched channel under a large budget
- a wrong-sign payoff transfer

Command: `source env.sh && nice -n 15 python3 verify_independent.py > independent.log`

Result: **`TOTAL 26536/26536 checks passed in 98 groups` / `ALL PASS`** (exit 0, about 4 s).

I also re-ran `verify_primary.py`. Its output matches `primary.log` byte for byte (6,389 checks, 16 groups).

## 4. Prior art, bibliography, PDF and leak hygiene

- **Citations** (checked against the Crossref and Zenodo APIs):
  - Mertikopoulos–Sandholm (JET 177, 315–364, 2018), Crauel–Damm–Ilchmann (JDE 234, 412–438, 2007) and Lelièvre–Nier–Pavliotis (JSP 152, 237–274, 2013): titles, authors, volumes, pages and DOIs all correct.
  - Lyapunov (IJC 55, 531–534, 1992): matches the Crossref record.
  - The four prior Zenodo DOIs 10.5281/zenodo.25201110, 25205966, 25205986 and 25217890 resolve to the cited titles, author and year.
  - The context sentences describing P1–P4 (single-population control, unrestricted aggregate sharing, constrained strategy graphs, discrete updates) agree with the deposited abstracts.
  - The classical books and the Routh/Hurwitz references are correct.
  - Attribution is honest: the paper frames its contribution as the cost of a prescribed sparse interface and credits rotation stabilization to the control literature.
- **PDF**:
  - 8 pages, letter size, all fonts embedded.
  - `pdftotext` shows no `??`, no undefined references or citations, and no broken formatting.
  - A clean scratch recompile with tectonic gives zero Overfull/Underfull/LaTeX warnings, and its text is identical to the shipped `Manuscript.pdf`. The PDF is current with the source.
- **Leaks**: the manuscript, PDF, README, Zenodo metadata, Lean sources and Python contain no internal ticket codes, no home-directory paths, no host nicknames and no private IP addresses. **Exception:** the build configuration (P2-1).

---

## Findings

### P0: none

### P1: none

### P2 (fix before release)

**P2-1: Build-configuration hygiene: an internal identifier and an inconsistent manifest.**
- **Problem 1:** `lakefile.toml:1` sets the Lake package `name` to a string containing an internal workspace date/lane code. This file ships with the code and is visible to anyone who downloads the deposit.
- **Problem 2:** `lake-manifest.json` (last lines) has top-level `"name": "formal_conjectures"`, which is inherited from an unrelated project. It does not match the lakefile.
- **Problem 3:** `.lake/packages` is a symlink into a home-directory path on the build machine.
- *Fix:*
  1. Set `name = "stability_sharing"` in `lakefile.toml`.
  2. Set `"name": "stability_sharing"` in `lake-manifest.json`.
  3. Rebuild offline and regenerate `lean_check.log`.
  4. Exclude the whole `.lake/` directory from every archive or deposit.

**P2-2: The formalization table does not disclose that the 3×3 determinant expansions are done by hand.**
- `star`, `starRoot`, `floors`, `capacity` and `rateCapacity` take the star cubic and the relay polynomial χ(t) as given. No Lean declaration connects them to `det(tI − M)` of the 3×3 matrices. Row 2 discloses the analogous step for the pair ("Determinant identification … by hand"), but rows 5 and 6 do not. `synthesis` checks only the tuned case.
- *Fix:* in `manuscript.tex`:
  - Line 429 (row 5): append "Determinant expansion of the star cubic is by hand."
  - Line 431 (row 6): change to "… Determinant expansion of χ, matrix shift and boundary optimization are in the text."

**P2-3: The abstract overstates the nonlinear formal check.**
- `manuscript.tex:25` says "Lean checks … the nonlinear estimate." Lean (`nonlinear`) checks only the concrete (m,a,k) = (3,1,2) derivative inequality. The general bound in Prop. 9 is by hand, as table row 9 (line 437) correctly says.
- *Fix:* change "and the nonlinear estimate" to "and the concrete nonlinear dissipation estimate".

### Minor / Notes (optional)

1. **Wording, Thm. 2** (`manuscript.tex:113–114`): "increases strictly with |k| from √(ma) to h" can be misread as the decay rate going from √(ma) to h. *Suggested:* "as |k| increases from √(ma) to h, the decay rate increases strictly from 0 to (m−a)/2".
2. **Cor. 5 proof** (`manuscript.tex:211–212`): "generally have a nonzero donor coordinate" understates what is proved. With distinct rates and nonzero gains, a mode with x = 0 would need a coordinate eigenvector in ker K, which is impossible. So the donor coordinate is *always* nonzero. *Suggested:* replace "generally" with "therefore".
3. **Intro** (`manuscript.tex:41–42`): "just one strict inequality per edge" leaves out the trace condition 3r < d. *Suggested:* "… per edge, beyond the trace condition".
4. **Table row 4** (`manuscript.tex:427`): "are proved here" is ambiguous next to Lean names. *Suggested:* "are proved in the text".
5. **Cor. 8** (`manuscript.tex:331–335`): the statement implicitly assumes scalar vertices and that each pair or triple is a path in the allowed graph, with the donor at one end of each triple. *Suggested:* state both explicitly.
6. **Lyapunov reference** (`manuscript.tex:475–478`): add `\doi{10.1080/00207179208934253}` for consistency with the other journal entries.
7. **Line 443**: "The independent script `verify_primary.py`" is author-written. "Independent" presumably means independent of Lean. *Suggested:* "The companion script".
8. **Note:** the remark that tree rigidity in the single-population setting comes from leaf deletion of circulations (lines 50–55) is plausible and agrees with the P3 abstract (parity relation and cycles). Its specific mechanism cannot be confirmed from the abstract alone.

---

Verdict: REQUEST_CHANGES
Blockers: 0

(0 P0, 0 P1. Three P2 edits are required before release: P2-1 `lakefile.toml:1` / `lake-manifest.json` / `.lake/` exclusion; P2-2 `manuscript.tex:429,431`; P2-3 `manuscript.tex:25`. Once they are applied, this referee would APPROVE without re-review of the mathematics.)
