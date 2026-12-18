# Networked Stability Sharing in Coupled Games
## Rank Obstructions and Sharp Gyroscopic Relay Capacities

Ronak Patel, Avon Labs

[Manuscript](Manuscript.pdf) · [LaTeX source](manuscript.tex) · [Lean entry point](StabilitySharing.lean) · [Exact checks](verify_primary.py)

The donor's location determines whether a balanced three-game tree can stabilize two receivers. The paper gives separate capacity bounds for both links at every strict rate, a triple-pole synthesis and quadratic certificate, a rank obstruction for direct links, and a nonlinear replicator example.

### Reproduction

Use the supplied Lean 4.33.1 toolchain and cached Mathlib dependency tree. The environment helper configures the local build. On a fresh machine install the pinned dependencies before the offline step. The entire `.lake/` directory is local build state, including any dependency symlink. Exclude it from every release archive and from `SHA256SUMS.txt`. Run from this directory in Bash.

```bash
source env.sh
nice -n 15 lake build --offline
{ nice -n 15 lean --version && nice -n 15 lake env lean StabilitySharing.lean; } > lean_check.log 2>&1
nice -n 15 python3 verify_primary.py > primary.log
nice -n 15 python3 verify_independent.py > independent.log
nice -n 15 tectonic manuscript.tex && mv manuscript.pdf Manuscript.pdf
```

The root module prints dependencies for 48 theorem declarations. The [Lean log](lean_check.log) contains only the standard logical dependencies propext, Classical.choice and Quot.sound. The [companion log](primary.log) records 6,389 rational checks in 16 groups. The [independent script](verify_independent.py) runs 26,536 exact and numerical checks in 98 groups, recorded in [independent.log](independent.log). Both scripts use only the Python standard library.

### Proof coverage

The nine numbered results are mapped to declarations in Section 8. All names use the Sharing namespace.

* Core and Spectrum handle cancellation, trace and real-coordinate spectral calculations.
* Pair and Game handle two-channel certificates, the binary payoff model and concrete nonlinear dissipation.
* Rank and Network prove a variational crossing and construct a positive real eigenpair for a rank-deficient array in diagonal coordinates. The branch argument assumes continuity and interlacing bounds. The paper supplies the min–max argument, multiplicity count and reduction by orthogonal bases.
* The paper expands the star and relay determinants by hand. Lean takes the resulting cubics as input. Capacity and Cubic establish the two-edge feasibility test and the cubic criterion. Relay verifies the gains, nilpotence and Lyapunov form.
* The graph assembly, ODE consequences, general nonlinear norm bound and optimization at the closed rate boundary are mathematical arguments in the paper.

The prior-series references use the supplied bibliographic records. This local research package makes no priority or peer-review claim. The metadata file is a draft for a preprint. See [LICENSE](LICENSE) for CC BY 4.0 manuscript terms and MIT code terms.
