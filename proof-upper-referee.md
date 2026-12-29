# Referee report on `proof-upper.md` (β_c(ℤ³) ≤ ½ log(626/401))

2026-12-28, branch `agent/v-proof`. Reader: an AI agent, a session of the same model family as the authors. Every
statement of sections 1 to 11 was derived again by hand from the text before any other report, referee note or
verifier source was opened. The one later look: the list of plane names that the two verifiers accept (finding 1).

## Verdict

**No ERROR. One GAP, which does not touch the bound: it concerns files that Theorem 2 covers by its wording and the file
`cert8_626_401` does not use.** Four places are unclear, a few are typographical. I found nothing that affects Theorem 1.
The finite computation itself was repeated only in double precision [float], except checks 10 to 12, which were
repeated exactly.

## Findings

| # | class | place | finding | repair |
|---|---|---|---|---|
| 1 | GAP, not for this file | section 8, (8.1); section 9.2; Theorem 2 | Theorem 2 speaks of every file of the form of section 11. That form, and both programs, admit `H y`, `H z` lines and blocks on x and z. (8.1) splits the `H` lines into `H x` and "N diagonal" only, and 9.2 drops only ⟨𝓗_y⟩. For the other site planes nothing is said. The present file has `H x`, `H xy` and blocks y, yz, xy, so Theorem 1 is complete | write ⟨𝓗_site⟩ for all lines and blocks with N ∈ {x, y, z}; Lemma 3.1 gives ≥ 0 for each |
| 2 | UNCLEAR | end of section 10, "1: form" | Check 1 also carries a hypothesis: a key of a `P` line must be a difference of a pair in W, otherwise G_b(y) in 9.1 is a mean over the empty set. Check 9 has a second role, too: it puts all table sites (\|x\|₁ ≤ 2) into W, not only 0 and its neighbours | name both uses (see the table below) |
| 3 | UNCLEAR | 1.1 | β_c is defined as an infimum over K. That it is the usual critical point (no order at any K below, order at every K above) uses that inf_n m_n(K) does not decrease in K (GKS). 1.3 mentions the Lean lemma only as "not needed" | one sentence: with monotonicity the definition agrees with the usual one; the bound for the infimum does not need it |
| 4 | UNCLEAR | 6.1 against 2 to 5 | x₁ is a site coordinate in sections 2 to 5 and 1 − cos k₁ in section 6; 6.8 uses x₁ = −1, 2 again for layers | another letter for 1 − cos k_i |
| 5 | UNCLEAR | 5.3 | (5.9) is stated before 𝒲, χ(p), d, M are defined, and "o(1)" there is −dM/(L−d+1) − 2Σ\|χ\|/L with d < L needed. True, but the reader finds the condition only at the end | state the explicit error in (5.9) |
| 6 | TYPO | throughout | w is a spectral weight, a word weight w(b), and the largest layer in 5.4; C is a constant, C_L, a set of − spins (3.4) and C_A (5.4); θ is a reflection and the four-spin weight of 6.6; N is a plane and N(p); equation numbers run 5.9, 5.7, 5.8 | rename |

## What was derived, by the points of the request

**(a) Section 6.** 6.2 to 6.4: the split at u = 0 and the term d(p) have the right sign. Lemma 6.2 needs only t ≤ 2 and
Δ > 0; degenerate pairs drop out of (6.8). (6.11) to (6.21) agree with my own derivation. 6.8: the regions are disjoint and
unjoined, and the counts (4, 5, 4 − β, 4 fixed neighbours) are right; sites such as (−1, y) that touch a tip and an
exclusive spin are fixed outside spins, which the argument allows. (6.22): the factor ½, the exchange symmetry and
Ω > 0 are right. (6.24) to (6.27): the extremes r^{±d}, the tip ratio (rϱ+1)/(ϱ+r), the inverse of the cone and Jensen are
right; the sign of c is not used. Counting 4, 8, 4 is right. 6.10: grid points only, x_a = 0 is trivial, six orders give the
weights ⅓, ⅙, ⅙, ⅓ of (6.30).

**(b) Diagonal planes.** Lemma 3.3 holds from L = 2n + 2 on (one outside site may then touch two faces; (M) does not mind).
C is a finite sum over the sets of a fixed file; it depends on neither L nor n. The order of limits is right: k fixed, then
L → ∞, then the inequality for every k with one C. 7.1: |h| ≤ c/|k|², uniform tail c′δ, m_{i,L} bounded.
(7.2) to (7.4) are right.

**(c) Exponent −1.** (5.10), the powers of T, and the bound 1/(L − 2w + 1) are right, w = 0 included.

**(d) Charges.** Moving h(c)s_L(c) of a free class to |h(c)| is in the unfavourable direction, and the absolute value is
taken after all lines are added. δ and δ_E bound the change of the left side of (8.1), and everything after it is formed
from the rounded weights, so nothing is counted twice or omitted. Only copies A ⊆ W enter a class average; copies partly
outside W are not needed, since any single copy has the mean s_L(c).

**(e) Hypotheses and checks.**

| hypothesis | used in | guaranteed by |
|---|---|---|
| r > 1, m > 0 | everywhere, 10 | 1, 8 |
| P(0) > 0 | last line of 10 | 2 |
| P(k) ≥ 0 | (6.31), (6.32) | 6 |
| A, B of a `T` line isometric and in W | 9.1 | 3 |
| keys of `P` lines are differences in W | 9.1 | 1 |
| `F diag` on y₁ ≥ y₂; `F e`, `F d` on y₁ ≥ 0 | (3.2) with Cor. 3.4; (5.7) | 4 |
| θI′ = I′, 𝓢 one open side, C on the plane | Lemma 3.5 | 5 |
| 0 and neighbours in I (tables fit into W); c^{(n,β)} given | 9.1, (6.28) | 9 |
| (6.25); (6.26); (6.27) | cone; cone; μ² | 10; 11; 12 |
| `H` sets in the closed half space, equal parity | Lemmas 3.1, 3.2; (2.1) | 13, 14 |
| J* ≥ χ₀ + J₀, S_i⁻ ≤ S_i ≤ S_i⁺ | 9.1, 9.2 | 15 |
| x ∉ B, \|B\| odd | (4.1) | 16 |
| `E` sets in x₁ ≥ 0, equal parity | Lemma 5.1, (2.1) | 17 |
| margin(b) ≥ m for all b | 9.2 | 8 |

No hypothesis is without a check. "Matrices complete" (5) and "nonempty" (13, 17) are format, not needed by the proof.

**(f) Could it prove something false?** Sections 2 to 7 hold at every K > 0, also below β_c. There q_L → 0 and m_k → 0,
so (9.2) says that no file can pass. The only step that prevents a false bound is the finite one, checks 6 and 8: P ≥ 0
together with margin ≥ m at **every** word. So a wrong factor in an analytic row could give a false bound without any
visible sign, and each row was tested against the model (below).
*Two dimensions:* P(0) > 0 is required, and then J₀ = ∫P/(2ε) diverges; Lemma 7.1 fails (1/|k|² is not integrable). There is no
statement in d ≤ 2. *Other lattices:* the four in-plane neighbours, triangle-freeness and the common-neighbour counts of
6.6 to 6.9 are those of ℤ³.
*Trial:* the file with r replaced by 1.5505 (K = 0.21929 < β_c) fails check 6 (P down to −20) and check 8 (margin −660).
This shows only that the file is tied to its r.

## Tests (`rs/proofref`, logs `proofref_runs/`)

Own code, written from the text only.

| program | what | result |
|---|---|---|
| `spec` | full diagonalisation of T, layer a circulant graph with 8 or 10 sites, four K, L = 4, 6, 10 [float] | (5.4), (5.5), N, E, B, 𝒱 from the tables (6.13) to (6.21) against (6.6): differences at most 7·10⁻¹⁰. (6.5), (6.7) hold at 200 random (α, γ, η, t) per momentum. (5.10) equals the trace with T⁻¹ (10⁻⁹). Lemma 5.1 and (5.9) hold also for the worst function of a small space (least eigenvalue); the error terms are needed: the form is negative for some cases |
| `cond` | regions 𝓡_i built from the definition on the torus of side 10, all 2¹⁸ inner states, tables of the file, 3,200 starts per case with greedy minimisation over the 48 to 52 outside spins [float] | regions do not meet or touch; E[c] − μ² ≥ 1.3·10⁻⁶ in all cases, no violation |
| `kappa.py` | checks 10, 11, 12 [exact] | all hold: 64 + 256 + 3·1024 inequalities; least slack in (6.27) 1.4·10⁻¹³ |
| `mc61` | **Proposition 6.1 as a whole**, F_L(k) − s(k; m_L) at every momentum; L = 10 (nine K from 0.048 to 0.44), 12, 16 [MC] | no violation beyond 3σ. Largest s/F at K = 0.22269: 0.69 at k = (π, 0, 0), L = 12 (F = 0.402 ± 0.004, s = 0.278); 0.81 at L = 16 with a large error (F = 0.29 ± 0.02, s = 0.23). *Control:* with 𝐝 halved the inequality fails there by 4.5σ, with 𝐝 dropped by 61σ. v₀ lowered by 10 % is not detected |
| `cube` | Lemmas 3.2, 3.3, Corollary 3.4, exhaustive, d = 2, L = 4, n = 1, five K [float] | hold; the diagonal form is negative on the torus (−0.04 at K = 0.3) and not on the square, as the text says |
| `eval` | whole of section 11, all 4,194,304 words [float] | column B reproduced: classes 1/146/7080/7463, 170,607 copies, h(∅), R, χ₀, J, eight S_i, least margin 7.51337·10⁻⁵ at word 914221, none below the claim. Least P found by 2,925 descents 2.06·10⁻⁶ near X = (0.982, 0.982, 0.983) |
| `eval`, L = 64 | the inequality (9.2) with the constants J_L, S_{i,L} of the torus, at K of the file [MC] | mean margin 0.013305 ± 0.000002, P(0)q_L = 0.0851 ± 0.0003; (6.32) holds with slack 0.00997 ± 0.00004. Of ⟨𝓗_diag⟩ only the blocks were measured (yz 6.0·10⁻⁴, xy 0.9·10⁻⁴, both positive), not `F diag` and `H xy`, and the o(1) terms were not computed. So this is a consistency test of what limit 6 of section 12 calls missing, and a weak one: q_L is far above the claim |

At K ≠ K(file) the tables c^{(n,β)} were raised by a constant where (6.27) failed, and the least admissible κ were used.

## Not checked

* The exact arithmetic of the two verifiers, and their proved enclosures of Γ, J*, S_i. My values are floating point.
* Check 6 as a proof. I only searched for a negative value.
* The rows of `H`, `R`, `E` lines of the file against Monte Carlo (the weights cancel too strongly). Their identities were
  tested with other functions (`spec`) or by hand ((4.1), Lemma 3.1).
* The Lean statements quoted in 1.3, the credit section, and the history in 11.9 and 12.
* I am not an outside expert; a mistake shared by sessions of one model remains possible.

## Reproduce

In `numerics/`, with `c.txt` the unpacked file (`proof-upper.md` 14):

    (cd rs/proofref && cargo build --release) ; B=rs/proofref/target/release
    $B/spec ; $B/cube ; $B/cond c.txt 5 400 ; python3 proofref_runs/kappa.py c.txt
    $B/eval c.txt - 0 0 ; $B/eval c.txt - 64 400 ; $B/eval c.txt 1.5505 64 50
    $B/mc61 c.txt 12 80000 1.5 1.55 - 1.7
