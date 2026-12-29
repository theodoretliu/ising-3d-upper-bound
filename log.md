# Work log: how the bound at 626/401 was found

**Compiled afterwards, on 2026-12-28, from the commit history and the reports of the working repository. It is not a session transcript.** The working repository is not public. All times are commit times (US Pacific, UTC−8): the work behind an entry was done before its time. Where the records show no time or no reason, this log says so or is silent.

**Who did the work.** For the steps listed below, derivations, programs, certificates, referee's reports and reports were produced by AI agents (Claude models in Claude Code) under the direction of Teddy Liu. A coordinating session split the work among agents and reran the final checks. "Referee", "second reader" and "author of the second verifier" below always mean another AI agent. No outside human expert has read the proof.

**Words.** "Certified" means: an exact certificate, accepted by two exact programs (one step of the second uses binary64 with a proved error bound), with a written proof read by a second agent. "Float" means a double-precision result without proof. q is the value that the optimisation maximises; a certificate exists if q > 0. K is the inverse temperature β.

## 1. Before this line of work

The repository already had bounds with window certificates, following Z. Qiu's preprint (arXiv:2611.31872): an infrared bound whose zero mode is forced by local relations for the spins on a small shell. The best upper bound with a Lean proof was 0.22880.

## 2. The starting idea (27 December, afternoon)

- 13:15. Note with hand derivations, not refereed: transfer of the flag-algebra technique of a paper on a hypergraph problem (hexagon:2612.09073) to the Ising window. The two half-windows on either side of a reflection plane play the part of the two independent extensions of a flag. So one may use positive semidefinite forms on **all** functions of a half-window. The paper itself is not about the Ising model.
- 14:35. First exact certificates of this kind, down to 0.22824144. The second verifier was committed at 15:11 and accepts them; two gaps in the write-up of the theorem were closed.
- The same day (times of the single steps not collected here): positivity of the transfer matrix for linear functions of far spins gave a large gain, with exact certificates down to ½ log(11/7) < 0.2259926.
- 16:58. The bound ½ log(11/7) proved in Lean. It is the last one in this log with a Lean proof.
- Tried and closed: a pruned search over the words (15:02; it tests more pairs than the full search); reflected FKG rows (15:09; no gain on top of the full blocks).

## 3. Diagonal planes, and what others had already published (27 December, evening)

- 16:26. Reflections in diagonal planes are not positive on the torus. A hand proof compares the torus with a cube with plus boundary at the same temperature. The referee's report (16:37) found it correct after small repairs.
- **17:23. Certified: 0.22476255** (r = 58/37).
- 17:20. A literature check found that public, unreviewed claims by others were ahead, down to 0.22400813. Pull requests of nikcron (12 December) and K. Hübner (revision of 21 December) in `lefttosolve2/open-math-agents` had the blocks, the diagonal planes and a transfer-matrix sum rule. An earlier statement in the repository that its bounds were the best known was withdrawn. From here on the sum rule (nikcron) and later the operator bound (K. Hübner) were taken over as ideas, with own proofs and programs.
- **18:07. Certified: 0.22427435** (r = 83/53), with the sum rule.
- **18:39. Certified: 0.22399056** (r = 997/637), first certificate on the window with 22 shell sites, with proved enclosures of the lattice Green function.
- **18:55: 0.22395590** (r = 385/246). **19:15: 0.22385** (r = 11111/7101). **19:29: 0.2237147** (r = 219/140). Longer polynomials and longer rows.

## 4. The local term in the infrared bound (27 December, 19:26 to 20:43)

- 19:26. Own complete proof of a lower bound for the difference between infrared bound and structure factor. The operator idea and the trial values φ = 1, 0.9155, 0.7289 that the certificates use are K. Hübner's (pull request 302393). Referee's report 19:55: correct.
- 20:05. **Error found:** a Monte Carlo test program stopped after a number of cluster flips that depended on the state, so its averages were biased. It was corrected and the tests were repeated (20:23); values moved, no conclusion changed. No certificate and no proof uses Monte Carlo numbers.
- **20:43. Certified: 0.2235296** (r = 405/259), 22 shell sites. A third reader, without a part in the earlier work, derived every step of the proof again and found no error (21:18).
- Closed: coefficients of the local term that depend on the step (gain about 10⁻⁵ in K, estimate); linking several temperatures; an energy identity over all K; a sum rule for the diagonal transfer operator.

## 5. Reflection squares of functions that leave the window (27 December, 22:17, to 28 December, 01:00)

- 22:17. Squares of functions with single far spins and spin triples, whose products need not fit into the window. A product class that does not fit is charged with its absolute value. Referee's report 22:37: correct, no gap.
- **22:50: 0.2233734** (r = 136/87). **23:18: 0.2232019** (r = 536/343). **00:00: 0.2230998** (r = 714/457). **01:00: 0.2229976** (r = 214/137). All certified on 18 shell sites; the last three by longer rows along the axis.

## 6. One joint matrix (27 December, 23:05, to 28 December, 05:16)

- 23:05. Report with the remark that long-range diagonal rows and the triples are one kind of row, and that one joint matrix for far single spins and triples contains more than two separate ones.
- **03:05: 0.2229315** (r = 442/283), joint matrix on the diagonal plane. **04:46: 0.2229188** (r = 139/89), more accurate solver. **05:16: 0.2228966** (r = 253/162), joint matrix on the site plane as well. All certified.

## 7. Triples outside the window, spin-flip identity, exponent −1 (28 December, 05:16 to 17:30)

- **07:38: 0.2228280** (r = 495/317), certified, with diagonal triples one step outside the window.
- 06:18. Proof and format for lines from an exact spin-flip identity. Referee's report 06:24: correct, five clarifications.
- **Rejected:** direct rounding of the solver's result at 420/269 failed the exact check (margin −1.48·10⁻⁴). A "polish" kept the reflection and spin-flip lines, up to one common factor, and solved all other rows again.
- **11:16: 0.2227717** (r = 420/269), certified. Two control copies that should have been rejected were accepted. The expectation was wrong, not the programs: the constants in these copies were still inside the allowed range. The limits were then computed exactly and tested just above and just below.
- 12:07. Referee's report on rows with a negative power of the transfer matrix ("exponent −1"): correct.
- 12:59. **Error found in the second verifier while testing it:** pairs of sets from different lines were formed with weight 0; the program stopped with a failed assertion. Corrected; no wrong result had come out. This is the version used for the final certificate.
- **Rejected:** two trial files at 587/376, one made with an outdated list of momenta, one with a wrong rank caused by a fault of the LAPACK routine dgesdd (the exact rank is 91). The first verifier refused both.
- **17:30: 0.2227179** (r = 587/376), certified, first certificate with exponent −1 rows.

## 8. The certificate at 626/401 (28 December, to 20:23)

- Trial at 587/376: the family of functions was kept fixed and the other multipliers were solved again on the window with 22 shell sites. The value rose by about 2.8·10⁻⁴ (float). The change of the class averages between the two windows is a sum of ordinary translation lines, so no new proof was needed.
- The committed first verifier could not hold the common denominator of such files and refused them. It was extended, with a proved bound for the size of the integers (18:32), **before** the file at 626/401 existed.
- At 626/401 the joint solve on 18 shell sites had a **negative** value (−2.4·10⁻⁴, float). After the polish and the step to 22 shell sites the value was positive, and the rounded file passed.
- **20:23. Certified: β_c ≤ ½ log(626/401) < 0.2226945**, least margin 7.512363·10⁻⁵ over all 4,194,304 words. Both programs accept; the second one also with exact coefficients. Eleven damaged copies were rejected by both, and the three constants with a sharp limit were tested on both sides of it (`controls/`).

## 9. Proof and referee's report (28 December, 20:45 and 21:04)

- 20:45. One self-contained proof for this certificate, `proof-upper.md`; every step was derived again while writing.
- 21:04. Referee's report, `proof-upper-referee.md`: no error; one gap in the general Theorem 2, which concerns kinds of files that this certificate does not use; four unclear places and some letters used twice. The gap and the main unclear places have been corrected in the text since.
- 21:08 to 21:57 (28 December): a third verifier, written from `proof-upper.md` only and committed before its first run, accepts the certificate with exact coefficients, least margin 7.513372…·10⁻⁵ at the same word. Before that it had wrongly rejected an earlier certificate, because a limit on the depth of its search was too low; the limit was raised.
- Afterwards this package was assembled, and all commands of the README were run in a copy outside the working repository (`check_output.txt`).

## 10. Separate work, not part of the claim

A statistical (Monte Carlo) result on the same critical point was obtained on 28 December. It is separate, not a proof, and nothing here uses it.

## 11. Gaps in this log

The solver runs, their settings and most failed runs are recorded in the working repository in less detail than the certified steps, and only a selection is given here. The programs that searched for the certificate are not in this package: the certificate can be checked with it, but the search cannot be repeated from it.
