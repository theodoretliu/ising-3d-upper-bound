# An upper bound for the critical point of the 3D Ising model

Teddy Liu, independent researcher. December 2026.

**Result.** For the nearest-neighbour Ising model on the simple cubic lattice, zero field, each bond counted once, β_c = inf{β > 0 : m⁺(β) > 0}:

    β_c ≤ (1/2) log(626/401) = 0.2226944718... < 0.2226945

This is an upper bound only. There is no new lower bound here.

**Status: certificate-proved.** There is a complete written proof (`proof-upper.md`) that a file of integers which passes a finite list of exact checks implies the bound, and three separately written programs that do these checks accept the file. They use exact arithmetic, apart from one step of the second program that uses binary64 with a proved error bound (see "Arithmetic"). It is **not** checked in Lean. The proof, the certificate, the programs and the referee's report were produced by AI agents (Claude) under the author's direction. **No outside human expert has read them yet.** The referee was also an AI agent, of the same model family. It found no error and one gap in the general Theorem 2, which concerns kinds of files that this certificate does not use. The text has been corrected since; the report is the original one.

## Contents

| path | content |
|---|---|
| `submission/cert8_626_401.txt.xz` | the certificate, 25.7 MB, 100 MB unpacked |
| `submission/SHA256SUMS` | checksums of the packed and the unpacked file |
| `proof-upper.md` | the proof; section 11 specifies the file and the checks |
| `proof-upper-referee.md` | the referee's report |
| `verifiers/gencert` | first verifier; it uses the crates `flagcert`, `longcert`, `diagcert` next to it |
| `verifiers/flagverify2` | second verifier (program `genverify`), written by another agent from the specification, by its report without sight of the first |
| `verifiers/verify3` | third verifier, written later by another agent from `proof-upper.md` only (without its sections 11.8 and 12 to 15), committed before its first run, by its author's report and our private commit history |
| `check_output.txt` | full output of the four runs below |
| `controls/` | logs of earlier runs on damaged copies and on the limits of the constants |
| `log.md` | work log, compiled from the commit history |
| `LICENSE` | MIT, for everything in this repository |

The source files are unchanged copies from the working repository. Test programs that the verifiers do not need were left out. `proof-upper.md` and the referee's report name further reports, logs, test programs and Lean files of that repository, which are not included; the proof does not need them. The commands in section 14 of `proof-upper.md` use the paths of the working repository; here use those below.

## Check it

Needs Rust with cargo, `xz`, internet access once for five public crates (num-bigint, num-integer, num-rational, num-traits, rayon), and memory as in the table.

```
xz -dc submission/cert8_626_401.txt.xz > c.txt
shasum -a 256 c.txt
(cd verifiers/gencert && cargo build --release --locked)
(cd verifiers/flagverify2 && cargo build --release --locked)
verifiers/gencert/target/release/gencert verify c.txt
verifiers/flagverify2/target/release/genverify c.txt 7 dyad=44
verifiers/flagverify2/target/release/genverify c.txt 7
(cd verifiers/verify3 && cargo build --release --locked)
verifiers/verify3/target/release/verify3 --threads 7 c.txt
```

Expected: SHA-256 `3fbcb26ee9aa99ecdcf39b4a42953b588972f4e8e0a90ce2887b49eb7f40e4bf`; the first program ends with `ACCEPTED`, the second and the third with `VERDICT: ACCEPT`. The number 7 is the number of threads. The first program takes the number of threads from the environment variable `RAYON_NUM_THREADS`.

| run | least margin over all 4,194,304 words | time | peak memory |
|---|---|---|---|
| `gencert verify` | 7.512363062e-5 | 77 s | 4.1 GB |
| `genverify`, some coefficients rounded down, possible error charged | 7.512363062e-5 | 250 s | 6.8 GB |
| `genverify`, exact coefficients | 7.513372164e-5 | 263 s | 6.9 GB |
| `verify3`, exact coefficients | 7.513372164e-5 | 115 s | 1.1 GB |

The claim in the file is 7.5e-5. Times: Apple M5 Ultra, 8 threads for the first program and 7 for the others, with other jobs running.

## Arithmetic

One step is not purely exact: in the test P ≥ 0 (check 6) the second program computes the lower bound of a box partly in binary64, with a proved rounding-error bound, and goes to exact arithmetic where that does not decide; the derivation is in `verifiers/flagverify2/ERROR_BOUND.md`. The first program decides this test with integers of arbitrary length. It uses binary64 only to choose which side of a box to halve, which cannot affect correctness, in a guard that stops the program if a sum of 128-bit products could overflow, and for printing; overflow checks are also switched on in both programs. A run of the second program with this step in exact arithmetic throughout gave the same output. The third program decides this test with integers and rational numbers.

## Credit

No priority is claimed for the method or its parts.

- R. Wang, *The Turán density of K₅⁽⁴⁾ is 11/16*, [hexagon:2612.09073v2](https://hexagonmath.org/2612.09073): flag algebras, carried over here to spins as positive semidefinite forms on all functions of a half-window; this started the present line of work. The paper is about a hypergraph Turán problem and says nothing about the Ising model; none of its theorems, data or code is used.
- Public notes by R. Wang on one of our earlier certificates: while checking them, we arrived at the idea of combining far single spins and spin triples in one reflection matrix. The present certificate uses such joint matrices.
- Z. Qiu, *Upper and lower bounds for the critical point of the three-dimensional Ising model*, [arXiv:2611.31872](https://arxiv.org/abs/2611.31872): the refined coefficient of the infrared bound, forcing of the zero mode on a finite window, the representation by shell words, translation rows, spectral rows.
- nikcron, *Two local certificates for the simple cubic Ising model*, [pull request 267373](https://github.com/lefttosolve2/open-math-agents/pull/267373) in `lefttosolve2/open-math-agents`: the transfer-matrix sum rule and its use as a signed test along one axis; the formula for the deficit of the infrared bound along one momentum coordinate; positivity of the transfer matrix at every distance; positive semidefinite blocks for the shell with the core deleted, on the planes x = 0 and x = y. These blocks and the diagonal plane were published there before our work.
- K. Hübner, [pull request 302393](https://github.com/lefttosolve2/open-math-agents/pull/302393) in the same repository: the operator bound that improves the infrared bound, its commutator tables, the treatment of the terms at distance two. The three values φ = 1, 0.9155, 0.7289 of the trial operator in our certificate are the ones published there. The blocks on both planes are also used there and in the preprint *Two finite certificates for the critical coupling of the simple-cubic Ising model*, [hexagon:2612.04854](https://hexagonmath.org/2612.04854v1).
- M. Cho, B. Gabai, Y.-H. Lin, V. A. Rodriguez, J. Sandor, X. Yin, *Bootstrapping the Ising Model on the Lattice*, [arXiv:2206.12538](https://arxiv.org/abs/2206.12538): spin-flip identities combined with reflection positivity, diagonal planes included, in a semidefinite programme for Ising correlations. Our spin-flip lines and reflection squares are of this kind.

None of the persons named has endorsed this work. The proofs are written in our own words and the programs are our own; no code of these sources is included. Of their numbers, the certificate contains the three trial values named above.

Classical results: C. M. Fortuin, P. W. Kasteleyn, J. Ginibre, *Correlation inequalities on some partially ordered sets*, Commun. Math. Phys. 22 (1971) 89–103, [doi:10.1007/BF01651330](https://doi.org/10.1007/BF01651330) (FKG inequality, taken from the literature and not proved again). J. Fröhlich, B. Simon, T. Spencer, *Infrared bounds, phase transitions and continuous symmetry breaking*, Commun. Math. Phys. 50 (1976) 79–95, [doi:10.1007/BF01608557](https://doi.org/10.1007/BF01608557), and J. Fröhlich, R. Israel, E. H. Lieb, B. Simon, *Phase transitions and reflection positivity. I. General theory and long range lattice models*, Commun. Math. Phys. 62 (1978) 1–34, [doi:10.1007/BF01940327](https://doi.org/10.1007/BF01940327) (infrared bound and reflection positivity, both proved again in the text).
