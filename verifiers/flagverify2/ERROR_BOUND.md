# Error bound of the box checks (`src/posit.rs`, `Fx`)

Excerpt from section 9 of the report `genverify2.md` of the working repository, which the comments of `posit.rs` name. It was written by the author of this program (an AI agent) and read a second time by another agent.

`nonneg_sym` in `posit.rs` now walks the same tree of boxes with 128-bit numbers. Nothing in what is proved changes: a box is accepted only if the exact lower bound of the old routine is certainly ≥ 0, and a decision that the error bound leaves open is made by the old exact code. The old routine is kept as `nonneg_sym_exact`.

**Error bound.** Let t_e be the true coefficients of the polynomial in the local variables of a box, d the degree bound, n the number of coefficients.

* *Form.* The program holds integers g_e, an integer err and an exponent k with |g_e − 2^k t_e| ≤ err, and |g_e| ≤ 2^(125−d).
* *Halving.* The new coefficients are Σ_j C(j,i) s^(j−i) 2^(−j) g_j. They are summed exactly with the factor 2^d and rounded once. Every intermediate number is at most 2^(d+1)·2^(125−d) = 2^126. Since Σ_j C(j,i) 2^(−j) < 2, the new error is at most 2 err + 1.
* *Scaling.* A factor 2^z multiplies g and err exactly; a shift to the right adds at most 2 to err.
* *Lower bound of a box.* It is a sum of terms |g_e|, min(g_e, 0) and min over |u| ≤ 1 of (δu² − |l||u|). Each coefficient enters with total Lipschitz constant 2 (in the units of the program, where everything is doubled), so the bound is known up to 2n·err. Three more errors are added: 24576 n for shifts by 12 bits in the sum, three units of the exact form for its divisions, and 2^(−48) relative for the floating-point operations on the few remaining terms.
* *Centre of a box.* A negative value stops the search only if g_0 < −err; for −err ≤ g_0 < err the exact code decides.
* The choice of the variable to halve is made in floating point, as before. It is no part of the proof.

