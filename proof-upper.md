# β_c(ℤ³) ≤ ½ log(626/401) < 0.2226945: complete proof

2026-12-28, direction U-PROOF. This document can be checked without reading another report of the repository. It has two parts: a proof by hand (sections 1 to 10) that a file of integers which passes a finite list of exact checks implies the bound, and the exact statement of these checks (section 11).
The checks were done by two independent programs on the file `hcert_runs/cert8_626_401`.

**Status: certificate-proved, not Lean-proved.** Not checked by an outside expert. Section 12 says who checked what; every reader so far was an AI agent.

**Labels.** [exact] rational arithmetic; [kernel] checked by the Lean kernel; [float] double precision, no proof; [proved] proved by hand in this text; [known: …] taken from the literature.

| section | content |
|---|---|
| 1 | model, theorem, outside inputs, plan |
| 2 | torus state: symmetry, Gibbs law of a window, zero mode |
| 3 | reflection: site planes, diagonal planes, blocks |
| 4 | spin-flip identity |
| 5 | transfer matrix: sum rule, axis rows, rows with exponent −1 |
| 6 | deficit row: a lower bound for (infrared bound − structure factor) |
| 7 | L → ∞, reduction to values of the lattice Green function |
| 8, 9, 10 | classes and charges; the sum; conclusion |
| 11 | the finite computation, for the author of a third verifier |
| 12, 13, 14, 15 | who checked what and limits; credit; commands; corrections to earlier texts |

## 1. Theorem, inputs, plan

### 1.1 The model
Spins σ_x = ±1 on ℤ³, energy −Σσ_xσ_y over nearest-neighbour pairs, each pair once, inverse temperature K. No field. m_n(K) = ⟨σ₀⟩⁺ is the mean of the spin at the origin in the cube Λ_n = [−n, n]³ when all spins outside are +1. This is `Ising.magnetization3 n K` of `Ising/Defs3.lean`. It is ≥ 0 and does not increase with n (1.3). Put

    β_c = inf { K ≥ 0 : inf_n m_n(K) > 0 }.

Since m_n(K) does not decrease with K (Griffiths inequality), there is long-range order at every K above β_c, so this is the usual critical point. The bound for the infimum in Theorem 1 does not need this.

### 1.2 Theorem

**Theorem 1.** Let K = ½ log(626/401) = 0.22269447…. There is a constant c > 0 with m_n(K) ≥ c for all n ≥ 0. Hence β_c ≤ K.

**Theorem 2.** Let r = p/q > 1 be rational, K = ½ log r, and let a file of the form of section 11 pass checks 1 to 17 with claim m > 0. Then there is a finite C ≥ 0 with m_n(K) ≥ m/(P(0) + C) for all n ≥ 0, where P(0) > 0 is the number of check 2. (If weights are rounded as in section 8, one and the same choice, rounded or exact, is used in all of sections 8 to 10, also for P(0).)

Theorem 1 is Theorem 2 together with the computation [exact] that `cert8_626_401` passes at r = 626/401 with m = 3/40000. C is not computed.
The proof is direct. It does not assume K < β_c or β_c > K, it uses no infinite-volume state, no uniqueness theorem and no second value of K.

### 1.3 Outside inputs

| input | form used | where | source |
|---|---|---|---|
| FKG inequality | On a finite set with ferromagnetic pair couplings and arbitrary fields, ⟨fg⟩ ≥ ⟨f⟩⟨g⟩ for f, g increasing in every spin | (M) below | [known: Fortuin, Kasteleyn, Ginibre, Commun. Math. Phys. 22 (1971) 89] |
| linear algebra and calculus | spectral theorem for real symmetric matrices; convergence of Riemann sums of a continuous function; integration by parts | 5 to 7 | textbook |
| the computation | checks 1 to 17 of section 11 | 9, 10 | [exact] three programs, section 12 |

**(M)** *Consequence of FKG.* Let Λ be finite, τ a boundary condition, ⟨·⟩^τ the Gibbs law in Λ, ⟨·⟩⁺ the one with τ = + everywhere. If f is increasing, ⟨f⟩^τ ≤ ⟨f⟩⁺. *Proof.* ⟨·⟩⁺ has the density const·exp(KΣσ_x(1 − τ_y)) with respect to ⟨·⟩^τ (sum over bonds from x ∈ Λ to y ∉ Λ). This density is increasing; use FKG. ∎
Therefore ⟨σ_x⟩⁺ in a cube is at most ⟨σ_x⟩⁺ in a smaller cube that contains x (condition on the spins outside the smaller one). In particular m_n does not increase with n. By the flip, |⟨σ_x⟩^τ| ≤ ⟨σ_x⟩⁺, and ⟨σ_x⟩⁺ ≥ 0.

**Proved in Lean in this repository and used here only as confirmation.** The text proves each of them again, so nothing rests on them.

| Lean statement [kernel] | file | our place |
|---|---|---|
| `Ising.torusQ_le_magnetization3`: for 2n + 3 ≤ L, β ≥ 0: torusQ L β ≤ (2n+1)³/L³ + magnetization3 n β | `Ising/TorusTransfer.lean` | (2.4) |
| `Ising.Shell.RS.torus_site_rp`: Σ_σ wt·F(σ)F(σ∘θ) ≥ 0 on the even torus, F a function of the closed half | `Ising/Shell/Reflection/Torus.lean` | Lemma 3.1 |
| `Ising.torus_infrared_refined`: L even ≥ 4, β > 0, ⟨(Δh·σ)²⟩ ≤ (tanh β + 1/tanh β − 2g)·⟨h, −Δh⟩ | `Ising/InfraredRefined.lean` | α = 0 in (6.32) |
| `Ising.Shell.wcorr_translate`, `wcorr_gimg`, `wcorr_odd`: symmetry of torus moments, 25-site window | `Ising/Shell/Symmetry.lean` | 2.1 |
| `Ising.Odds.MO.markov_w`: Gibbs law of the inner spins, 25-site window | `Ising/Odds/Markov/Repr.lean` | (2.2) |
| `magnetization3_mono`: monotone in β | `Ising/Shell.lean` | not needed: it only adds that the bound of Theorem 1 holds for every K′ ≥ K |

(tanh K + 1/tanh K = 2coth 2K.) There is no Lean proof of the 22-site window, the blocks, the long-range rows, the rows of sections 4, 5.4, 6, or of the certificate.

### 1.4 Plan
Let ⟨·⟩_L be the state on the torus (ℤ/L)³, L even, and q_L = L⁻³Σ_y⟨σ₀σ_y⟩_L. If q_L stays away from 0, then so does m_n (2.4). We need a lower bound for q_L.
The structure factor at momentum k ≠ 0 is at most C_L/ε(k) (infrared bound). Multiplied by a trigonometric polynomial P ≥ 0 and summed over k, this bounds P(0)q_L from below by short-range correlations. The infrared bound is improved by a local term (section 6).
Then we add identities and inequalities for local correlations, each proved for the same torus state: squares f·θf (reflection), a spectral square along an axis, an exact spin-flip identity. All this is averaged over the spins on the 22 sites around a small set I. The certificate gives the multipliers such that the sum is at least m > 0 **for every one of the 2²² values of these spins**.
Diagonal reflections are not positive on the torus. They are compared with the plus cube, at the cost C·m_n, which stands on the good side.

## 2. The torus state

### 2.1 Notation, symmetry
K > 0, r = e^{2K} > 1, a = coth 2K = (r²+1)/(r²−1), a′ = 1/sinh 2K = 2r/(r²−1). L is even. ⟨·⟩_L is the Gibbs state on (ℤ/L)³. G_L(y) = ⟨σ₀σ_y⟩_L, g_L = G_L(e₁), **C_L = a − g_L**, which is > 0 since a > 1 ≥ g_L.
"File" is a fixed file as in section 11. R₀ is a number such that the window, all sites in all lines, their images under the reflections used, their neighbours and their images under x₁ → 1 − x₁ lie in [−R₀, R₀]³. **We always take L > 4R₀ + 4, L ≥ 10, and L larger than twice the range of P̂ (section 8).** o(1) means a quantity that tends to 0 as L → ∞ with the file fixed. [proved] applies to every statement of sections 2 to 10 with a proof; numbers carry their own label.
An *isometry* is a signed coordinate permutation followed by a translation of ℤ³. σ_A = Π_{x∈A}σ_x for a finite set A. AΔB is the symmetric difference; σ_Aσ_B = σ_{AΔB}.

Every isometry acts on the torus and preserves ⟨·⟩_L; so does the global flip. Hence for finite A ⊂ [−R₀, R₀]³ the number ⟨σ_A⟩_L depends only on the class c of A under isometries:

    ⟨σ_A⟩_L = s_L(c),   |s_L(c)| ≤ 1,   s_L(∅) = 1,   s_L(c) = 0 if |A| is odd.                               (2.1)

### 2.2 Gibbs law of a window
For a finite set I let S(I) be the sites outside I with a neighbour in I, 𝔅(I) the bonds with **at least one end in I**, W = I ∪ S(I). A *word* b assigns ±1 to each site of S = S(I). For s ∈ {±1}^I let e(s, b) be the number of bonds in 𝔅(I) with equal end spins, V(b) = Σ_s r^{e(s,b)}, and for a function f of the spins in W

    E_b[f] = V(b)⁻¹ Σ_s r^{e(s,b)} f(s, b).

A bond has weight e^{Kσσ′} = e^{−K}r^{[σ=σ′]}. Given all spins outside I the inner spins have the law with weights r^{e(s,b)}; bonds between two sites of S are constant. So, with Prob_L(b) the law of the word and w(b) = Prob_L(b)/V(b),

    Prob_L(s, b) = w(b) r^{e(s,b)},     Σ_b Prob_L(b) E_b[f] = ⟨f⟩_L.                                         (2.2)

Let Γ(I) be the isometries that map I onto itself, each with and without the flip. They act on words, and Prob_L, V, w are invariant. So for any function N of words

    Σ_b Prob_L(b) N(b) = Σ_b Prob_L(b) |Γ(I)|⁻¹Σ_{γ∈Γ(I)} N(γb).                                             (2.3)

### 2.3 The zero mode
Let q_L = L⁻³Σ_yG_L(y). For k ≥ 0 and L ≥ 2k + 3

    q_L ≤ (2k+1)³/L³ + m_k(K).                                                                               (2.4)

*Proof.* For the (2k+1)³ sites y in Λ_k use G_L ≤ 1. For y outside Λ_k condition on all spins outside Λ_k: G_L(y) = ⟨σ_y E[σ₀ | outside]⟩_L ≤ m_k(K) by (M). ∎

## 3. Reflections

The planes are N = x, y, z with θ: y_a → −y_a and side function s = y_a, and N = xy, yz, xz with θ: exchange of two coordinates and s = their difference. **A nearest-neighbour bond changes s by 0 or ±1.** So no bond joins s > 0 to s < 0.

### 3.1 Site planes
**Lemma 3.1.** Let N ∈ {x, y, z} and f a function of the spins in {0 ≤ s ≤ L/2}. Then ⟨f·θf⟩_L ≥ 0. ((θf)(σ) = f(σ∘θ).)
*Proof.* On the torus θ fixes the two planes s = 0 and s = L/2. No bond joins the two open halves. Given the spins on both planes the open halves are independent, and θ exchanges their laws and fixes the planes pointwise. So ⟨f·θf⟩_L = ⟨E[f | planes]²⟩_L ≥ 0. ∎

### 3.2 Diagonal planes
For N ∈ {xy, yz, xz} removing s = 0 does not separate the torus, and Lemma 3.1 is false there. In Λ_n with + boundary it is true:

**Lemma 3.2.** Let f be a function of the spins in Λ_n ∩ {s ≥ 0}. Then ⟨f·θf⟩⁺_{Λ_n} ≥ 0.
*Proof.* θΛ_n = Λ_n. The boundary field at x is K times the number of neighbours outside Λ_n, equal at x and θx. No bond joins the open sides. As before the mean is ⟨E[f | s = 0]²⟩⁺. ∎

**Lemma 3.3 (torus against plus cube).** Let E ⊂ Λ_n be finite, nonempty, and L ≥ 2n + 2. Then |⟨σ_E⟩_L − ⟨σ_E⟩⁺_{Λ_n}| ≤ Σ_{x∈E}⟨σ_x⟩⁺_{Λ_n}.
*Proof.* f_± = Σ_{x∈E}σ_x ± σ_E is increasing: raising one spin of E adds 2 to the sum and changes σ_E by at most 2. Condition the torus state on the spins outside Λ_n; no bond of the torus joins two sites of Λ_n that are not neighbours in ℤ³. By (M) ⟨f_±⟩_L ≤ ⟨f_±⟩⁺. By the flip ⟨σ_x⟩_L = 0. So ±⟨σ_E⟩_L ≤ Σ⟨σ_x⟩⁺ ± ⟨σ_E⟩⁺. ∎

**Corollary 3.4.** Let 𝓗 be a finite sum of products f·θ_Nf, each with its own N ∈ {xy, yz, xz} and f a function of the spins in [−R₀, R₀]³ ∩ {s_N ≥ 0}. Expand 𝓗 = Σ_Eh_Eσ_E over **single sets** and put C = Σ_E|h_E||E| < ∞. Then for n ≥ R₀ and L ≥ 2n + 2

    ⟨𝓗⟩_L ≥ −C m_{n−R₀}(K).                                                                                 (3.1)

*Proof.* ⟨𝓗⟩⁺ ≥ 0 by Lemma 3.2. For x ∈ [−R₀, R₀]³ the cube x + Λ_{n−R₀} lies in Λ_n, so ⟨σ_x⟩⁺_{Λ_n} ≤ m_{n−R₀} by (M). ∎ (C must not be formed from class sums: isometric sets have different means in the cube.)

### 3.3 Lines `H` and `F diag`
A line `H N` is a function f = Σ_Ac_Aσ_A, A finite sets in {s_N ≥ 0}, all |A| of the same parity. Then f·θ_Nf = Σ_{A,B}c_Ac_Bσ_{AΔθ_NB}, and every set AΔθ_NB is even.
A line `F diag` is a linear function f = Σφ(y)σ_y on y₁ ≥ y₂. With θ the exchange of y₁, y₂ and translation invariance

    ⟨f·θf⟩_L = Σ_{y,y′}φ(y)φ(y′)G_L(y₁ − y′₂, y₂ − y′₁, y₃ − y′₃) = Σ_y w_D(y)G_L(y),                         (3.2)

which defines w_D (sum over the lines).

### 3.4 Blocks
A block family belongs to a plane N and an inner set I′ ⊆ I with S′ = S(I′) ⊂ W. Write e′, V′, w′, 𝔅′ for the quantities of 2.2 with I′. Conditions (check 5): θI′ = I′; no bond of 𝔅′ has its ends strictly on opposite sides; 𝓢 is the ordered list of the sites of S′ on one open side, say s > 0 (otherwise exchange the roles of f and θf below; the product f·θf is the same).
A word b′ on S′ is given by C = the set of − spins in S′ ∩ {s = 0}, u = its restriction to 𝓢, u′ = the word (b′(θh))_{h∈𝓢}. For each C there is a real matrix B_C with rows u, and

    Y(b′) = Σ_j B_C[u][j] B_C[u′][j].

**Lemma 3.5.** Let 𝓗_N = 1[σ = + on I′]·r^{−e′(+,b′)}·Y(b′). Then 𝓗_N is a finite sum of products f·θf with f a function of the spins of I′ ∪ S′ in {s ≥ 0}, and

    ⟨𝓗_N⟩_L = Σ_{b′}w′(b′)Y(b′) = Σ_b Prob_L(b) U_N(b),   U_N(b) = E_b[Ȳ(b′)/V′(b′)],   Ȳ(b′) = |Γ(I′)|⁻¹Σ_{γ∈Γ(I′)}Y(γb′).      (3.3)

*Proof.* Split 𝔅′ = 𝔅₀ ∪ 𝔅₊ ∪ 𝔅₋: both ends on the plane; otherwise by side. θ𝔅₊ = 𝔅₋. If the inner spins are +, the satisfied bonds in 𝔅₀ depend on C only: n₀(C); those in 𝔅₊ on C and u: n₊(C, u); those in 𝔅₋ are n₊(C, u′). So 𝓗_N = Σ_CΣ_jf_{C,j}·θf_{C,j} with

    f_{C,j} = r^{−n₀(C)/2} r^{−n₊(C,u)} B_C[u][j] · 1[the shell spins on the plane are C] · 1[σ = + on I′ ∩ {s ≥ 0}].

First equation of (3.3): by (2.2) for I′, Prob_L(σ_{I′} = +, b′) = w′(b′)r^{e′(+,b′)}. Second: w′ is invariant under Γ(I′), so Σw′Y = Σw′Ȳ = Σ_{b′}Prob_L(b′)Ȳ(b′)/V′(b′) = ⟨Ȳ/V′⟩_L. Ȳ/V′ is a function of the spins in W; apply (2.2) for I. ∎

If I′ ≠ I, some sites of S′ belong to I, so b′ depends on the inner spins, and **the divisor is V′(b′), not V(b)**. If I′ = I, U_N = Ȳ/V. In the present file N = y (I′ = I), yz (I′ = I), and xy with I′ = {0, ±e₁, ±e₂, ±e₃}; there the site 2e₁ ∈ I belongs to S′.
For N = y Lemma 3.1 gives ⟨𝓗_y⟩_L ≥ 0. 𝓗_yz and 𝓗_xy go into Corollary 3.4.

## 4. The spin-flip identity (lines `R`)

Let x be a site, N(x) its six neighbours, B a finite set, x ∉ B, L ≥ 4. Then

    ⟨σ_xσ_B⟩_L = Σ_{T⊆N(x), |T|∈{1,3,5}} c_{|T|}⟨σ_{BΔT}⟩_L,                                                 (4.1)
    c₁ = (t₆ + 4t₄ + 5t₂)/32,   c₃ = (t₆ − 3t₂)/32,   c₅ = (t₆ − 4t₄ + 5t₂)/32,   t_j = (r^j − 1)/(r^j + 1) = tanh jK.

*Proof.* Given the other spins σ_x has mean tanh(KS), S = Σ_{y∈N(x)}σ_y, and σ_B does not contain σ_x. As a function of six signs tanh(KS) is symmetric and odd, so it is c₁e₁ + c₃e₃ + c₅e₅ with elementary symmetric functions. (e₁, e₃, e₅) = (6, 20, 6), (4, 0, −4), (2, −4, 2) for S = 6, 4, 2. Hence t₆ = 6c₁ + 20c₃ + 6c₅, t₄ = 4c₁ − 4c₅, t₂ = 2c₁ − 4c₃ + 2c₅, with the stated solution. S = 0 is trivial, S < 0 by oddness. ∎

A line `R x B λ` adds λ(σ_xσ_B − Σ_Tc_{|T|}σ_{BΔT}), whose mean is 0. λ has any sign. |B| is odd, so all 33 sets are even.

## 5. Transfer matrix

### 5.1 Definition
Direction 1 is "vertical", Λ = (ℤ/L)² is a layer, σ ∈ {±1}^Λ. For j ∈ Λ let S_j(σ) be the sum of the four neighbours of j in the layer, σ^j the configuration with spin j flipped. Put T = DVD,

    D diagonal, D_σ = exp((K/2)Σ_{bonds in the layer}σσ′),   V_{στ} = Π_{j∈Λ}v(σ_j, τ_j),   v(c, d) = r^{[c=d]}.      (5.1)

Constant factors per bond cancel in all means. As a 2×2 matrix v = r + X, X the flip, with eigenvalues r ± 1 > 0. So T is real, symmetric and positive definite, and T⁻¹ exists. J = diag(1, −1). Z_j is multiplication by σ_j. v⁻¹ = (r − X)/(r² − 1), that is v⁻¹(c, d) = cd·v(c, d)/(r² − 1).
Prob_L(two successive layers = σ, τ) = (T^{L−1})_{τσ}T_{στ}/tr T^L. Hence for every matrix M

    tr(T^{L−1}M)/tr T^L = ⟨M_{στ}/T_{στ}⟩_L,    σ the spins of layer x₁ = 0, τ those of layer x₁ = 1.         (5.2)

For p ∈ ((2π/L)ℤ)² let Z(p) = L⁻¹Σ_je^{ip·j}Z_j. Let ψ_ν be a **real** orthonormal eigenbasis of T, λ_ν > 0, and Z_{νν′} the entries of Z(p); since the Z_j are real symmetric, Z_{νν′} = Z_{ν′ν} (complex). Σ₊ is the sum over ordered pairs with λ_ν > λ_{ν′}; for these

    ω = log(λ_ν/λ_{ν′}) > 0,   ξ = cosh ω − 1 > 0,   Δ = (λ_ν^L − λ_{ν′}^L)/tr T^L > 0,   w_{νν′} = Δ sinh ω |Z_{νν′}|² ≥ 0.        (5.3)

### 5.2 Spectral form and sum rule
Let 𝓗_n(p) = tr(T^{L−n}Z(p)TⁿZ(p)*)/tr T^L = Σ_{ν,ν′}λ_ν^{L−n}λ_{ν′}^n|Z_{νν′}|²/tr T^L, n an integer. For 0 ≤ n < L it is Σ_{z∈Λ}e^{ip·z}G_L(n, z). For k = (k₁, p) ∈ ((2π/L)ℤ)³ let f_L(k) = Σ_yG_L(y)e^{ik·y} ≥ 0 and u = 1 − cos k₁. Then

    f_L(k) = Σ₊ w/(u + ξ) + d(p)·[u = 0],    d(p) = LΣ_{λ_ν=λ_{ν′}}λ_ν^L|Z_{νν′}|²/tr T^L ≥ 0.                (5.4)

*Proof.* f_L = Σ_{n=0}^{L−1}e^{ik₁n}𝓗_n. As e^{ik₁L} = 1, a pair with λ_ν ≠ λ_{ν′} gives (λ_ν^L − λ_{ν′}^L)/(1 − e^{ik₁}λ_{ν′}/λ_ν); a pair with equal eigenvalues gives Lλ_ν^L[k₁ = 0]. Add (ν, ν′) and (ν′, ν) and use, for z = e^{ik₁}, 1/(1 − e^{−ω}z) − 1/(1 − e^{ω}z) = 2sinh ω/(2cosh ω − z − z⁻¹) = sinh ω/(ξ + u). ∎

**Sum rule.** For every p, p = 0 included,

    Σ₊ w = C_L = a − g_L.                                                                                    (5.5)

*Proof.* By the double sum, (𝓗₋₁ − 𝓗₁)/2 = Σ_{ν,ν′}λ_ν^L sinh(log λ_ν/λ_{ν′})|Z_{νν′}|²/tr T^L = Σ₊w. By cyclicity 𝓗₋₁ = tr(T^{L−1}·TZT⁻¹Z*T)/tr T^L; by transposition 𝓗₁ = tr(T^{L−1}ZTZ*)/tr T^L = tr(T^{L−1}Z*TZ)/tr T^L. D commutes with all Z_j, so

    TZT⁻¹Z*T − Z*TZ = L⁻²Σ_{j,j′}e^{ip·(j−j′)} D(VZ_jV⁻¹Z_{j′}V − Z_{j′}VZ_j)D.

V is a tensor product. For j ≠ j′ both terms have the factor vJ at j, Jv at j′ and v elsewhere: they cancel. For j = j′ the factor at j is vJv⁻¹Jv − JvJ. Since JXJ = −X, Jv⁻¹J = v/(r² − 1) and JvJ = r − X, so it is v³/(r² − 1) − (r − X) with v³ = r³ + 3r + (3r² + 1)X. Diagonal entries 4r/(r² − 1), off-diagonal 4r²/(r² − 1), that is

    (vJv⁻¹Jv − JvJ)(c, d) = 2v(c, d)(a − cd).                                                                (5.6)

By (5.2) and the L² terms j = j′, 𝓗₋₁ − 𝓗₁ = L⁻²Σ_j⟨2(a − σ_jτ_j)⟩_L = 2(a − g_L). ∎

### 5.3 Axis rows (lines `F e`, `F d`)
Lines `F e`, `F d` are lists φ(y) of numbers on sites with y₁ ≥ 0. For all ordered pairs (y, y′) of one line, y = y′ included, put z = (y₂ − y′₂, y₃ − y′₃) and collect

* `F e`: with n = y₁ + y′₁ − 1, φ(y)φ(y′) at w_A(n, z) if n ≥ 0; if n = −1, at w_A(1, z) **and** at χ(z);
* `F d`: with n = y₁ + y′₁, +φ(y)φ(y′) at w_A(n, z) and −φ(y)φ(y′) at w_A(n + 1, z).

χ₀ = χ(0). Then

    Σ_yw_A(y)G_L(y) + 2C_Lχ₀ ≥ −o(1).                                                                        (5.9)

*Proof.* Let 𝒲(t) = 𝒲(t, p) = Σ_{n,z}w_A(n, z)tⁿe^{ip·z}, χ(p) = Σ_zχ(z)e^{ip·z}, d the largest n that occurs. With v_y = t^{y₁}e^{ip·(y₂,y₃)}

    A(t) := t𝒲(t) + (1 − t²)χ(p) = Σ_{lines e}|Σ_yφ(y)v_y|² + t(1 − t)Σ_{lines d}|Σ_yφ(y)v_y|² ≥ 0,   0 ≤ t ≤ 1.      (5.7)

Indeed a pair of a line `e` with n ≥ 0 gives t·tⁿ = t^{y₁+y′₁}, one with n = −1 gives t·t + (1 − t²) = 1 = t^{y₁+y′₁}; a pair of a line `d` gives t(tⁿ − t^{n+1}). 𝒲 and χ are real, as (y, y′) and (y′, y) give z and −z.
For one unordered pair with λ_ν ≥ λ_{ν′} put t = λ_{ν′}/λ_ν ∈ (0, 1], μ = λ_ν^L|Z_{νν′}|²/tr T^L, and half of this if ν = ν′. Then 𝓗_n(p) = Σμ(tⁿ + t^{L−n}), 0 ≤ n < L, and the sum rule is 2C_L = Σμ(1 − t^L)(1 − t²)/t, because w = μ(1 − t^L)(1 − t²)/(2t) for λ_ν > λ_{ν′} and pairs with t = 1 contribute 0. So, exactly,

    Σ_{n,z}w_A(n, z)e^{ip·z}·𝓗_n(p) + 2C_Lχ(p) = Σμ[A(t)/t + t^{L+1}A(1/t)],                                  (5.8)

where A(1/t) is the formal expression: t^{L+1}A(1/t) = t^L𝒲(1/t) − χt^{L−1}(1 − t²), and χ(1 − t²)/t − χt^{L−1}(1 − t²) = χ(1 − t²)(1 − t^L)/t.
The first term is ≥ 0 by (5.7). In the second write t^L𝒲(1/t) = t^{L−d}Q(t), Q(t) = Σw_A(n, z)e^{ip·z}t^{d−n}. Q(1) = 𝒲(1) = A(1) ≥ 0 and |Q′| ≤ dM on [0, 1], M = Σ|w_A|. So t^{L−d}Q(t) ≥ −dM t^{L−d}(1 − t) ≥ −dM/(L − d + 1). Also t^{L−1}(1 − t²) ≤ 2/L. And Σμ ≤ 𝓗₀(p).
Average (5.8) over the L² values of p. L⁻²Σ_p e^{ip·z}𝓗_n(p) with the sign convention of 𝓗_n gives G_L(n, z) (G_L is even in z), the mean of χ(p) is χ₀, the mean of 𝓗₀(p) is G_L(0) = 1. The right side is ≥ −dM/(L − d + 1) − 2Σ|χ(z)|/L. ∎

### 5.4 Rows with exponent −1 (lines `E`)
A line `E` is a function f = Σ_Ac_Aσ_A, A finite nonempty sets in x₁ ≥ 0, all |A| of the same parity. θx = (−x₁, x₂, x₃), ϑx = (1 − x₁, x₂, x₃). For two sets A, B let S_{AB} = {x ∈ A ∩ B : x₁ = 0} and

    M₀(A, B) = ⟨σ_{AΔθB}⟩_L,     M₋₁(A, B) = Σ_{U⊆S_{AB}}(2a)^{|U|}(−1)^{|S_{AB}|−|U|}⟨σ_{AΔϑBΔUΔϑU}⟩_L.       (5.10)

**Lemma 5.1.** With w the largest x₁ in the line, Σ_{A,B}c_Ac_B[M₋₁(A, B) − M₀(A, B)] ≥ −(Σ_A|c_A|)²/(L − 2w + 1).
*Proof.* Let A_j be the sites of A in layer j, Z_A = Π_{x∈A}Z_x, C_A = Z_{A_w}TZ_{A_{w−1}}T⋯TZ_{A_0}, which contains w factors T.
(i) M₀(A, B) = tr(T^{L−2w}C_AC_Bᵀ)/tr T^L: A_j sits in layer j, B_j in layer −j, and Z_{A_0}Z_{B_0} are in one layer.
(ii) M₋₁(A, B) = tr(T^{L+1−2w}C_AT⁻¹C_Bᵀ)/tr T^L. The factor T⁻¹ stands in T Z_{A_0}T⁻¹Z_{B_0}T = D·VZ_{A_0}V⁻¹Z_{B_0}V·D (for w = 0 the outer factors T come from T^{L+1} by cyclicity). At a site in neither set, in A₀ only, in B₀ only, in both, the tensor factor is v, vJ, Jv, vJv⁻¹Jv. The last one is, by (5.6) and (JvJ)(c, d) = cd·v(c, d), equal to v(c, d)(2a − cd).
So the trace is an ordinary mean over the ring of L layers with one of the two adjacent layers at x₁ = 1 and the other at x₁ = 0, with A_j at x₁ = j and B_j at x₁ = 1 − j, where for each site i ∈ S_{AB} the product σ_{(0,i)}σ_{(1,i)} is replaced by 2a − σ_{(0,i)}σ_{(1,i)}. Expanding gives (5.10); U are the sites where 2a is taken.
(iii) Let 𝒞 = Σc_AC_A, 𝒞_{νν′} its entries in the eigenbasis, k = L − 2w. Then

    Σc_Ac_B[M₋₁ − M₀] = Σ_{ν,ν′}λ_ν^kλ_{ν′}^{−1}(λ_ν − λ_{ν′})𝒞_{νν′}²/tr T^L.

Only x = λ_ν/λ_{ν′} < 1 gives negative terms, −λ_{ν′}^k x^k(1 − x)𝒞², and x^k(1 − x) ≤ 1/(k + 1). Finally Σ_{ν,ν′}λ_{ν′}^k𝒞_{νν′}²/tr T^L = tr(𝒞T^k𝒞ᵀ)/tr T^L is the mean of f times its mirror image in the layer x₁ = w, at most (Σ|c_A|)². ∎

The error term cannot be omitted on a finite torus. It is −o(1) for a fixed file. All sets in (5.10) are even.

## 6. The deficit row

This section bounds C_L/ε − f_L from below by local expectations. With α = 0 it is a proof of the infrared bound f_L ≤ C_L/ε itself.

### 6.1 Statement
For k ∈ ((2π/L)ℤ)³ let x_i = 1 − cos k_i ∈ [0, 2], ε = x₁ + x₂ + x₃, f_L as in 5.2, and

    F_L(k) = C_Lε − ε²f_L(k).                                                                                (6.1)

*Free data:* numbers φ(0), φ(±2), φ(±4), φ even, and two polynomials α(η), γ(η). No condition is imposed on them.
*Tables:* eight local functions n₀, n₁, e, v₀, v₁, 𝐝, b₀, b₁ of at most ten spins, defined in 6.5 to 6.9. They depend on φ, and 𝐝 also on three tables c^{(n,β)}. m_{i,L} is the mean of table i in ⟨·⟩_L; **m**_L is the list of the eight means.
*Step function:* with ph(η) = 4 − 2η, α = α(η), γ = γ(η),

    st(t, η; m) = 2α(N − ηm_e) − α²V̂ + (2 − t)α²(2γN − γ²B),   N = m_{n₀} + ph m_{n₁},  B = m_{b₀} + ph m_{b₁},  V̂ = m_{v₀} + ph m_{v₁} + m_𝐝,      (6.2)

    s(k; m) = mean over the six orders (i, j, l) of (1, 2, 3) of x_i st(x_i, 0; m) + x_j st(x_j, x_i; m) + x_l st(x_l, x_i + x_j; m).      (6.3)

s is linear in m: s(k; m) = Σ_is_i(k)m_i.

**Proposition 6.1.** If checks 10, 11, 12 of section 11 hold, then F_L(k) ≥ s(k; **m**_L) for every k ∈ ((2π/L)ℤ)³, L ≥ 10.

### 6.2 Moving one coordinate
Fix p = (k₂, k₃), η = x₂ + x₃. For real u ≥ 0 put F(u) = C_L(u + η) − (u + η)²Σ₊w/(u + ξ). By (5.4) F_L(k) = F(u) if u = x₁ > 0, and F_L(0, p) = F(0) − η²d(p) ≤ F(0). With C_L = Σ₊w,

    F(u) = Σ₊w(u + η)(ξ − η)/(u + ξ),    F(u) − F(0) = u R_u,   R_t = Σ₊ w (ξ − η)²/(ξ(ξ + t)) ≥ 0,           (6.4)

since (u + η)/(u + ξ) − η/ξ = u(ξ − η)/(ξ(u + ξ)). Hence for grid points with the same p and u = x₁ > 0

    F_L(k₁, p) − F_L(0, p) ≥ u R_u(p).                                                                       (6.5)

By symmetry the same holds for each axis.

### 6.3 Two squares
Let O_i be the real matrix with entries (O_i)_{σ,σ^i} = σ_iφ(S_i(σ)) and 0 elsewhere. S_i does not contain σ_i, so O_iᵀ = −O_i. O(p) = L⁻¹Σ_je^{ip·j}O_j has entries O_{νν′} = −O_{ν′ν}. Define

    N(p) = −Σ₊Δξ Re(Z_{νν′}O̅_{νν′}),  E = −Σ₊Δ Re(Z_{νν′}O̅_{νν′}),  𝒱(p) = Σ₊Δ sinh ω|O_{νν′}|²,  B(p) = Σ₊Δξ sinh ω|Z_{νν′}|².      (6.6)

**Lemma 6.2.** For 0 < t ≤ 2 and real α, γ:  R_t ≥ 2α(N(p) − ηE) − α²𝒱(p) + (2 − t)α²(2γN(p) − γ²B(p)).                 (6.7)
*Proof.* Expand 0 ≤ Σ₊Δ|√(sinh ω/(ξ(ξ+t)))(ξ − η)Z + α√((ξ+t)sinh ω/(ξ+2))O|². The first diagonal term is R_t. As sinh²ω = ξ(ξ + 2), the product of the two roots is 1 and the cross term is 2αΣ₊Δ(ξ − η)Re(ZO̅) = −2α(N − ηE). In the second diagonal term (ξ+t)/(ξ+2) = 1 − (2−t)/(ξ+2) and sinh ω/(ξ+2) = tanh(ω/2). So R_t ≥ 2α(N − ηE) − α²𝒱 + (2 − t)α²Σ₊Δtanh(ω/2)|O|².
Expand 0 ≤ Σ₊Δ|√tanh(ω/2) O + γξZ/√tanh(ω/2)|². As ξ/tanh(ω/2) = sinh ω, this is Σ₊Δtanh(ω/2)|O|² ≥ 2γN − γ²B. Multiply by (2 − t)α² ≥ 0. ∎
(6.7) holds for all real α, γ at each fixed (t, p). So α, γ may depend on η. No sign of the last bracket is assumed.

### 6.4 Commutators
⟨M⟩ = tr(T^LM)/tr T^L for a matrix M. Put H_i = (TZ_iT⁻¹ + T⁻¹Z_iT)/2 − Z_i. Its Fourier sum has entries ξ_{νν′}Z_{νν′}, ξ_{νν′} = cosh(log λ_ν/λ_{ν′}) − 1 for every pair. Then

    N(p) = Re ½⟨[H(p), O(−p)]⟩,    E = Re ½⟨[Z(p), O(−p)]⟩,    𝒱(p) = ½⟨[TO(p)T⁻¹, O(p)*]⟩.                    (6.8)

*Proof.* O(−p) = −O(p)*, so tr(T^L[H(p), O(−p)]) = −Σ_{ν,ν′}(λ_ν^L − λ_{ν′}^L)ξ_{νν′}Z_{νν′}O̅_{νν′}. The pairs (ν, ν′) and (ν′, ν) contribute equally (Z symmetric, O antisymmetric, the bracket odd). Half of it over tr T^L is −Σ₊ΔξZO̅. The same without ξ gives E. The third commutator is Σ_{ν,ν′}(λ_ν^L − λ_{ν′}^L)(λ_ν/λ_{ν′})|O_{νν′}|²/tr T^L; a pair and its reverse give Δ·2sinh ω|O|². ∎

*B is an N.* Let O^B_i = −(TZ_iT⁻¹ − T⁻¹Z_iT)/2, with entries −sinh(log λ_ν/λ_{ν′})Z_{νν′} (6.9). It is real and antisymmetric, and N(p) formed with O^B in place of O is B(p).

*Ratios.* Let σ, τ be the spins of the layers x₁ = 0, 1 as in (5.2). For i flipped in σ, and for two adjacent sites i, j flipped (the bond ij does not change),

    T_{σ^i,τ}/T_{στ} = r^{−σ_iS_i/2 − σ_iτ_i},    T_{σ^{ij},τ}/T_{στ} = r^{−(σ_iS_i + σ_jS_j − 2σ_iσ_j)/2 − σ_iτ_i − σ_jτ_j},   S_i = S_i(σ), S_j = S_j(σ).      (6.11)

*Closed form.* vJv⁻¹ = J(r − X)²/(r² − 1) = aJ − a′JX and D_σ/D_{σ^i} = r^{σ_iS_i/2}. So TZ_iT⁻¹ is aσ_i on the diagonal and −a′σ_ir^{σ_iS_i/2} at (σ, σ^i); T⁻¹Z_iT is its transpose (6.10). Hence

    H_i = (a − 1)Z_i − a′ sh(S_i)X_i,   (O^B_i)_{σ,σ^i} = σ_iφ_B(S_i),   sh(S) = (r^{S/2} − r^{−S/2})/2,   φ_B(S) = a′(r^{S/2} + r^{−S/2})/2,      (6.12)

(X_i)_{σ,σ^i} = 1. All S are even, so only integer powers of r occur.
By translation invariance L⁻²Σ_{i,j}e^{ip·(i−j)}(…) is a sum over the displacement of j from a fixed i.

### 6.5 Tables e, n₀, n₁, b₀, b₁
*i = j.* ½[Z_i, O_i] = X_iφ(S_i); ½[X_i, O_i] = −Z_iφ(S_i). So by (5.2)

    e = φ(S_i) r^{−σ_iS_i/2 − σ_iτ_i},                                                                       (6.13)
    n₀[ψ] = (a − 1)ψ(S_i) r^{−σ_iS_i/2 − σ_iτ_i} + a′ψ(S_i) sh(S_i) σ_i.                                      (6.14)

*i, j adjacent.* Z_i commutes with O_j. The entry of [sh(S_i)X_i, O_j] at (σ, σ^{ij}) is σ_j[sh(S_i)φ(S_j − 2σ_i) − φ(S_j)sh(S_i − 2σ_j)]. Hence

    n₁[ψ] = −(a′/2) σ_j (sh(S_i)ψ(S_j − 2σ_i) − ψ(S_j)sh(S_i − 2σ_j)) r^{−(σ_iS_i + σ_jS_j − 2σ_iσ_j)/2 − σ_iτ_i − σ_jτ_j}.      (6.15)

*Other i ≠ j.* S_i does not contain j and S_j does not contain i; H_i, Z_i commute with O_j.
Put n₀ = n₀[φ], n₁ = n₁[φ], b₀ = n₀[φ_B], b₁ = n₁[φ_B]. The four adjacent displacements have equal means, and their phases add up to 2cos k₂ + 2cos k₃ = ph(η). So

    E = ⟨e⟩_L,    N(p) = ⟨n₀⟩_L + ph(η)⟨n₁⟩_L,    B(p) = ⟨b₀⟩_L + ph(η)⟨b₁⟩_L.                               (6.16)

### 6.6 Tables v₀, v₁
Let U(e, S) = eφ(S)r^{eS/2}, e = ±1. U_i = DO_iD⁻¹ has the entry U(ρ_i, S_i(ρ)) at (ρ, ρ^i). By cyclicity TO_iT⁻¹O_jᵀT = D·VU_iV⁻¹U_jᵀV·D and O_jᵀTO_i = D·U_jᵀVU_i·D. So the pair (i, j) contributes e^{ip·(i−j)}⟨v_{ij}⟩_L to 𝒱(p), with

    v_{ij} = (VU_iV⁻¹U_jᵀV − U_jᵀVU_i)_{στ}/(2V_{στ}).                                                        (6.17)

In the first product call the configuration after the first V ρ, and the one after V⁻¹ κ: the term is V_{σρ}U(ρ_i, S_i(ρ))(V⁻¹)_{ρ^i,κ}U(−κ_j, S_j(κ))V_{κ^j,τ}. The second product is U(−σ_j, S_j(σ))U(−τ_i, S_i(τ))V_{σ^j,τ^i}. For a site other than i, j:
if neither ρ nor κ occurs in a U, its factor sums to (vv⁻¹v)(σ, τ) = v(σ, τ); if only ρ occurs, summing κ gives ρ = τ and the factor v(σ, τ); if only κ occurs, κ = σ with the same factor; if both occur, the weight relative to v(σ, τ) is

    θ(σ, τ; c, d) = v(σ, c)v⁻¹(c, d)v(d, τ)/v(σ, τ),   ρ = c, κ = d.

*i = j.* With A = σ_i, A₁ = τ_i, y over the four neighbours of i,

    v₀ = ½{ Σ_{e,g=±1}Σ_{c,d∈{±1}⁴} [v(A, e)v⁻¹(−e, g)v(−g, A₁)/v(A, A₁)] Π_yθ(σ_y, τ_y; c_y, d_y) U(e, Σc_y)U(−g, Σd_y) − U(−A, S_i(σ))U(−A₁, S_i(τ)) }.      (6.18)

*i, j adjacent.* They have no common neighbour. With A = σ_i, A₁ = τ_i, D₀ = σ_j, D₁ = τ_j, l = the sum of τ over the neighbours of i except j, l′ = the sum of σ over the neighbours of j except i,

    v₁ = ½{ Σ_{e,f,g,h=±1} v(A, e)v(D₀, f)U(e, f + l)v⁻¹(−e, g)v⁻¹(f, −h)U(h, g + l′)v(g, A₁)v(h, D₁)/(v(A, A₁)v(D₀, D₁))
             − U(−D₀, l′ + A)U(−A₁, l + D₁)r^{−AA₁ − D₀D₁} }.                                                 (6.19)

*i ≠ j, not adjacent, no common neighbour:* both products give r^{−σ_iτ_i − σ_jτ_j}U(−τ_i, S_i(τ))U(−σ_j, S_j(σ)), so v_{ij} = 0.
*Distance two* (displacements (±2, 0), (0, ±2), (±1, ±1)): 6.7 to 6.9 give a function 𝐝 with ⟨𝐝⟩_L ≥ Σ_{j at distance two}|⟨v_{ij}⟩_L|. Therefore

    𝒱(p) ≤ ⟨v₀⟩_L + ph(η)⟨v₁⟩_L + ⟨𝐝⟩_L.                                                                    (6.20)

### 6.7 Distance two: expansion
Let i, j be at distance two, 𝓜 the set of their common neighbours, β = |𝓜|. β = 1 for a straight displacement, β = 2 for a diagonal one. Fix y ∈ 𝓜 and let ℓ(h) = Σ_{c,d}θ(σ_y, τ_y; c, d)h(c, d). From vv⁻¹v = v, Σ_dv⁻¹(c, d)v(d, τ_y) = [c = τ_y] and (5.6),

    ℓ(1) = 1,  ℓ(c) = τ_y,  ℓ(d) = σ_y,  ℓ(cd) = σ_yτ_y + 2(a − σ_yτ_y).

So ℓ is "evaluate at c = τ_y, d = σ_y and add 2(a − σ_yτ_y) times the coefficient of cd". At i one has ρ_i = −τ_i with ratio r^{−σ_iτ_i}, at j κ_j = σ_j with ratio r^{−σ_jτ_j}. Applying ℓ at every y ∈ 𝓜, evaluation at all of them gives the second product of (6.17). What is left is

    v_{ij} = Σ_{∅≠𝓘⊆𝓜} ½Ω_𝓘 L_𝓘 R_𝓘,    Ω_𝓘 = Π_{y∈𝓘}2(a − σ_yτ_y) > 0,                                     (6.21)
    L_𝓘 = r^{−σ_iτ_i}2^{−n}Σ_{ι∈{±1}^𝓘}(Πι_y)U(−τ_i, Σ_{y~i,y∉𝓘}τ_y + Σι_y),   R_𝓘 = r^{−σ_jτ_j}2^{−n}Σ_ι(Πι_y)U(−σ_j, Σ_{y~j,y∉𝓘}σ_y + Σι_y),   n = |𝓘|,

because 2^{−n}Σ_ι(Πι_y)h(ι) is the coefficient of Π_{y∈𝓘}c_y in a function h of signs.

### 6.8 Conditional independence
The *pair* at i is (σ_i, τ_i). It has ten more neighbours: σ_y, τ_y for y ~ i and two *tips*, the spins at i in the layers x₁ = −1 and x₁ = 2. The pairs at i and j have exactly the spins σ_y, τ_y, y ∈ 𝓜, as common neighbours. Let Q_i be the other 10 − 2β neighbours of the pair at i: two tips and 4 − β *exclusive pairs* (σ_y, τ_y), y ~ i, y ∉ 𝓜. The same for j.
*Extra sites* are the sites outside both pairs and their neighbours that are adjacent to exactly one site of Q_i ∪ Q_j. They are:
* for each tip the next site on its vertical line;
* for each exclusive pair at y the pairs (σ_{y′}, τ_{y′}) with y′ ~ y, y′ ≠ i, j, y′ adjacent to no other exclusive position. There are exactly β such y′. *Straight*, i = 0, j = (2, 0), 𝓜 = {(1, 0)}: y = (−1, 0) has y′ = (−2, 0); y = (0, ±1) has y′ = (0, ±2). *Diagonal*, i = 0, j = (1, 1), 𝓜 = {(1, 0), (0, 1)}: y = (−1, 0) has (−2, 0), (−1, 1); y = (0, −1) has (0, −2), (1, −1). At j by reflection.

Let 𝓡_i be the pair at i, Q_i and the extra sites attached to Q_i; 𝓡_j likewise. Everything lies in a box that embeds in the torus as L ≥ 10. **No bond joins 𝓡_i and 𝓡_j, and they are disjoint:** exclusive positions of i and j are different and have the same in-plane parity; the positions y′ have the other parity, and are adjacent to one exclusive position only; tips lie over i and j, which are not adjacent.
Neighbours of the sites of 𝓡_i, counted from the lattice: a tip has one in the pair, one extra, four outside 𝓡_i ∪ 𝓡_j; the extra site of a tip has five outside; an exclusive spin has one in the pair, its partner, β extra ones and 4 − β outside; an extra spin at y′ has one exclusive spin, its partner and four outside.
Condition on all spins outside 𝓡_i ∪ 𝓡_j; these include the common ones, so Ω_𝓘 is fixed. 𝓡_i and 𝓡_j are independent, L_𝓘 depends on 𝓡_i only and R_𝓘 on 𝓡_j only. With the conditional means μ_i, μ_j,

    |½⟨Ω_𝓘L_𝓘R_𝓘⟩_L| = ½|⟨Ω_𝓘μ_iμ_j⟩_L| ≤ ¼⟨Ω_𝓘(μ_i² + μ_j²)⟩_L = ½⟨Ω_𝓘μ_i²⟩_L.                          (6.22)

The last step uses the symmetry of the torus that exchanges the layers x₁ = 0 and 1 and acts in the plane by (z₁, z₂) ↦ (2 − z₁, z₂) (straight) or (1 − z₂, 1 − z₁) (diagonal). It exchanges i and j, fixes each y ∈ 𝓜 and exchanges L_𝓘 with R_𝓘, 𝓡_i with 𝓡_j. As no bond joins the regions, μ_i is also the conditional mean given all spins outside 𝓡_i.

### 6.9 The table 𝐝
**The law of Q = Q_i.** Fix the spins outside 𝓡_i. Write q for the spins of Q, A, B for the pair (in the layers 0, 1), h_A, h_B for the sums of the five other neighbours of A and of B, 𝒥(q) for the number of exclusive pairs with equal spins. The eleven bonds that touch A or B contain (11 + AB + Ah_A + Bh_B)/2 agreements. With the common spins as parameters put

    𝔲(q) = Σ_{A,B}r^{𝒥(q) + (11 + AB + Ah_A + Bh_B)/2},   𝔴(q) = Σ_{A,B}r^{𝒥(q) + (11 + AB + Ah_A + Bh_B)/2}L_𝓘(A, B, q).      (6.23)

There is no other bond inside Q or between Q and the common spins. Each extra site is attached to one tip or one exclusive pair. So

    μ = Σ_qg(q)𝔴(q)/Σ_qg(q)𝔲(q),    g(q) = Π_{tips}g_•·Π_{exclusive pairs}g_• ≥ 0,                             (6.24)

g_• = the weight of the bonds of the tip (pair) to the outside, with its extra sites summed.

**The cone.** Let κ_t, κ₁, κ₂ > 1. Let 𝒯 be the tensor product over the spins of Q of the 2×2 matrices with 1 off the diagonal and, on the diagonal, κ_t for a tip and κ_β for an exclusive spin. Suppose

    κ_t(r⁵ + r) ≥ r⁴(r⁶ + 1),                                                                                (6.25)
    Σ_{g∈{±1}²} r^{(4−β)eq(c,g)}·Π_{ν=1}^{β}(Σ_{h∈{±1}²}r^{4eq(z_ν,h) + eq(h,g) + [h₁=h₂]})·Π_{l=1,2}(κ_β if f_l = g_l, else −1) ≥ 0      (6.26)

for all c, z₁, …, z_β, f ∈ {±1}², eq(x, x′) = [x₁ = x′₁] + [x₂ = x′₂]. **Claim:** every g of (6.24) is Σ_ρβ_ρ𝒯_{ρ,·} with β_ρ ≥ 0.
*Proof.* A positive function of one spin whose two values have ratio in [1/κ, κ] is a nonnegative combination of (κ, 1) and (1, κ). The weight of a spin with d fixed neighbours has ratio in [r^{−d}, r^d], so it is a nonnegative combination of s ↦ r^{d[s=c]}, c = ±1.
*Tip.* If the field of the five fixed neighbours on the extra site has ratio ϱ ∈ [r^{−5}, r⁵], summing the extra site gives the ratio (rϱ + 1)/(ϱ + r), increasing in ϱ, at most (r⁶ + 1)/(r⁵ + r) and at least the reciprocal. With the four fixed neighbours: at most r⁴(r⁶ + 1)/(r⁵ + r) ≤ κ_t, at least the reciprocal.
*Exclusive pair.* Replace the field on each of its two spins (4 − β neighbours) by an extreme c, and the field on each extra pair ν (4 neighbours per spin) by an extreme z_ν, and sum the extra pairs h. g_• is a nonnegative combination of the functions of g ∈ {±1}² in the first two factors of (6.26). (The bond inside the exclusive pair is in 𝒥.) The inverse of the matrix with κ, 1 is (κ² − 1)⁻¹ times that with κ, −1. So (6.26) says that these functions have nonnegative coefficients in the rows of the two-fold tensor product.
Products of nonnegative combinations of rows are nonnegative combinations of rows of the tensor product. ∎

**Bound for μ².** Let c(q) be a real function of the common spins and q with

    [𝒯(𝔲c)]_ρ·[𝒯𝔲]_ρ ≥ ([𝒯𝔴]_ρ)²   for all values of the common spins and all ρ.                              (6.27)

Then μ² ≤ Σg𝔲c/Σg𝔲, the conditional mean of c. *Proof.* 𝒯𝔲 > 0. The numbers π_ρ = β_ρ[𝒯𝔲]_ρ/Σβ[𝒯𝔲] are a probability and μ = Σπ_ρ[𝒯𝔴]_ρ/[𝒯𝔲]_ρ. By Jensen's inequality μ² ≤ Σπ_ρ([𝒯𝔴]_ρ/[𝒯𝔲]_ρ)² ≤ Σπ_ρ[𝒯(𝔲c)]_ρ/[𝒯𝔲]_ρ = Σg𝔲c/Σg𝔲. ∎ No sign of c is used.
With (6.22), since Ω_𝓘 is fixed by the conditioning, |½⟨Ω_𝓘L_𝓘R_𝓘⟩_L| ≤ ⟨½Ω_𝓘c^{(n,β)}⟩_L.

**Counting.** Cases (n, β) = (1, 1), (1, 2), (2, 2). There are four straight displacements; four diagonal ones, each with two singletons 𝓘, equal by reflection, and one 𝓘 = 𝓜. So (6.20) holds with

    𝐝 = 4·½Ω_{y₀}c^{(1,1)} + 8·½Ω_{y₀}c^{(1,2)} + 4·½Ω_{y₀}Ω_{y₁}c^{(2,2)},   Ω_y = 2(a − σ_yτ_y).                (6.28)

y₀, y₁ are two adjacent directions, all choices having the same mean. In c^{(1,2)} the marked neighbour, 𝓘 = {y₀}, is not interchangeable with the other common neighbour y₁. c^{(n,β)} belongs to φ, because 𝔴 does.
Only ⟨𝐝⟩_L ≥ 0 is known. 𝐝 may be negative at single words, and no check may forbid it.

### 6.10 Proof of Proposition 6.1
Let the moving coordinate have t = x_a ∈ (0, 2] and the two others the sum η. By (6.5), (6.7), (6.16), (6.20), and since the coefficient −α² of 𝒱 is ≤ 0,

    F_L(after) − F_L(before) ≥ t·st(t, η; **m**_L).                                                           (6.29)

For t = 0 both sides are 0. The means are the same for the three choices of the vertical axis. Start at k = 0, where F_L = 0, and switch on k_i, k_j, k_l in this order; the intermediate points are grid points and η = 0, x_i, x_i + x_j. Add, and average over the six orders. ∎

Explicitly, s_i(k) = Σ over the axes a and over (η, weight) = (0, ⅓), (x_b, ⅙), (x_c, ⅙), (x_b + x_c, ⅓), {a, b, c} = {1, 2, 3}, of weight·x_a·h_i(x_a, η), with X̂ = 2α + 2(2 − t)α²γ, Ŷ = (2 − t)α²γ² and

| i | n₀ | n₁ | e | v₀ | v₁ | 𝐝 | b₀ | b₁ |
|---|---|---|---|---|---|---|---|---|
| h_i(t, η) | X̂ | ph X̂ | −2αη | −α² | −ph α² | −α² | −Ŷ | −ph Ŷ |

(6.30)

### 6.11 Summation over the momenta
Let P(k) = Σ_yP̂(y)cos(k·y) with P̂ of finite support, invariant under the 48 signed permutations, and **P(k) ≥ 0 for all k**. For k ≠ 0, ε > 0 and by Proposition 6.1

    f_L(k) = C_L/ε − F_L/ε² ≤ C_L/ε − s(k; **m**_L)/ε².                                                       (6.31)

Multiply by P(k) ≥ 0, sum over k ≠ 0, add P(0)f_L(0) = P(0)L³q_L, divide by L³. For L larger than twice the range of P̂ the left side is Σ_yP̂(y)G_L(y). So

    P(0)q_L ≥ Σ_yP̂(y)G_L(y) − 2C_LJ_L + Σ_iS_{i,L}m_{i,L},   J_L = L⁻³Σ_{k≠0}P/(2ε),   S_{i,L} = L⁻³Σ_{k≠0}P s_i/ε².      (6.32)

**The denominators differ:** 1/(2ε) in J_L, 1/ε² in S_{i,L}. With α = 0 all s_i vanish and (6.32) is the row of the ordinary infrared bound. It replaces that row; it is not added to it.

## 7. L → ∞ and the lattice Green function

**Lemma 7.1.** As L → ∞, J_L → J₀ = ∫P/(2ε) and S_{i,L} → S_i = ∫P s_i/ε², both absolutely convergent (∫ = (2π)⁻³∫_{[−π,π]³}dk). The m_{i,L} and C_L are bounded. Hence

    P(0)q_L ≥ Σ_yP̂(y)G_L(y) − 2C_LJ₀ + Σ_iS_im_{i,L} − o(1).                                                (7.1)

*Proof.* 1 − cos x ≥ 2x²/π² on [−π, π], so ε ≥ 2|k|²/π². Each term of s_i has a factor x_a ≤ ε and bounded other factors. So both integrands are h(k) with |h| ≤ c/|k|², continuous for k ≠ 0. For δ > 0 the points k = 2πj/L with 0 < |k| < δ contribute at most (c/4π²)L⁻¹Σ_{0<|j|<δL/2π}|j|⁻² ≤ c′δ, because a shell 2^μ ≤ |j| < 2^{μ+1} has at most const·8^μ points. The integral over |k| < δ is at most c″δ. On |k| ≥ δ the Riemann sums converge. Let L → ∞, then δ → 0. The tables are fixed functions of at most ten spins; |C_L| ≤ a + 1. ∎

**Reduction to Γ.** Let Γ(y) = ∫cos(k·y)/(2ε), 2ε = 6 − 2Σcos k_i, and H(y) = ∫(1 − cos k·y)/ε², convergent as 1 − cos k·y ≤ |k|²|y|²/2. Then J₀ = Σ_yP̂(y)Γ(y). Write s_i(k) = Σ_vŝ_i(v)cos(k·v) with finitely many v, ŝ_i cubic symmetric. s_i(0) = 0 gives Σ_vŝ_i(v) = 0, so

    S_i = −Σ_yP̂(y)Σ_vŝ_i(v)H(y + v),                                                                       (7.2)
    H(y + e_a) = H(y − e_a) + 4y_aΓ(y),                                                                      (7.3)
    H(0) = 0,  H(1,0,0) = ⅔Γ(0),  H(1,1,0) = Γ(0),  H(1,1,1) = (5/3)Γ(0) − 2Γ(1,1,0).                        (7.4)

*Proof.* (7.2): Ps_i = Σ_yΣ_vP̂(y)ŝ_i(v)cos(k·(y + v)) and the sum of all coefficients is 0. (7.3): the difference is ∫2sin(k·y)sin k_a/ε² = −2∫sin(k·y)∂_a(1/ε). Integrate by parts outside a ball of radius δ; the surface term is at most const·δ·δ⁻²·δ² → 0; the rest is 2y_a∫cos(k·y)/ε = 4y_aΓ(y).
(7.4): Σ_a[H(y) − ½H(y + e_a) − ½H(y − e_a)] = −∫cos(k·y)Σ_a(1 − cos k_a)/ε² = −2Γ(y). At y = 0: 3H(1,0,0) = 2Γ(0). At (1,0,0), with H(2,0,0) = 4Γ(1,0,0) from (7.3): 3H(1,0,0) − 2H(1,1,0) = 0. At (1,1,0), with H(2,1,0) = H(1,0,0) + 4Γ(1,1,0): 3H(1,1,0) − 2H(1,0,0) − H(1,1,1) = 2Γ(1,1,0). ∎
By (7.3) and the cubic symmetry of H every value is reduced to y ∈ {0, 1}³ and values of Γ.

## 8. Classes and charges

Let ⟨𝓗_x⟩_L be the mean of Σf·θ_Nf over all lines `H N` with N a site plane (N = x, y or z; the present file has only x), and ⟨𝓗′⟩_L the mean over the lines `H N`, N diagonal. Lemma 3.1 holds for each of the three site planes. For each line of kind `H`, `R`, `E` write its expansion as a list of (even set, weight):

| line | sets and weights |
|---|---|
| `H N`, f = Σc_Aσ_A | c_Ac_B at AΔθ_NB, all ordered pairs (A, B), A = B included |
| `R x B λ` | +λ at B ∪ {x}; −λc_{\|T\|} at BΔT for the 32 odd subsets T of N(x) |
| `E`, f = Σc_Aσ_A | for all ordered pairs (A, B): c_Ac_B(2a)^{\|U\|}(−1)^{\|S_{AB}\|−\|U\|} at AΔϑBΔUΔϑU for each U ⊆ S_{AB}; −c_Ac_B at AΔθB |

Let h(c) be the total weight of all sets in the class c, **summed over all lines of all three kinds**. By (2.1), (4.1), (5.10) and Lemmas 3.1, 5.1

    Σ_ch(c)s_L(c) = ⟨𝓗_x⟩_L + ⟨𝓗′⟩_L + 0 + Σ_{E}Σ_{A,B}c_Ac_B[M₋₁ − M₀] ≥ ⟨𝓗′⟩_L − o(1).                     (8.1)

Every class has exactly one destination:

| class c | destination |
|---|---|
| ∅ | ŵ_H(0) = h(∅) |
| two sites at difference y, whether or not the pair fits into W | ŵ_H(y′) = h(c)/\|orbit of y\| at every point y′ of the cubic orbit of y |
| ≥ 4 sites, n_c ≥ 1 copies A ⊆ W (*window class*) | weight ϕ(A) = h(c)/n_c on each of the n_c distinct sets A ⊆ W of class c |
| ≥ 4 sites, no copy in W (*free class*) | the charge R = Σ_{free}\|h(c)\| |

With U_H(b) = E_b[Σ_{A⊆W}ϕ(A)σ_A], (2.2) and |s_L| ≤ 1, (8.1) becomes

    Σ_yŵ_H(y)G_L(y) + Σ_bProb_L(b)U_H(b) + R ≥ ⟨𝓗′⟩_L − o(1).                                              (8.2)

The absolute values are taken after collecting all lines, one per class. This is where the `R` lines help: they have mean 0 and cancel most of the free weights.

**Rounding.** c₁, c₃, c₅ and (2a)^k are rational but not dyadic. A verifier may use c̃_k = ⌊2^ec_k⌋/2^e and u_k = ⌊2^e(2a)^k⌋/2^e, u₀ = 1, instead. Then the left side of (8.1) changes by at most δ + δ_E, since every moment is at most 1 in absolute value:

    δ = Σ_{lines R}|λ|(6|c₁ − c̃₁| + 20|c₃ − c̃₃| + 6|c₅ − c̃₅|),
    δ_E = Σ_{lines E}Σ_{(A,B)}|c_Ac_B|Σ_{k≥1}binom(|S_{AB}|, k)((2a)^k − u_k).                                (8.3)

With the rounded weights (8.2) holds with R + δ + δ_E in place of R. **Rounding without this charge would be wrong.** All of ŵ_H, ϕ, R, and everything computed from ŵ_H, are then formed from the rounded weights.

**The function P̂.** Lines `P` give numbers p(y), constant on cubic orbits. Let Sym be the average over the 48 signed permutations and

    P̂ = p + Sym(w_A + w_D) + ŵ_H,     P(k) = Σ_yP̂(y)cos(k·y).                                               (8.4)

## 9. The sum over the words

**9.1 Terms.** For a key y (a cubic orbit of size |y|), G_b(y) is the mean of E_b[σ_xσ_{x′}] over all unordered pairs {x, x′} ⊆ W with x − x′ in the orbit; G_b(0) = 1. By (2.1), (2.2) Σ_bProb_L(b)G_b(y) = G_L(y).
A line `T` is a number t with even sets A, B ⊆ W that are isometric in ℤ³ (the isometry need not map W to itself). By (2.1), (2.2) Σ_bProb_L(b)(E_b[σ_A] − E_b[σ_B]) = 0.
For table i let m_i(b) be the mean of E_b[table i evaluated at x ↦ σ_{γx}] over the 48 signed permutations γ and the flip. All table sites have |x|₁ ≤ 2, so they fit in W as I contains 0 and its neighbours (check 9). By symmetry Σ_bProb_L(b)m_i(b) = m_{i,L}.
Let J*, S_i⁻ ≤ S_i⁺ be rational with J* ≥ χ₀ + J₀ and S_i⁻ ≤ S_i ≤ S_i⁺. Put Δ(b) = Σ_i min(S_i⁻m_i(b), S_i⁺m_i(b)). Word by word Δ(b) ≤ Σ_iS_im_i(b), whatever the signs. So Σ_bProb_L(b)Δ(b) ≤ Σ_iS_im_{i,L}. Define

    𝓛(b) = Σ_{keys y}p(y)|y|G_b(y) − 2(a − G_b(e₁))J* + Σ_T t(E_b[σ_A] − E_b[σ_B]),
    margin(b) = |Γ(I)|⁻¹Σ_{γ∈Γ(I)}[𝓛(γb) − Σ_NU_N(γb) + Δ(γb) − U_H(γb)] − R − δ − δ_E.                     (9.1)

**9.2 Lemma.** If margin(b) ≥ m for all b and P(k) ≥ 0 for all k, then

    P(0)q_L ≥ m + ⟨𝓗_diag⟩_L − o(1),    𝓗_diag = 𝓗_yz + 𝓗_xy + 𝓗_D + 𝓗′,                                   (9.2)

𝓗_D the sum of f·θf over the lines `F diag`. (In general: 𝓗_diag contains all blocks on diagonal planes. All blocks on the site planes x, y, z are ≥ 0 by Lemma 3.1 and are dropped, as 𝓗_y is below.)
*Proof.* Multiply (9.1) by Prob_L(b) ≥ 0, whose sum is 1, and use (2.3), 9.1 and (3.3):

    m ≤ Σ_yp(y)G_L(y) − 2C_LJ* + Σ_iS_im_{i,L} − Σ_N⟨𝓗_N⟩_L − Σ_bProb_L(b)U_H(b) − R − δ − δ_E.

By (8.2) the last four terms are at most Σŵ_HG_L − ⟨𝓗′⟩_L + o(1). ⟨𝓗_y⟩_L ≥ 0 is dropped. By (8.4) and since G_L is cubic symmetric Σ(p + ŵ_H)G_L = ΣP̂G_L − Σw_AG_L − Σw_DG_L. By (5.9) −Σw_AG_L ≤ 2C_Lχ₀ + o(1), by (3.2) Σw_DG_L = ⟨𝓗_D⟩_L. Together

    m ≤ Σ_yP̂(y)G_L(y) + Σ_iS_im_{i,L} + 2C_L(χ₀ − J*) − ⟨𝓗_diag⟩_L + o(1).

By (7.1) the first two terms are at most P(0)q_L + 2C_LJ₀ + o(1). Finally 2C_L(J₀ + χ₀ − J*) ≤ 0 since C_L ≥ 0. ∎

*Remarks.* J* is one number for all words; it may be too large, not too small. The row (7.1) is used once, for this P. The number h(∅) is part of P̂(0) and does not occur in the margin.

## 10. Conclusion

*Proof of Theorem 2.* Let C = Σ_E|h_E||E| for 𝓗_diag as in Corollary 3.4; every function f in it depends on spins in [−R₀, R₀]³ on one closed side. Fix k ≥ 0 and put n = k + R₀. For even L ≥ 2n + 4 (and as large as 2.1 asks), (9.2), (3.1) and (2.4) give

    P(0)·((2k+1)³/L³ + m_k(K)) ≥ P(0)q_L ≥ m − o(1) − C m_k(K).

C, m, P(0), m_k(K) do not depend on L. L → ∞ gives (P(0) + C)m_k(K) ≥ m. This holds for every k with the same C, and P(0) > 0 by check 2. ∎

**Where each check is used.** 1: form; it also makes every key of a `P` line the difference of a pair in W, so that G_b(y) in 9.1 is a mean over a nonempty set. 2: section 10. 3: `T` lines, 9.1. 4: signs of the half spaces in (3.2), (5.7). 5: Lemma 3.5. 6: (6.31). 7: void here. 8: Lemma 9.2. 9: 9.1; it also puts all table sites (|x|₁ ≤ 2) into W. 10, 11, 12: (6.25), (6.26), (6.27). 13, 14: 3.3 and even sets. 15: J*, S_i are proved bounds. 16: section 4. 17: 5.4.
What no check concerns holds for every file: the symmetry of the torus, r > 1, L even and large.

## 11. The finite computation

A verifier can be written from this section. It covers files without the older line kinds `V` and `X`, which do not occur here (for them see `longdeg.md` 3B; check 7 belongs to them).

### 11.1 The file
Text. Blank lines and lines starting with `#` are ignored. The first other line is `longcert 8`. Fields are separated by blanks. An unknown keyword is an error. Integers are decimal. A *site* is `x,y,z`. A *site set* is a list of distinct sites joined by `/`, `-` for the empty set.

| line | occurs | meaning |
|---|---|---|
| `r p q` | once | r = p/q |
| `flin f`, `fb g_B`, `ff g_F`, `vdeg 0` | once each | denominators 2^f of `P`, `T`; 2^{g_B} of `B`; 2^{g_F} of `F`; `vdeg` is void here |
| `claim u v` | once | m = u/v |
| `inner I` | once | the set I |
| `P a,b,c n` | at most once per key a ≥ b ≥ c ≥ 0 | p(y) = n/2^f at every point y with sorted absolute values (a, b, c) |
| `F diag\|e\|d y:c …` | any number | φ(y) = c/2^{g_F} |
| `T n A B` | any number | t = n/2^f |
| `def φ₀ φ₂ φ₄ α₀ α₁ α₂ γ₀ γ₁ κ_t κ₁ κ₂` | once | φ(0), φ(±2), φ(±4); α(η) = α₀ + α₁η + α₂η²; γ(η) = γ₀ + γ₁η; integers or fractions |
| `ctab n β h`, then a row of 1024 integers | for (n, β) = (1,1), (1,2), (2,2) | c^{(n,β)}(q)·2^h, q = 0, …, 1023, 11.5 |
| `plane N I′ 𝓢` | at most once per N | block family; the order of the sites h₀, h₁, … in 𝓢 matters |
| `B C k`, then 2^{\|𝓢\|} rows of k integers | belongs to the last `plane`; once per C | B_C[u][j]·2^{g_B}, u = 0, 1, … |
| `fh g`; `H N A:c …` | `fh` once if there is an `H` line, else never | coefficients c/2^g |
| `fg g`; `R x B l` | the same for `R` | λ = l/2^g, l ≠ 0 |
| `fe g`; `E A:c …` | the same for `E` | coefficients c/2^g |

Everywhere bit 1 means spin −1, bit 0 spin +1. In u bit i (value 2^i) belongs to h_i; the index u′ is formed in the same way from the spins at θ_N(h_i).

### 11.2 Geometry
S(I), 𝔅(I), W, E_b, V(b), Γ(I) as in 2.2; planes, θ_N, s_N as in section 3. **Bonds between two sites of S are not in 𝔅(I) and are never counted** (in the 22-site window there are such pairs, for example (1,1,0), (2,1,0)). Γ(I) may contain translations. Γ(I′) is formed from I′ alone.
Present file: I = {0, ±e₁, ±e₂, ±e₃, 2e₁}, |S| = 22, |𝔅(I)| = 41, |Γ(I)| = 16 with the flip.

### 11.3 Expansion and P̂
1. Class weights h(c) by the table in section 8, with c_k from (4.1), 2a = 2(p² + q²)/(p² − q²), exact or rounded as in (8.3). Classes under all isometries of ℤ³ (48 signed permutations and translations). Pairs of sets are ordered pairs. H-weights carry 2^{−2g}, E-weights 2^{−2g}, R-weights 2^{−g}, each with its own g.
2. n_c = number of **distinct** sets A ⊆ W of class c. ŵ_H, ϕ, R by the second table of section 8. δ, δ_E by (8.3).
3. w_D by (3.2); w_A, χ₀ by 5.3; P̂ by (8.4). P(0) = Σ_yP̂(y). P(X) = Σ_yP̂(y)Π_iT_{|y_i|}(X_i) with Chebyshev polynomials, X_i = cos k_i.

### 11.4 Γ, J*, S_i
Γ(y) = (2π)⁻³∫cos(k·y)/(6 − 2Σcos k_i)dk; Γ(0) = 0.2527310098…. J* is a rational number with χ₀ + Σ_yP̂(y)Γ(y) ≤ J* ≤ (the same) + 10⁻⁹. S_i⁻ ≤ S_i ≤ S_i⁺, S_i⁺ − S_i⁻ ≤ 10⁻⁹, S_i from (7.2) to (7.4), ŝ_i from (6.30) with x_a = 1 − cos k_a. All need *proved* two-sided enclosures of Γ. A value that is needed and missing is an error, never 0.
Two ways that were used:
* *First program.* From 6Γ(y) − Σ_eΓ(y + e) = [y = 0] and y_i(Γ(y+e_j) − Γ(y−e_j)) = y_j(Γ(y+e_i) − Γ(y−e_i)) (the Fourier form of sin k_j∂_i(1/ε) = sin k_i∂_j(1/ε)) all Γ(y) − Γ(0) are rational combinations of 1, Γ(1,1,0) − Γ(0), Γ(1,1,1) − Γ(0). As −½ ≤ Γ(y) − Γ(0) ≤ 0 and the coefficients grow exponentially, far points enclose the two unknowns. Γ(0) = ∫₀^∞(e^{−2t}I₀(2t))³dt by a power series on [0, T] and an asymptotic expansion with remainder on [T, ∞).
* *Second program.* Γ(y) = ∫₀^∞Π_ie^{−2t}I_{y_i}(2t)dt, trapezoidal rule in log t with an error bound from analyticity (`green.md`).

A test by the harmonic relations alone does not see an error that is the same at every y; compare Γ(0) with an independent value, for example Watson's closed form [known: Watson, Quart. J. Math. 10 (1939) 266].

### 11.5 Tables
i = the origin, j = (0,1,0), layers x₁ = 0 (σ) and x₁ = 1 (τ). Sites (x₁, x₂, x₃); δ₀ = (1,0), δ₁ = (0,1), δ₂ = (−1,0), δ₃ = (0,−1) in the coordinates (x₂, x₃).

| table | formula | spins |
|---|---|---|
| e; n₀; b₀ | (6.13); (6.14) with ψ = φ; with ψ = φ_B | (0,0,0), (1,0,0), (0,δ_m) |
| n₁; b₁ | (6.15) with ψ = φ; with ψ = φ_B | (0,0,0), (1,0,0), (0,1,0), (1,1,0), (0,0,±1), (0,−1,0), (0,2,0), (0,1,±1) |
| v₀ | (6.18) | (0,0,0), (1,0,0), (0,δ_m), (1,δ_m) |
| v₁ | (6.19), l = Σ over (1,0,±1), (1,−1,0), l′ = Σ over (0,2,0), (0,1,±1) | these, (0,0,0), (1,0,0), (0,1,0), (1,1,0) |
| 𝐝 | (6.28) | the ten *slots*: m = (0,δ_m), 4+m = (1,δ_m), m = 0, …, 3; 8 = (−1,0,0); 9 = (2,0,0) |

Bit i of the index q of c^{(n,β)} belongs to slot i. Common positions are m < β, marked ones m < n. So 𝐝(q) = 2Ω₀(c^{(1,1)}(q) + 2c^{(1,2)}(q)) + 2Ω₀Ω₁c^{(2,2)}(q), Ω_m = 2(a − q_mq_{4+m}).

### 11.6 Margin
(9.1), with G_b, m_i(b), Δ from 9.1, U_N from (3.3), U_H from section 8. Y(b′) = 0 if there is no block for C(b′).
*Remark for programs.* V′ cancels: V(b)U_N(b) = Σ over the spins of I∖I′ of r^{number of satisfied bonds in 𝔅(I)∖𝔅(I′)}·Ȳ(b′).

### 11.7 The checks
All are exact statements about rational numbers.

1. p > q > 0; exponents ≥ 0; u, v > 0; lines and keys occur as often as 11.1 says; every key ≠ 0 of a `P` line is the difference of a pair in W.
2. P(0) > 0.
3. Every `T` line: A, B nonempty, of the same even size, distinct sites, in W, and B is the image of A under an isometry of ℤ³.
4. `F diag`: distinct sites with y₁ ≥ y₂. `F e`, `F d`: distinct sites with y₁ ≥ 0.
5. Every plane: ∅ ≠ I′ ⊆ I; S(I′) ⊆ W; θ_NI′ = I′; no bond of 𝔅(I′) has ends strictly on opposite sides; 𝓢 is, as a set, S(I′) ∩ {s_N > 0} or S(I′) ∩ {s_N < 0}, sites distinct; C ⊆ S(I′) ∩ {s_N = 0}; matrices complete. (The programs also ask that Γ(I) maps I′ to itself. The proof does not need it.)
6. P(X) ≥ 0 on the whole cube [−1, 1]³.
7. Void (lines `V`, `X`).
8. m > 0 and margin(b) ≥ m for **all** 2^{|S|} words b.
9. I contains the origin and its six neighbours; three complete `ctab` rows.
10. κ_t, κ₁, κ₂ > 1 and κ_t(r⁵ + r) ≥ r⁴(r⁶ + 1).
11. (6.26) for β = 1 (64 inequalities) and β = 2 (256).
12. (6.27) for (n, β) = (1,1), (1,2), (2,2): 1024 inequalities each. Q = slots m, 4+m with β ≤ m ≤ 3 and the tips 8, 9; h_A = q₀+q₁+q₂+q₃+q₈, h_B = q₄+…+q₇+q₉; L_𝓘(A, B, q) = r^{−AB}2^{−n}Σ_{ι∈{±1}ⁿ}(Πι)U(−B, Σ_{m≥n}q_{4+m} + Σι); 𝒯 acts only on the slots of Q.
13. `fh` occurs once iff there are `H` lines; each has at least one entry, distinct nonempty sets, distinct sites in a set.
14. For every `H` line s_N(x) ≥ 0 at all sites, and all |A| have the same parity.
15. All values of Γ needed for J* and S_i are enclosed. The range is read from the final P̂.
16. `fg` occurs once iff there are `R` lines; l ≠ 0; sites of B distinct, x ∉ B, |B| odd; coordinates at most 1000 in absolute value.
17. `fe` occurs once iff there are `E` lines; each has at least one entry, distinct nonempty sets, distinct sites; **x₁ ≥ 0**; equal parity in one line; coordinates at most 1000.

The bound 1000 protects programs with 32-bit coordinates; the proof does not need it. **Nothing** is to be checked for the signs of blocks, `F` lines, λ, c^{(n,β)}, 𝐝, S_i or m_i(b).
Check 6 was done by subdivision: the first program with Bernstein coefficients on boxes, the second with a Taylor expansion at the centre of each box, the third with Chebyshev coefficients on boxes. The second program computes the lower bound of a box in 128-bit fixed point and partly in binary64, with a proved error bound (`genverify2.md` section 9), and goes to exact arithmetic where that does not decide; a run with this step in exact arithmetic throughout gives the same output. A test on a grid proves nothing: the least value is about 2.0·10⁻⁶ near X = (0.9825, 0.9825, 0.9825) [float].

### 11.8 The file `cert8_626_401` and its numbers
SHA-256 of the plain text `3fbcb26ee9aa99ecdcf39b4a42953b588972f4e8e0a90ce2887b49eb7f40e4bf`. r = 626/401, m = 3/40000.
Lines: 16 `P`; `F` 1107 diag, 805 e, 705 d; 27,910 `T`; `H` 431 on x, 778 on xy; 2,324 `R` with |B| ∈ {1, 3, 5, 7}; 157 `E` with x₁ ≤ 4 and at most 3 sites with x₁ = 0 in a set.
Blocks: y, 272 of 64 rows; yz, 6 of 512 rows; xy with I′ = {0, ±e₁, ±e₂, ±e₃}, 5 of 128 rows.
φ = 1, 1831/2000, 7289/10000; α = 4361/10000 − (29/80)η + (17/250)η²; γ = 309/2500 + (1133/5000)η; κ_t = 849/100, κ₁ = 141/25, κ₂ = 5.

Values for comparison [exact, printed rounded]. Column A: c_k and (2a)^k rounded down to 2⁻⁴⁴. Column B: exact.

| quantity | A | B |
|---|---|---|
| classes ∅ / pairs / window / free | 1 / 146 / 7,080 (170,607 copies) / 7,463 | the same |
| h(∅) | −514.175979509887 | −514.175979509884 |
| R | 2992332015699027215/604462909807314587353088 = 4.950398059·10⁻⁶ | 4.951053904·10⁻⁶ |
| δ; δ_E | 1.069042887·10⁻⁸; 1.645101050·10⁻¹¹ | 0; 0 |
| P(0) | 1.000001941538 | 1.000001941436 |
| χ₀ | 0.002072662902946 | the same |
| J* | 0.010033639890358 | 0.010033639888709 |
| S: n₀, n₁ | 0.0151103517937, 0.0603053329360 | 0.0151103517900, 0.0603053329209 |
| S: e, v₀ = 𝐝, v₁ | −0.0000629634971, −0.0029672393784, −0.0118487652215 | −0.0000629634972, −0.0029672393776, −0.0118487652184 |
| S: b₀, b₁ | −0.0000904744358, −0.0003608132324 | −0.0000904744357, −0.0003608132323 |
| range of P̂; of Γ | 30; 38 | the same |
| orbits of words; words | 271,632; 4,194,304 | the same |
| least margin | **7.512363062·10⁻⁵** | **7.513372164·10⁻⁵** |
| at word | 914221 = 0x0df32d (bit i = site i of S in lexicographic order) | the same |
| words below 3/40000 | 0 | 0 |

At that word m_i = 1.533863802552 (n₀), −0.425585595688 (n₁), 0.828814361422 (e), 2.629161884800 (v₀), −0.911722166722 (v₁), 1.052772241630 (𝐝), 4.331488879981 (b₀), −1.106521737699 (b₁), and Δ = −2.655083786·10⁻³.
The room is small: m is 99.8 % of the least margin, and the constants κ are close to their limits: the least admissible values are 8.48363, 5.63455 and 4.99498, against 8.49, 5.64 and 5 in the file. The cancellation is large: Σ_{free}|h| of the `H` part alone is about 1.5·10⁴ and R is 5·10⁻⁶. So integers of sufficient length, or a proved error bound, are necessary.

### 11.9 How the file was found (not part of the proof)
The `H`, `R`, `E` lines come from a joint semidefinite and linear programme on the window with I₁ = {0, ±e₁, ±e₂, ±e₃} and its 18 shell sites: odd functions with single sites up to |x|₁ = 7 and triples near the planes x₁ = 0 and x₁ = x₂, together with the `F` rows. They were then kept fixed, multiplied by one common factor, and the blocks and `T` lines were solved again on the 22-site window (`hybrid.md` 15).
On the larger window a class has more copies. The difference between the two class means is −h(c)[(1/n₁)Σ_{A⊂W₁}σ_A − (1/n)Σ_{A⊂W}σ_A] = Σ_Ax_A(σ_A − σ_{A₀}) with Σx_A = 0, a sum of ordinary `T` lines, which check 3 covers. Nothing about the origin of the file is used in the proof.

## 12. Who checked what

| object | author | checked by |
|---|---|---|
| form of the argument: window, blocks, axis rows, comparison with the cube | `flagcert.md`, `winlong.md`, `vdiag.md`, `moment-rows.md` | referees `winlong-referee.md`, `vdiag-referee.md`, `moment-referee.md`; a third reader for the format without `H`, `R`, `E` lines (`third-reader.md`) |
| deficit row (section 6) | `deficit.md`, after PR 302393 | `deficit-referee.md`; `third-reader.md` |
| lines `H`, charge R, direct proof | `hybrid.md`, `joint.md` 4 | one referee, `hybrid-referee.md` |
| lines `R` | `longcert7.md` | one referee, `longcert7-referee.md` |
| lines `E` | `triples.md`, `hybgrow.md` 3.2 | one referee, `exponent-referee.md` |
| all of it once more | this text | every step was derived again while writing; no gap was found. This text was then read by one referee, `proof-upper-referee.md`: no error, one gap in Theorem 2 for kinds of files that the present file does not use; repaired in sections 8 and 9 |

**Programs.** First verifier `rs/gencert` (version 021fb3fe). Second verifier `rs/flagverify2` (`genverify`, version 3091be4d), written by another agent from the specifications, by its reports without sight of the first. Both versions were committed before the file was. Both accept; all intermediate values that both print agree [exact]. Logs: `hcert_runs/verify_cert8_626_401_*.log`.
*Damaged copies* (`coord_check_cert8_626_401.log`): eleven files, each with one change (claim, r, one `H` line removed, one `H` coefficient, sign of an `R` line, an `R` line removed, x ∈ B, sign of an `E` coefficient, an `E` line removed, x₁ < 0, mixed parity): both programs reject all eleven.
*Constants* (`kappa_limits_…`): each κ is accepted just above and rejected just below its own limit by both.
*Lines against definitions:* all 2,324 `R` lines and all 157 `E` lines of the file agree with direct evaluation on random configurations, modulo a prime or in floating point (`rline_config_…`, `econfig_…`, `flipgen_coord_…`).

**Third verifier** `rs/verify3` (`verify3.md`), written later by another agent from sections 1 to 11.7 of this text only and committed before its first run. It uses exact coefficients, accepts the file, and finds the least margin of column B at the same word; 56 controls were judged as predicted. Its first run on the file at 587/376 ended in a false rejection, because a limit on the depth of the search in check 6 was too low; the limit was raised.

**Done for this text** (`rs/proofcheck`, logs `proof_runs/`):
* Both verifiers were built again from this branch and run on the unpacked file, SHA-256 checked: both accept, and apart from the running times their output equals the stored logs (`rerun_first.log`, `rerun_second.log`).
* `proofcheck eval`: a third evaluation of section 11 in double precision [float], sharing no code with the verifiers. All values of column B are reproduced to the printed digits: classes, R, J, the eight S_i, the least margin 7.51337·10⁻⁵ at word 0df32d, no word below the claim among all 4,194,304. The constants J₀ and S_i were in addition integrated directly over the zone (agreement 5·10⁻⁸), which tests (7.2) to (7.4) and the two denominators. This is not a third exact verification. The author had read the source of the two verifiers before.
* `proofcheck ident`: (4.1), (5.5), (5.10) as whole traces, (6.12) to (6.15), (6.18), (6.19), (6.21) entry by entry modulo 2⁶¹ − 1 at random r and φ, three seeds: no difference; a wrong version of each fails. The regions 𝓡_i, 𝓡_j of 6.8 were built from the lattice on the torus of side 10 and have the neighbours and the separation stated there.

**Limits.**
1. Not in Lean. The Lean theorems of 1.3 cover only small parts. The bounds with a Lean proof are weaker: ½ log(11/7) < 0.2259926 [kernel, `Ising.Long.kc3_le_117`], and 0.22880 behind the last comparator tag.
2. Lines `H`, `R`, `E` and the direct form of the argument have been read by one second reader each, and by the author of this text.
3. All authors, referees and programmers were AI agents, several of them sessions of the same model. Common mistakes are possible. No human expert has checked the proof.
4. The first two verifiers were written from the same specification, the third from this text. An error in this text itself would be in all three.
5. The programs, the compiler, the library for long integers and the hardware are trusted.
6. A direct numerical test of the whole inequality (9.2) with the rows of this file has not been made: the range 30 of P̂ needs a torus with L > 60.

## 13. Credit

No priority is claimed for the method or the parts below.

* R. Wang, *The Turán density of K₅⁽⁴⁾ is 11/16*, hexagon:2612.09073: positive semidefinite forms on **all** functions of a half-window ("flag" blocks). This started the present line of work.
* Z. Qiu, arXiv:2611.31872: the refined coefficient coth 2K − G(e₁) of the infrared bound, forcing of the zero mode on the octahedral window, the conditional representation by shell words and their orbits, translation rows (here `T`), spectral rows.
* nikcron, `lefttosolve2/open-math-agents` PR 267373: the sum rule (5.5), its use as a signed one-axis test, the formula for the deficit along one momentum coordinate (6.4), positivity of the transfer matrix at every distance, blocks on x = 0 and x = y. The blocks and the diagonal plane were published there before our work.
* K. Hübner, PR 302393: the operator bound for the deficit (section 6), commutator tables, the treatment of the distance-two terms (6.7 to 6.9), and the three values φ = 1, 0.9155, 0.7289 of the trial operator, which the present file uses. The blocks on both planes are also used there and in hexagon:2612.04854.
* Public notes by R. Wang on one of our earlier certificates: while checking them, we arrived at the idea of combining far single spins and spin triples in one reflection matrix.
* M. Cho, B. Gabai, Y.-H. Lin, V. A. Rodriguez, J. Sandor, X. Yin, *Bootstrapping the Ising Model on the Lattice*, arXiv:2206.12538: spin-flip identities combined with reflection positivity, diagonal planes included, in a semidefinite programme. Our `R` and `H` lines are of this kind.
* J. Fröhlich, B. Simon, T. Spencer, Commun. Math. Phys. 50 (1976) 79: infrared bound. J. Fröhlich, R. Israel, E. H. Lieb, B. Simon, Commun. Math. Phys. 62 (1978) 1: reflection positivity, including site planes.
* C. M. Fortuin, P. W. Kasteleyn, J. Ginibre, Commun. Math. Phys. 22 (1971) 89: FKG inequality.
* The value for comparison is β_c ≈ 0.221654626(5) [MC], A. M. Ferrenberg, J. Xu, D. P. Landau, Phys. Rev. E 97 (2018) 043301. It is not a bound and is not used.

New in this repository, as far as we know, are: polynomials α(η), γ(η) and the third step in 6.10, the comparison of 3.2 in this form, the lines `H` with triples, `R` as a means against free classes, `E`, and the certificates. Whether any of these is in the literature was not searched exhaustively. More detail: `blueprint/3d/README.md` "Credit", `lit-upper-2026-12-27.md`.

## 14. Reproduce

In `numerics/`; about 0.1 GB on disk, up to 7 GB of memory for the second verifier.

    cat hcert_runs/cert8_626_401.txt.xz.part-* | xz -d > c.txt ;  shasum -a 256 c.txt
    for d in gencert flagverify2 proofcheck; do (cd rs/$d && cargo build --release); done
    rs/gencert/target/release/gencert verify c.txt                       # first verifier
    rs/flagverify2/target/release/genverify c.txt 7 dyad=44              # second verifier, column A
    rs/flagverify2/target/release/genverify c.txt 7                      # column B
    QUAD=1 rs/proofcheck/target/release/proofcheck eval c.txt 7          # float evaluation of section 11
    rs/proofcheck/target/release/proofcheck ident 1                      # identities

## 15. Corrections to earlier texts

None concerns the truth of the bound.

1. `hybrid.md` 15.4 calls the file at 626/401 a candidate and not a solid result. That was the state before the second verifier ran; `flag-ising.md` has the present state.
2. `joint.md` 4.5 says that the pairs from `H` lines reach |y|₁ = 8. With `R` and `E` lines the range must be read from P̂ (check 15 here); `longcert7.md` says so.
3. `vdiag.md` asks L ≥ 2n + 2, the Lean lemma for (2.4) L ≥ 2k + 3. Both hold for the L used here.
4. `winlong.md` 3.7 and `flagcert.md` quote the infrared bound as an outside input. It is the case α = 0 of section 6, so the proof does not depend on the quotation.
5. `hybgrow.md` 3.2 and `hybrid.md` 2.3 assume K < β_c and uniqueness of the Gibbs state. The direct proof needs neither.
6. `longdeg.md` 3B.9 says that the proof must be read again for other windows. Sections 2, 3 and 9 hold for every finite I with check 9 and every family of blocks with check 5.
