# Proof

Notation follows `lean/R42Defs.lean`.

## Setting

For n ≥ 4 let t = t_n = sec(π/n), r = √t. Vertices ṽ_j = (1, r cos(2πj/n), r sin(2πj/n)) ∈ ℝ³.
Local effects are linear functionals e with e(ṽ_j) ≥ 0 for all j. For n_1, …, n_k a state is a tensor
M ∈ (ℝ³)^{⊗k}; X_k = {M : M_{0…0} = 1, (e_1 ⊗ … ⊗ e_k)(M) ≥ 0 for all local effects};
P_k = {ṽ_{j_1} ⊗ … ⊗ ṽ_{j_k}}. A composite is any K with P_k ⊆ K ⊆ X_k. ‖·‖ is the plain Euclidean norm
of the 3^k coordinates. C_* = ∏_j (1 + t_{n_j}).

## 1. Counterexample to the weighted bound (k = 3)

For n = 10, let M_{000} = 1, M_{111} = 1/r, M_{122} = M_{212} = M_{221} = −1/r, all else 0. With extreme
effects f_j = (1, −r cos α_j, −r sin α_j), α_j = (2j+1)π/10, one gets
(f_i ⊗ f_j ⊗ f_l)(M) = 1 − t cos(α_i + α_j + α_l) ≥ 0, since the sum of three odd multiples of π/10 is an
odd multiple of π/10. Hence M ∈ X_3, but ⟨M,M⟩_H = 1 + 32 cos⁴(π/10) = 16 + 5√5 > 27.
So the two-polygon norm bound does not extend; the proof below avoids it.

## 2. One-polygon lemma

Rescale spatial coordinates by 1/r: vertices become (1, u) with |u| = 1, extreme effects (1, d) with d
running over a regular n-gon of radius t (its convex hull contains the unit disk). Put h = 2/t²,
β = h − 1 = cos(2π/n) ≥ 0. Averages over the effect vertices satisfy E d = 0, E ddᵀ = I/h,
E d^{⊗3} = 0 (roots of unity, n ≥ 4).

**Lemma 1.** Let A be a vector in a Euclidean space, B linear from ℝ² into it, b ∈ ℝ², with
‖A + Bd‖ ≤ 1 + b·d for all effect vertices d. With a = ‖A‖, c = |b|:
  ‖B‖²_F ≤ h − β max(a², c²).

*Proof.* The set {d : ‖A + Bd‖ ≤ 1 + b·d} is convex, so the inequality holds on the unit disk; hence
a, c ≤ 1. Let f(d) = (1 + b·d)² − ‖A + Bd‖² ≥ 0 and μ = E f. The moments give
μ = 1 − a² + (c² − ‖B‖²_F)/h and E[d f] = t²(b − BᵀA). If c ≤ a, μ ≥ 0 gives the claim. If c > a, set
v = b/c; inserting d = −v gives ‖Bv‖ ≤ 1 − c + a. Since |d| = t and f ≥ 0, ‖E[d f]‖ ≤ tμ, so
μ ≥ t(c − ⟨A, Bv⟩) ≥ t(1 + a)(c − a) ≥ c² − a², which rearranges to ‖B‖²_F ≤ h − βc². ∎

## 3. Euclidean bound (`euclidean_bound`)

**Theorem.** ‖M‖² ≤ C_* for M ∈ X_k, with equality iff M ∈ P_k.

*Proof by induction on k.* For k = 1, ‖M‖² = 1 + t|u|² ≤ 1 + t with equality exactly at vertices.
For the step, write the last factor's coordinates as T = T_0 ⊗ e_0 + T_1 ⊗ e_1 + T_2 ⊗ e_2 (rescaled) and
contract with (1, d): T_0 + d_1T_1 + d_2T_2 = A + Bd (after dividing by √C, C the bound for the other
factors). The contraction is an unnormalised element of X_{k−1} of mass 1 + b·d, so by induction
‖A + Bd‖ ≤ 1 + b·d (also at mass zero, where the conditional state vanishes). With spatial weight w = t
for the new factor, the new squared norm divided by C equals a² + w‖B‖²_F ≤ wh + (1 − wβ)a² ≤ 1 + w, using
Lemma 1, h − β = 1, a ≤ 1 and wβ = 2/t − t < 1 (t > 1). Equality forces a = 1, i.e. the marginal on the
other factors attains its bound, hence is a pure product; a pure marginal splits the tensor (every
conditional state lies on the same extreme ray), and the base case forces a vertex on the last factor. ∎

(With weight w = 2 the same step gives the weighted bound, valid only when 2β ≤ 1, i.e. n ≤ 6.)

## 4. Factorisation of permutations of P_k

**Lemma 2.** Four distinct elements of P_k are linearly dependent iff they lie in one fibre (all indices
but one fixed).

*Proof.* Any three distinct lifted vertices are independent (a line meets a circle in at most two points),
hence any at most three distinct products are independent. In a dependence of four distinct products all
coefficients are non-zero; an index taking two or three values could be separated by local functionals,
leaving a dependence of at most three products — impossible. So some index takes four values; its 3×4
local matrix V has a one-dimensional kernel, and V diag(λ) Wᵀ = 0 forces rank W ≤ 1; normalisation makes
the four remaining products equal. ∎

**Proposition.** A linear bijection g permuting P_k equals (R_1 ⊗ … ⊗ R_k) ∘ π with R_j ∈ D_{n_j} and π
permuting factors of equal size.

*Proof.* By Lemma 2 (n_j ≥ 4), g preserves the Hamming graph K_{n_1} □ ⋯ □ K_{n_k} (adjacent = differ in
one index); maximal cliques are fibres. At each point g induces a permutation of directions; along an edge
it agrees for the edge's direction, and for any other direction completing the edge to a diagonal-free
4-cycle shows agreement. The graph is connected, so the permutation π is global and respects clique
sizes. After removing π each output index depends only on the matching input index; restricted to a fibre
g is a linear map permuting the lifted vertices, affine on the normalisation plane, hence a cycle
automorphism i ↦ a ± i, i.e. an element of D_{n_j}. Products span the space. ∎

## 5. Reversible maps of any composite (`reversible_local`)

Let g(K) = K. Then gP_k ⊆ X_k and g⁻¹P_k ⊆ X_k; nothing more is used. Let E be the set of products of
normalised extreme effects, o = (1,0,0)^{⊗k}.

- With radius √t the polar polygon is a rotated copy of the original with the same radius; so Theorem 3
  holds for the maximal product of the dual cones with the same C_*.
- For e ∈ E, ⟨gᵀe, p⟩ = ⟨e, gp⟩ ≥ 0 for p ∈ P_k, so gᵀe lies in the unnormalised dual maximal product.
  Its mass s_e = ⟨o, gᵀe⟩ is positive (mass zero would force gᵀe = 0). Hence ‖gᵀe‖² ≤ C_* s_e².
- Every e has ‖e‖² = C_*, so C_* = ⟨gᵀe, g⁻¹e⟩ ≤ √C_* s_e ‖g⁻¹e‖, i.e. ‖g⁻¹e‖² ≥ C_* s_e⁻².
- Locally both uniform distributions on vertices and on extreme effects have mean (1,0,0) and second
  moment diag(1, t/2, t/2); these tensorise. So E_P‖g⁻¹p‖² = E_E‖g⁻¹e‖², and E_E s_e = ⟨go, o⟩ = 1.

Therefore C_* ≥ E_P‖g⁻¹p‖² = E_E‖g⁻¹e‖² ≥ C_* E_E s_e⁻² ≥ C_* (E_E s_e)⁻² = C_*. Equality holds
throughout, so every g⁻¹p attains the bound and lies in P_k by Theorem 3; finiteness gives g⁻¹P_k = P_k,
and §4 concludes. ∎

## 6. Negative control

For two triangles the vertices form an orthogonal basis; applying a reflection of the second triangle only
to the component along one vertex of the first is a reversible linear map of X_2 that is not of local
form (`Triangle.negative_control`).
