import Rigidity

/-! R42. Izjavi iz 5455860. Definicije so dobesedno prenesene v R42Defs. -/
namespace R42

variable {k : ℕ}

theorem euclidean_bound (n : Site k → ℕ) (hn : ∀ i, 4 ≤ n i)
    (x : Tensor k) (hx : x ∈ X n) :
    sqEuclidean x ≤ radiusSq n ∧ (sqEuclidean x = radiusSq n ↔ x ∈ P n) := by
  have H := (homogeneous hn (state_good hn hx)).2
  rw [show mass x = 1 from hx.1, one_pow, mul_one] at H
  refine ⟨H, equal_pure hn (state_good hn hx) hx.1, ?_⟩
  rintro ⟨j,rfl⟩
  rw [← net_zero n j]
  exact Q_net hn _ j

#print axioms euclidean_bound

theorem reversible_local (n : Site k → ℕ) (hn : ∀ i, 4 ≤ n i)
    (K : Set (Tensor k)) (hP : P n ⊆ K) (hX : K ⊆ X n)
    (g : Tensor k ≃ₗ[ℝ] Tensor k) (hg : g '' K = K) :
    hasLocalForm n g := by
  apply local_of_inverse hn g
  apply inverse_pure hn g
  · intro p
    apply hX
    exact hg ▸ (show g (pureTensor n p) ∈ g '' K from ⟨_,hP ⟨p,rfl⟩,rfl⟩)
  · intro p
    have H : pureTensor n p ∈ g '' K := by rw [hg]; exact hP ⟨p,rfl⟩
    obtain ⟨x,hx,he⟩ := H
    rw [← he,g.symm_apply_apply]
    exact hX hx

#print axioms reversible_local

end R42
