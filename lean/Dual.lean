import Local

/-! L6. Prvi in drugi moment sta neodvisna od zasuka mreže. -/
noncomputable section
namespace R42

open Real Finset

variable {k m : ℕ} {n : Site k → ℕ}

lemma grid_linear (φ : ℕ → ℝ) (z : LocalVec) (j : Fin m) :
    D (grid φ m j) z = aff (z 0) (rad m * z 1) (rad m * z 2) (θ (φ m) j) := by
  simp [D,Fin.sum_univ_three,grid,aff]
  ring

lemma grid_second (hm : 4 ≤ m) (φ ψ : ℕ → ℝ) (z : LocalVec) :
    ∑ j : Fin m, D (grid φ m j) z ^ 2 = ∑ j : Fin m, D (grid ψ m j) z ^ 2 := by
  simp only [grid_linear,sum_aff_sq hm]

lemma grid_cross (hm : 4 ≤ m) (φ ψ : ℕ → ℝ) (a b : Axis) :
    ∑ j : Fin m, grid φ m j a * grid φ m j b = ∑ j : Fin m, grid ψ m j a * grid ψ m j b := by
  have H := grid_second hm φ ψ (unitVec a + unitVec b)
  have A := grid_second hm φ ψ (unitVec a)
  have B := grid_second hm φ ψ (unitVec b)
  have e (x : LocalVec) (i : Axis) : D x (unitVec i) = x i := by simp [D,unitVec]
  have e' (x : LocalVec) : D x (unitVec a + unitVec b) =
      D x (unitVec a) + D x (unitVec b) := by simp [D,mul_add,sum_add_distrib]
  simp only [e',e,add_sq, mul_assoc,sum_add_distrib,← mul_sum] at H A B
  linarith

lemma net_cross (hn : ∀ i, 4 ≤ n i) (φ ψ : ℕ → ℝ) (a b : Index k) :
    ∑ j : Words n, net φ n j a * net φ n j b =
    ∑ j : Words n, net ψ n j a * net ψ n j b := by
  have e (t : ℕ → ℝ) : ∑ j : Words n, net t n j a * net t n j b =
      ∏ i, ∑ u, grid t (n i) u (a i) * grid t (n i) u (b i) := by
    rw [Fintype.prod_sum]
    simp only [net,prod_mul_distrib]
  rw [e,e]
  exact prod_congr rfl fun i _ => grid_cross (hn i) φ ψ _ _

lemma net_first (hn : ∀ i, 4 ≤ n i) (φ : ℕ → ℝ) :
    ∑ j : Words n, net φ n j =
      (Fintype.card (Words n) : ℝ) • unitVec (fun _ : Site k => (0 : Axis)) := by
  have H (i : Site k) (a : Axis) : (∑ j, grid φ (n i) j a) = n i * unitVec (0 : Axis) a := by
    have e := sum_aff (hn i) (φ (n i)) (unitVec a 0) (rad (n i) * unitVec a 1) (rad (n i) * unitVec a 2)
    simp_rw [← grid_linear φ (unitVec a)] at e
    simpa [D,unitVec,eq_comm] using e
  funext a
  rw [sum_apply]
  unfold net
  rw [← Fintype.prod_sum (fun i j => grid φ (n i) j (a i))]
  simp only [H,prod_mul_distrib,Pi.smul_apply,smul_eq_mul,Words,Fintype.card_pi,Fintype.card_fin,Nat.cast_prod]
  congr 1
  by_cases h : (fun _ : Site k => (0 : Axis)) = a
  · subst a; simp [unitVec]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rw [prod_eq_zero (mem_univ i) (by simp [unitVec,hi])]
  simp [unitVec,h]

lemma net_square (hn : ∀ i, 4 ≤ n i) (φ ψ : ℕ → ℝ) (F : Tensor k →ₗ[ℝ] ℝ) :
    ∑ j : Words n, F (net φ n j)^2 = ∑ j : Words n, F (net ψ n j)^2 := by
  have e (t : ℕ → ℝ) : ∑ j : Words n, F (net t n j)^2 =
      ∑ a, ∑ b, (∑ j : Words n, net t n j a * net t n j b) * (coeff F a * coeff F b) := by
    simp_rw [← coeff_D F, D, sq]
    simp only [sum_mul,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun j _ => by ring
  rw [e,e]
  simp_rw [net_cross hn φ ψ]

theorem same_second (hn : ∀ i, 4 ≤ n i) (φ ψ : ℕ → ℝ) (g : Tensor k ≃ₗ[ℝ] Tensor k) :
    (∑ j : Words n, Q (g (net φ n j))) = ∑ j : Words n, Q (g (net ψ n j)) := by
  unfold Q
  rw [sum_comm,sum_comm (s := univ) (t := univ) (f := fun (j : Words n) a => g (net ψ n j) a ^ 2)]
  exact sum_congr rfl fun a _ => net_square hn φ ψ ((LinearMap.proj a).comp g.toLinearMap)

end R42
