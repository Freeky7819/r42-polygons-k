import Rays

/-! L7. Cauchy–Schwarz in Jensenova podporna premica za s ↦ s⁻². -/
noncomputable section
namespace R42

open Real Finset

variable {k : ℕ} {n : Site k → ℕ}

lemma tangent_bound {R s y : ℝ} (hR : 0 < R) (hs : 0 ≤ s)
    (h : R^2 ≤ R*s^2*y) : 0 < s ∧ R*(3-2*s) ≤ y := by
  have H : R ≤ s^2*y := le_of_mul_le_mul_left (by nlinarith) hR
  have hp : 0 < s := hs.lt_of_ne (by intro he; rw [← he] at H; linarith)
  refine ⟨hp,le_of_mul_le_mul_left ?_ (sq_pos_of_pos hp)⟩
  have ht : s^2*(3-2*s) ≤ 1 := by
    nlinarith [mul_nonneg (sq_nonneg (s-1)) (by linarith : 0 ≤ 2*s+1)]
  linarith [mul_le_mul_of_nonneg_left ht hR.le]

def pull (g : Tensor k ≃ₗ[ℝ] Tensor k) (e : Tensor k) :=
  coeff ((pair e).comp g.toLinearMap)

lemma pull_D (g : Tensor k ≃ₗ[ℝ] Tensor k) (e x : Tensor k) :
    D x (pull g e) = D (g x) e := coeff_D _ _

lemma pull_bound (hn : ∀ i, 4 ≤ n i) (g : Tensor k ≃ₗ[ℝ] Tensor k)
    (hg : ∀ p : Words n, g (pureTensor n p) ∈ X n) (j : Words n) :
    0 < mass (pull g (net shift n j)) ∧
    radiusSq n * (3 - 2*mass (pull g (net shift n j))) ≤ Q (g.symm (net shift n j)) := by
  let e := net shift n j
  have H : Good (fun _ => 0) n (pull g e) := by
    intro p
    rw [net_zero,D_comm,pull_D]
    exact state_good hn (hg p) j
  obtain ⟨hs,hq⟩ := homogeneous hn H
  have cs : D (g.symm e) (pull g e) ^ 2 ≤ Q (g.symm e) * Q (pull g e) :=
    sum_mul_sq_le_sq_mul_sq _ _ _
  rw [pull_D,g.apply_symm_apply, show D e e = radiusSq n by
    simpa [D,Q,sq,e] using Q_net hn shift j] at cs
  apply tangent_bound (Rpos hn) hs
  rw [mul_comm _ (Q _)]
  exact cs.trans (mul_le_mul_of_nonneg_left hq (Q_nn _))

lemma pull_mean (hn : ∀ i, 4 ≤ n i) (g : Tensor k ≃ₗ[ℝ] Tensor k)
    (hg : ∀ p : Words n, g (pureTensor n p) ∈ X n) :
    ∑ j : Words n, mass (pull g (net shift n j)) = Fintype.card (Words n) := by
  let o : Tensor k := unitVec (fun _ => 0)
  have he (x : Tensor k) : D x o = mass x := by simp [D,o,unitVec,mass]
  have hm : mass (g o) = 1 := by
    have H := span_pure hn ((pair o).comp g.toLinearMap) (pair o) (fun p => by
      change D (g (pureTensor n p)) o = D (pureTensor n p) o
      rw [he,he,show mass (g (pureTensor n p)) = 1 from (hg p).1]
      simp [mass,pureTensor,vertex]) o
    change D (g o) o = D o o at H
    rw [he,he] at H
    simpa [mass,o,unitVec] using H
  have e (z : Tensor k) : mass (pull g z) = pair (g o) z := D_comm _ _
  simp_rw [e,← map_sum,net_first hn,map_smul,smul_eq_mul]
  change _ * D o (g o) = _
  rw [D_comm,he,hm,mul_one]

theorem inverse_pure (hn : ∀ i, 4 ≤ n i) (g : Tensor k ≃ₗ[ℝ] Tensor k)
    (hg : ∀ p : Words n, g (pureTensor n p) ∈ X n)
    (hi : ∀ p : Words n, g.symm (pureTensor n p) ∈ X n) :
    ∀ p : Words n, g.symm (pureTensor n p) ∈ P n := by
  have hu (p : Words n) : Q (g.symm (pureTensor n p)) ≤ radiusSq n := by
    have H := (homogeneous hn (state_good hn (hi p))).2
    simpa [show mass (g.symm (pureTensor n p)) = 1 from (hi p).1] using H
  have he : ∑ p : Words n, Q (g.symm (pureTensor n p)) = ∑ _p : Words n, radiusSq n := by
    apply le_antisymm (sum_le_sum (fun p _ => hu p))
    have H := same_second hn shift (fun _ => 0) g.symm
    simp_rw [net_zero] at H
    rw [← H]
    apply le_trans _ (sum_le_sum (fun j _ => (pull_bound hn g hg j).2))
    rw [← mul_sum,sum_sub_distrib,← mul_sum,pull_mean hn g hg]
    simp only [sum_const,card_univ,nsmul_eq_mul]
    exact le_of_eq (by ring)
  intro p
  exact equal_pure hn (state_good hn (hi p)) (hi p).1
    ((sum_eq_sum_iff_of_le (fun p _ => hu p)).mp he p (mem_univ _))

end R42
