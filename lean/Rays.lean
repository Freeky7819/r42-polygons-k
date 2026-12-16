import Dual

/-! Dualni stožec. Vsak učinek je nenegativna kombinacija zasukane mreže. -/
noncomputable section
namespace R42

open Real Finset

variable {m : ℕ}

lemma previous (hm : 4 ≤ m) (j : Fin m) :
    ∃ l : Fin m, cos (θ (shift m) l) = -cos (angle m j.val - π/m) ∧
      sin (θ (shift m) l) = -sin (angle m j.val - π/m) := by
  have hp : (0 : ℝ) < m := by positivity
  by_cases h : j.val = 0
  · let l : Fin m := ⟨m-1,by omega⟩
    have e : θ (shift m) l = (angle m j.val - π/m + π) + 2*π := by
      unfold θ shift angle l
      rw [h,Nat.cast_zero,Nat.cast_sub (by omega),Nat.cast_one]
      field_simp
      ring
    exact ⟨l,by rw [e,cos_add_two_pi,cos_add_pi],by rw [e,sin_add_two_pi,sin_add_pi]⟩
  let l : Fin m := ⟨j.val-1,by omega⟩
  have e : θ (shift m) l = angle m j.val - π/m + π := by
    unfold θ shift angle l
    rw [Nat.cast_sub (by omega),Nat.cast_one]
    field_simp
    ring
  exact ⟨l,by rw [e,cos_add_pi],by rw [e,sin_add_pi]⟩

lemma sector (hm : 4 ≤ m) {d q : ℝ} (hq : 0 ≤ q)
    (hl : -(π/m) ≤ d) (hu : d < π/m) :
    ∃ A B : ℝ, -A ≤ B ∧ B ≤ A ∧ A = rad m*q*cos d ∧
      A*(rad m*cos (π/m)) = q*cos d ∧ B*(rad m*sin (π/m)) = q*sin d := by
  obtain ⟨h₁,h₂⟩ := half_angle hm
  have hr := rad_pos hm
  have hc : 0 < cos (π/m) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
  have hs := sin_pos_of_pos_of_lt_pi h₁ (by linarith [pi_pos])
  let A := q*cos d / (rad m*cos (π/m))
  let B := q*sin d / (rad m*sin (π/m))
  have ha : A*(rad m*cos (π/m)) = q*cos d := div_mul_cancel₀ _ (by positivity)
  have hb : B*(rad m*sin (π/m)) = q*sin d := div_mul_cancel₀ _ (by positivity)
  refine ⟨A,B,?_,?_,?_,ha,hb⟩
  · have H := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ π/m+d by linarith) (by linarith [pi_pos])
    rw [sin_add] at H
    unfold A B
    rw [← neg_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_nonneg (mul_nonneg hq hr.le) H]
  · have H := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ π/m-d by linarith) (by linarith [pi_pos])
    rw [sin_sub] at H
    exact (div_le_div_iff₀ (mul_pos hr hs) (mul_pos hr hc)).mpr
      (by linarith [mul_nonneg (mul_nonneg hq hr.le) H])
  · apply mul_right_cancel₀ (mul_pos hr hc).ne'
    rw [ha]
    have H := sec_cos hm
    rw [← rad_sq hm] at H
    linear_combination -q * cos d * H

lemma dual_decompose (hm : 4 ≤ m) (e : LocalVec) (he : isEffect m e) :
    ∃ (j l : Fin m) (a b c : ℝ), 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ ∀ i,
      e i = a * grid shift m j i + b * grid shift m l i + c * unitVec (0 : Axis) i := by
  let q := √(e 1 ^ 2 + e 2 ^ 2)
  have hq : 0 ≤ q := sqrt_nonneg _
  obtain ⟨t,hx,hy⟩ := polar_coords (x := e 1) (y := e 2) hq (sq_sqrt (by positivity)).symm
  obtain ⟨j,d,hd,hd',hc,hs⟩ := nearest hm 0 t
  have ht : θ 0 j - π + d = angle m j.val + d - π := by unfold θ; ring
  rw [hc,ht,cos_sub_pi,cos_add] at hx
  rw [hs,ht,sin_sub_pi,sin_add] at hy
  obtain ⟨A,B,h₁,h₂,ha,hA,hB⟩ := sector hm hq hd hd'
  have hM : A ≤ e 0 := by
    have H := he j
    rw [Fin.sum_univ_three] at H
    simp [vertex,← show rad m = √(secant m) from rfl] at H
    rw [hx,hy] at H
    rw [ha]
    linear_combination H - rad m * q * cos d * cos_sq_add_sin_sq (angle m j.val)
  obtain ⟨l,hl,hl'⟩ := previous hm j
  have ht' : θ (shift m) j = angle m j.val + π/m + π := by unfold θ shift; ring
  refine ⟨j,l,(A+B)/2,(A-B)/2,e 0-A,by linarith,by linarith,by linarith,fun i => ?_⟩
  fin_cases i
  · simp [grid,unitVec]; ring
  · simp [grid,unitVec,hl,ht',cos_add_pi,cos_sub,cos_add]
    rw [hx]
    linear_combination cos (angle m j.val) * hA - sin (angle m j.val) * hB
  · simp [grid,unitVec,hl',ht',sin_add_pi,sin_sub,sin_add]
    rw [hy]
    linear_combination sin (angle m j.val) * hA + cos (angle m j.val) * hB

theorem dual_cone (hm : 4 ≤ m) (e : LocalVec) :
    isEffect m e ↔ ∃ w : Fin m → ℝ, (∀ j, 0 ≤ w j) ∧
      ∀ a, e a = ∑ j : Fin m, w j * grid shift m j a := by
  constructor
  · intro he
    obtain ⟨j,l,a,b,c,ha,hb,hc,h⟩ := dual_decompose hm e he
    have hm' : (0 : ℝ) < m := by positivity
    refine ⟨fun i => (if i = j then a else 0) + (if i = l then b else 0) + c/m,
      fun i => by dsimp only; split_ifs <;> positivity, fun i => ?_⟩
    have H := sum_aff hm (shift m) (unitVec i 0) (rad m * unitVec i 1) (rad m * unitVec i 2)
    simp_rw [← grid_linear shift (unitVec i)] at H
    have H' : (∑ u, grid shift m u i) = m * unitVec (0 : Axis) i := by
      simpa [D,unitVec,eq_comm] using H
    simp only [add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true,← mul_sum,H']
    rw [← mul_assoc,div_mul_cancel₀ _ hm'.ne']
    exact h i
  · rintro ⟨w,hw,h⟩ j
    simp_rw [h,sum_mul,mul_assoc]
    rw [sum_comm]
    simp only [← mul_sum]
    exact sum_nonneg fun i _ => mul_nonneg (hw i) (dual_effect hm i j)


theorem dual_polygon (hm : 4 ≤ m) (e : LocalVec) :
    isEffect m e ∧ e 0 = 1 ↔ ∃ w : Fin m → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
      ∀ a, e a = ∑ j : Fin m, w j * grid shift m j a := by
  rw [dual_cone hm]
  constructor
  · rintro ⟨⟨w,hw,h⟩,he⟩
    rw [h] at he
    exact ⟨w,hw,by simpa [grid] using he,h⟩
  · rintro ⟨w,hw,hs,h⟩
    exact ⟨⟨w,hw,h⟩,by rw [h]; simpa [grid] using hs⟩

end R42
