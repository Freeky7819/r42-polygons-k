import Bound

/-! L3. V primeru enakosti je vsaka rezina večkratnik prve. -/
noncomputable section
namespace R42

open Real Finset

variable {ι : Type} [Fintype ι] {k : ℕ}

lemma Q_sub (Y U : ι → ℝ) (x : ℝ) :
    Q (fun i => U i - x * Y i) = Q U - 2*x*D Y U + x^2*Q Y := by
  unfold Q D
  rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

lemma Q_zero {Z : ι → ℝ} (h : Q Z = 0) : ∀ i, Z i = 0 := by
  intro i
  exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h i (mem_univ i))

lemma detach {m : ℕ} (hm : 4 ≤ m) (t : ℝ) (Y U V : ι → ℝ) (x y R : ℝ)
    (hR : 0 < R) (hy : Q Y = R)
    (hs : ∀ j : Fin m, 0 ≤ aff 1 x y (θ t j))
    (hh : ∀ j : Fin m, Q (line Y U V (θ t j)) ≤ R * aff 1 x y (θ t j)^2) :
    (∀ i, U i = x * Y i) ∧ (∀ i, V i = y * Y i) ∧ Q U + Q V = R * (x^2+y^2) := by
  have H (j : Fin m) : 0 ≤ aff 0 (R*x-D Y U) (R*y-D Y V) (θ t j) := by
    have H := D_le (Y := Y) (Z := line Y U V (θ t j)) (sqrt_nonneg R)
      (mul_nonneg (sqrt_nonneg R) (hs j)) (by rw [sq_sqrt hR.le]; exact hy.le)
      (by rw [mul_pow,sq_sqrt hR.le]; exact hh j)
    rw [D_line, hy, ← mul_assoc, mul_self_sqrt hR.le] at H
    unfold aff at *
    linarith
  have he := (polygon hm t _ _ _ _ (sqrt_nonneg _) (sq_sqrt (by positivity)).symm H).1
  rw [mul_zero] at he
  have hz := (sqrt_le_iff.mp he).2
  have hu : D Y U = R*x := by nlinarith [sq_nonneg (R*y-D Y V)]
  have hv : D Y V = R*y := by nlinarith [sq_nonneg (R*x-D Y U)]
  have hb : Q U + Q V ≤ R*(x^2+y^2) := by
    have hw := weighted hm t Y U V (√R*1) (√R*x) (√R*y) 1 0 0 (fun j => by
      rw [show aff (√R*1) (√R*x) (√R*y) (θ t j) = √R * aff 1 x y (θ t j) by unfold aff; ring,
        mul_pow,sq_sqrt hR.le]
      exact hh j) (by simp [aff])
    simp only [mul_pow,sq_sqrt hR.le,hy] at hw
    linarith
  have h₁ := Q_nn (fun i => U i - x * Y i)
  have h₂ := Q_nn (fun i => V i - y * Y i)
  rw [Q_sub,hu,hy] at h₁
  rw [Q_sub,hv,hy] at h₂
  refine ⟨fun i => sub_eq_zero.mp (Q_zero (Z := fun i => U i - x * Y i) ?_ i),
    fun i => sub_eq_zero.mp (Q_zero (Z := fun i => V i - y * Y i) ?_ i), by linarith⟩
  · rw [Q_sub,hu,hy]; linarith
  · rw [Q_sub,hv,hy]; linarith

lemma equal_pure {n : Site k → ℕ} (hn : ∀ i, 4 ≤ n i) {x : Tensor k}
    (h : Good shift n x) (hm : mass x = 1) (he : Q x = radiusSq n) : x ∈ P n := by
  induction k with
  | zero =>
    refine ⟨fun i => Fin.elim0 i, ?_⟩
    funext a
    rw [show a = (fun _ => 0) from Subsingleton.elim _ _]
    simpa [pureTensor,mass] using hm.symm
  | succ k ih =>
    let m := n 0
    let Y := sl x 0
    let U := col x m 1
    let V := col x m 2
    let R := radiusSq (rest n)
    have hn' : ∀ i, 4 ≤ rest n i := fun i => hn i.succ
    have hR : 0 < R := Rpos hn'
    have hY : mass Y = 1 := (mass_sl x).trans hm
    have hy : Q Y = R := by
      have H := (cut_bound hn h (fun _ h' => homogeneous hn' h')).2 (by simp [he,hm])
      simpa [hm] using H
    obtain ⟨l,hl⟩ := ih hn' (good_sl (hn 0) h) hY hy
    have hc (j : Fin m) : 0 ≤ aff 1 (mass U) (mass V) (θ (shift m) j) ∧
        Q (line Y U V (θ (shift m) j)) ≤ R * aff 1 (mass U) (mass V) (θ (shift m) j)^2 := by
      rw [← hY]
      exact homogeneous hn' (good_cond h j)
    obtain ⟨hu,hv,he'⟩ := detach (hn 0) (shift m) Y U V (mass U) (mass V) R hR hy
      (fun j => (hc j).1) (fun j => (hc j).2)
    have hs : mass U ^ 2 + mass V ^ 2 = secant m ^ 2 := by
      apply mul_left_cancel₀ hR.ne'
      have H : secant m * Q x = secant m * Q Y + Q U + Q V := Q_split x (hn 0)
      rw [he,rad_succ,hy] at H
      change secant m * ((1+secant m)*R) = _ at H
      linarith
    obtain ⟨j,h₁,h₂⟩ := (polygon (hn 0) (shift m) 1 (mass U) (mass V) (secant m)
      (sec_pos (hn 0)).le hs (fun j => (hc j).1)).2 (mul_one _).symm
    have e : θ (shift m) j - π - π/m = angle m j.val := by unfold θ shift; ring
    rw [e, ← rad_sq (hn 0)] at h₁ h₂
    have eq (a : Axis) (b : Index k) : sl x a b = vertex m j a * Y b := by
      fin_cases a
      · simp [vertex,Y]
      · apply mul_left_cancel₀ (rad_pos (hn 0)).ne'
        change U b = _
        rw [hu,h₁]
        simp [vertex,rad]
        ring
      · apply mul_left_cancel₀ (rad_pos (hn 0)).ne'
        change V b = _
        rw [hv,h₂]
        simp [vertex,rad]
        ring
    refine ⟨Fin.cons j l, ?_⟩
    funext a
    have E := eq (a 0) (Fin.tail a)
    change pureTensor (rest n) l = Y at hl
    unfold sl at E
    rw [Fin.cons_self_tail, ← hl] at E
    unfold pureTensor
    rw [Fin.prod_univ_succ]
    simpa [pureTensor,Fin.tail,rest,m] using E.symm


lemma dual_effect {n : ℕ} (hn : 4 ≤ n) (j : Fin n) : isEffect n (grid shift n j) := by
  intro i
  have hn' : 0 < (n : ℝ) := by positivity
  have hj : (j.val : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have hi : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  let d := π/n + angle n j.val - angle n i.val
  have gap (z : ℝ) (hz : π/n ≤ z) (hz' : z ≤ 2*π-π/n) : cos z ≤ cos (π/n) := by
    rcases le_total z π with H|H
    · exact cos_le_cos_of_nonneg_of_le_pi (half_angle hn).1.le H hz
    · rw [← cos_two_pi_sub z]
      exact cos_le_cos_of_nonneg_of_le_pi (half_angle hn).1.le (by linarith) (by linarith)
  have hc : cos d ≤ cos (π/n) := by
    rcases le_or_gt i.val j.val with h|h
    · have h' : (i.val : ℝ) ≤ j.val := by exact_mod_cast h
      apply gap <;> unfold d angle <;> field_simp <;> apply (div_le_div_iff_of_pos_right hn').mpr <;>
        nlinarith [pi_pos,mul_nonneg pi_pos.le (Nat.cast_nonneg (α := ℝ) i.val)]
    · have h' : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast h
      rw [← cos_add_two_pi d]
      apply gap <;> unfold d angle <;> field_simp <;> apply (div_le_div_iff_of_pos_right hn').mpr <;>
        nlinarith [pi_pos,mul_nonneg pi_pos.le (Nat.cast_nonneg (α := ℝ) j.val)]
  have he := cos_sub (θ (shift n) j) (angle n i.val)
  rw [show θ (shift n) j - angle n i.val = d + π by unfold θ shift d; ring, cos_add_pi] at he
  rw [Fin.sum_univ_three]
  simp [grid,vertex,← show rad n = √(secant n) from rfl]
  have H := mul_le_mul_of_nonneg_left hc (sec_pos hn).le
  rw [sec_cos hn,← rad_sq hn] at H
  linear_combination H + rad n ^ 2 * he

lemma state_good {n : Site k → ℕ} (hn : ∀ i, 4 ≤ n i) {x : Tensor k} (hx : x ∈ X n) :
    Good shift n x := fun j => hx.2 _ (fun i => dual_effect (hn i) (j i))

end R42
