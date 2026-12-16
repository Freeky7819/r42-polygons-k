import Moments

/-! Lokalna geometrija in primer enakosti za presečišče polravnin. -/
noncomputable section
namespace R42

open Real Finset

variable {n : ℕ}

def shift (n : ℕ) := π + π / n
def rad (n : ℕ) := √(secant n)

lemma half_angle (hn : 4 ≤ n) : 0 < π / n ∧ π / n < π / 3 := by
  have h : (3 : ℝ) < n := by exact_mod_cast (show 3 < n by omega)
  exact ⟨by positivity, div_lt_div_of_pos_left pi_pos (by norm_num) h⟩

lemma sec_range (hn : 4 ≤ n) : 1 < secant n ∧ secant n < 2 := by
  obtain ⟨hp, hl⟩ := half_angle hn
  have h₁ := cos_lt_cos_of_nonneg_of_le_pi hp.le (by linarith [pi_pos]) hl
  rw [cos_pi_div_three] at h₁
  have h₂ := cos_lt_cos_of_nonneg_of_le_pi (by norm_num) (by linarith [pi_pos]) hp
  rw [cos_zero] at h₂
  unfold secant
  have hc : 0 < cos (π / n) := by linarith
  exact ⟨(one_lt_inv₀ hc).2 h₂, (inv_lt_iff_one_lt_mul₀ hc).2 (by linarith)⟩

lemma sec_pos (hn : 4 ≤ n) : 0 < secant n := lt_trans zero_lt_one (sec_range hn).1
lemma rad_pos (hn : 4 ≤ n) : 0 < rad n := sqrt_pos.2 (sec_pos hn)
lemma rad_sq (hn : 4 ≤ n) : rad n ^ 2 = secant n := sq_sqrt (sec_pos hn).le
lemma sec_cos (hn : 4 ≤ n) : secant n * cos (π / n) = 1 := by
  have h : cos (π / n) ≠ 0 := by
    intro he
    have := sec_pos hn
    simp [secant, he] at this
  exact inv_mul_cancel₀ h

lemma polar_coords {x y q : ℝ} (hq : 0 ≤ q) (he : x^2+y^2 = q^2) :
    ∃ t : ℝ, x = q * cos t ∧ y = q * sin t := by
  rcases hq.eq_or_lt with h|h
  · subst q
    exact ⟨0, by nlinarith [sq_nonneg y], by nlinarith [sq_nonneg x]⟩
  let t := arccos (x / q)
  have hc : x = q * cos t := by
    unfold t
    rw [cos_arccos ((le_div_iff₀ h).2 (by nlinarith [sq_nonneg y]))
      ((div_le_iff₀ h).2 (by nlinarith [sq_nonneg y]))]
    field_simp
  have hs : y^2 = (q * sin t)^2 := by
    rw [hc] at he
    linear_combination he - q^2 * cos_sq_add_sin_sq t
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hs with e|e
  · exact ⟨t,hc,e⟩
  · exact ⟨-t, by simpa using hc, by simpa using e⟩

lemma nearest (hn : 4 ≤ n) (φ t : ℝ) :
    ∃ (j : Fin n) (d : ℝ), -(π/n) ≤ d ∧ d < π/n ∧
      cos t = cos (θ φ j - π + d) ∧ sin t = sin (θ φ j - π + d) := by
  have hp := (half_angle hn).1
  have hn' : 0 < (n : ℤ) := by omega
  have hn'' : 0 < (n : ℝ) := by positivity
  let u := (t-φ+π+π/n) / (2*(π/n))
  let m := ⌊u⌋
  let l := m / (n : ℤ)
  let j : Fin n := ⟨(m % (n : ℤ)).toNat, by
    have := Int.emod_lt_of_pos m hn'
    omega⟩
  have hj : (j.val : ℝ) + n * (l : ℝ) = m := by
    have H : (j.val : ℤ) + (n : ℤ) * l = m := by
      unfold j l
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hn'.ne')]
      exact Int.emod_add_ediv m n
    exact_mod_cast H
  let d := t - φ + π - m * (2*(π/n))
  have hd : t = θ φ j - π + d + (l : ℝ) * (2 * π) := by
    unfold θ angle d
    rw [← hj]
    field_simp
    ring
  refine ⟨j,d,?_,?_,by rw [hd, cos_add_int_mul_two_pi], by rw [hd, sin_add_int_mul_two_pi]⟩
  · have h := (le_div_iff₀ (by positivity : 0 < 2*(π/n))).mp (show (m : ℝ) ≤ u from Int.floor_le u)
    unfold d
    linarith
  · have h := (div_lt_iff₀ (by positivity : 0 < 2*(π/n))).mp (show u < (m : ℝ)+1 from Int.lt_floor_add_one u)
    unfold d
    linarith

theorem polygon (hn : 4 ≤ n) (φ M x y q : ℝ) (hq : 0 ≤ q) (hs : x^2+y^2 = q^2)
    (h : ∀ j : Fin n, 0 ≤ aff M x y (θ φ j)) :
    q ≤ secant n * M ∧ (q = secant n * M → ∃ j : Fin n,
      x = q * cos (θ φ j - π - π/n) ∧ y = q * sin (θ φ j - π - π/n)) := by
  obtain ⟨t,hx,hy⟩ := polar_coords hq hs
  obtain ⟨j,d,h₁,h₂,hc,hs'⟩ := nearest hn φ t
  rw [hc] at hx
  rw [hs'] at hy
  have H := h j
  have e : aff M x y (θ φ j) = M - q * cos d := by
    have he := cos_sub (θ φ j - π + d) (θ φ j)
    rw [show θ φ j - π + d - θ φ j = d - π by ring, cos_sub_pi] at he
    unfold aff
    rw [hx,hy]
    linear_combination -q * he
  rw [e] at H
  have hp : π / n ≤ π := by linarith [(half_angle hn).2,pi_pos]
  have hl := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg d) hp (abs_le.mpr ⟨h₁,h₂.le⟩)
  rw [cos_abs] at hl
  have hd : q * cos (π/n) ≤ M := by nlinarith
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hd (sec_pos hn).le,
      congrArg (fun z => q*z) (sec_cos hn)]
  intro he
  refine ⟨j,?_⟩
  rcases hq.eq_or_lt with hq|hq
  · simp [hx,hy,← hq]
  have he' : q * cos (π/n) = M := by rw [he, mul_right_comm, sec_cos hn, one_mul]
  have de : d = -(π/n) := by
    by_contra hne
    have hlt := cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg d) hp
      (abs_lt.mpr ⟨lt_of_le_of_ne h₁ (Ne.symm hne),h₂⟩)
    rw [cos_abs] at hlt
    nlinarith
  rw [de, ← sub_eq_add_neg] at hx hy
  exact ⟨hx,hy⟩

end R42
