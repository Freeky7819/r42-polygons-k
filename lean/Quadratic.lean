import Polygon

/-! L1. Razvoj ostanka v izvornih koordinatah, brez deljenja z maso. -/
noncomputable section
namespace R42

open Real Finset

variable {ι : Type} [Fintype ι] {n : ℕ}

def Q (Y : ι → ℝ) := ∑ i, Y i ^ 2
def D (Y Z : ι → ℝ) := ∑ i, Y i * Z i
def line (Y U V : ι → ℝ) (t : ℝ) := fun i => aff (Y i) (U i) (V i) t

lemma Q_nn (Y : ι → ℝ) : 0 ≤ Q Y := sum_nonneg fun _ _ => sq_nonneg _

lemma D_le {Y Z : ι → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hy : Q Y ≤ a^2) (hz : Q Z ≤ b^2) : D Y Z ≤ a*b := by
  apply (Real.sum_mul_le_sqrt_mul_sqrt univ Y Z).trans
  exact mul_le_mul (sqrt_le_iff.mpr ⟨ha,hy⟩) (sqrt_le_iff.mpr ⟨hb,hz⟩) (sqrt_nonneg _) ha

lemma D_line (Y U V : ι → ℝ) (t : ℝ) :
    D Y (line Y U V t) = aff (Q Y) (D Y U) (D Y V) t := by
  simp only [D,line,aff,Q,sq,mul_add,← mul_assoc,sum_add_distrib,← sum_mul]

lemma Q_moment (hn : 4 ≤ n) (φ : ℝ) (Y U V : ι → ℝ) (u v w : ℝ) :
    (∑ j : Fin n, Q (line Y U V (θ φ j)) * aff u v w (θ φ j)) =
      n * (u * (Q Y + (Q U + Q V)/2) + (D Y U * v + D Y V * w)) := by
  simp only [Q,D,line,sum_mul]
  rw [sum_comm]
  simp only [moments hn, div_eq_mul_inv, mul_add, add_mul, sum_add_distrib,
    ← mul_sum, ← sum_mul, ← mul_assoc]
  simp only [mul_assoc, ← mul_sum]

lemma weighted (hn : 4 ≤ n) (φ : ℝ) (Y U V : ι → ℝ) (M x y u v w : ℝ)
    (hh : ∀ j : Fin n, Q (line Y U V (θ φ j)) ≤ aff M x y (θ φ j)^2)
    (hw : ∀ j : Fin n, 0 ≤ aff u v w (θ φ j)) :
    u * (Q Y + (Q U + Q V)/2) + (D Y U * v + D Y V * w) ≤
      u * (M^2 + (x^2+y^2)/2) + M * (x*v+y*w) := by
  have hn' : 0 < (n : ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hn'
  rw [← moments hn φ, ← Q_moment hn φ]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hh j) (hw j)

lemma projection (hn : 4 ≤ n) (φ : ℝ) (Y U V : ι → ℝ) (M x y a p q : ℝ)
    (ha : 0 ≤ a) (hY : Q Y = a^2) (hdir : p^2+q^2=1)
    (hs : ∀ j : Fin n, 0 ≤ aff M x y (θ φ j))
    (hh : ∀ j : Fin n, Q (line Y U V (θ φ j)) ≤ aff M x y (θ φ j)^2) :
    (a*x + D Y U)*p + (a*y + D Y V)*q ≤ secant n * (a*M + Q Y) := by
  let X := a*x + D Y U
  let Z := a*y + D Y V
  have h (j : Fin n) : 0 ≤ aff (a*M + Q Y) X Z (θ φ j) := by
    have H := D_le (Y := fun i => -Y i) ha (hs j)
      (by simpa [Q] using hY.le) (hh j)
    have E : D (fun i => -Y i) (line Y U V (θ φ j)) = -D Y (line Y U V (θ φ j)) := by
      simp [D]
    rw [E, D_line] at H
    unfold X Z aff
    unfold aff at H
    linarith
  apply le_trans _ (polygon hn φ _ X Z _ (sqrt_nonneg _) (sq_sqrt (by positivity)).symm h).1
  apply le_sqrt_of_sq_le
  change (X*p+Z*q)^2 ≤ X^2+Z^2
  nlinarith [sq_nonneg (X*q-Z*p), congrArg (fun t => (X^2+Z^2)*t) hdir]


/-- Homogena oblika (1). Tu sta U,V stolpca t B, zato je tudi desna stran
pomnožena s t². Prostorska dolžina koeficientov mase je t c. -/
theorem frobenius (hn : 4 ≤ n) (φ : ℝ) (Y U V : ι → ℝ) (M x y a c : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hY : Q Y = a^2)
    (hc' : x^2+y^2 = (secant n * c)^2)
    (hs : ∀ j : Fin n, 0 ≤ aff M x y (θ φ j))
    (hh : ∀ j : Fin n, Q (line Y U V (θ φ j)) ≤ aff M x y (θ φ j)^2) :
    Q U + Q V ≤ 2*M^2 - (2 - secant n ^ 2) * max (a^2) (c^2) := by
  have ht := sec_pos hn
  have ht' := (sec_range hn).1
  rcases le_total c a with h|h
  · rw [max_eq_left (by gcongr)]
    have H := weighted hn φ Y U V M x y 1 0 0 hh (by simp [aff])
    linarith [show (secant n * c)^2 ≤ (secant n * a)^2 by gcongr]
  rw [max_eq_right (by gcongr)]
  obtain ⟨t,hx,hy⟩ := polar_coords (mul_nonneg ht.le hc) hc'
  have hu := cos_sq_add_sin_sq t
  have hp := projection hn φ Y U V M x y a (cos t) (sin t) ha hY hu hs hh
  have hw (j : Fin n) : 0 ≤ aff 1 (-cos t) (-sin t) (θ φ j) := by
    have H := cos_le_one (t - θ φ j)
    rw [cos_sub] at H
    unfold aff
    linarith
  have H := weighted hn φ Y U V M x y 1 (-cos t) (-sin t) hh hw
  have he : x*cos t+y*sin t = secant n*c := by
    rw [hx,hy]
    linear_combination secant n*c*hu
  have hcm := le_of_mul_le_mul_left (polygon hn φ M x y _ (mul_nonneg ht.le hc) hc' hs).1 ht
  have h₁ : (c+a) ≤ secant n * (M+a) := by nlinarith
  have h₂ : c^2-a^2 ≤ secant n*(M+a)*(c-a) := by
    nlinarith [mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr h)]
  rw [hY] at hp H
  linear_combination 2 * H + 2 * hp + 2 * h₂ + hc' - 2 * (M+a) * he

/-- Koeficient 1 − t β je strogo pozitiven. -/
lemma strict_weight (hn : 4 ≤ n) : 0 < secant n * (1 + secant n) - 2 := by
  nlinarith [(sec_range hn).1]

lemma step_bound (hn : 4 ≤ n) (φ : ℝ) (Y U V : ι → ℝ) (M x y : ℝ)
    (hy : Q Y ≤ M^2)
    (hs : ∀ j : Fin n, 0 ≤ aff M x y (θ φ j))
    (hh : ∀ j : Fin n, Q (line Y U V (θ φ j)) ≤ aff M x y (θ φ j)^2) :
    secant n * Q Y + Q U + Q V ≤ secant n * ((1+secant n)*M^2) ∧
    (secant n * Q Y + Q U + Q V = secant n * ((1+secant n)*M^2) → Q Y = M^2) := by
  have ht := sec_pos hn
  let c := √(x^2+y^2) / secant n
  have hc : x^2+y^2 = (secant n*c)^2 := by
    unfold c
    rw [mul_div_cancel₀ _ ht.ne',sq_sqrt (by positivity)]
  have he := frobenius hn φ Y U V M x y _ c (sqrt_nonneg _) (by unfold c; positivity)
    (sq_sqrt (Q_nn Y)).symm hc hs hh
  rw [sq_sqrt (Q_nn Y)] at he
  have hb : Q U + Q V ≤ 2*M^2 - (2 - secant n ^ 2) * Q Y := by
    apply he.trans
    have ht2 : secant n ^ 2 ≤ 2 := by
      have hh' : π / n ≤ π / 4 := div_le_div_of_nonneg_left pi_pos.le (by norm_num)
        (by exact_mod_cast hn)
      have hd := cos_le_cos_of_nonneg_of_le_pi (half_angle hn).1.le (by linarith [pi_pos]) hh'
      rw [cos_pi_div_four] at hd
      have hl := mul_le_mul_of_nonneg_left hd ht.le
      rw [sec_cos hn] at hl
      have h := sq_le_sq₀ (by positivity : 0 ≤ secant n * (√2/2)) zero_le_one
      have H := h.mpr hl
      rw [mul_pow,div_pow,sq_sqrt (by norm_num)] at H
      linarith
    gcongr
    · linarith
    · exact le_max_left _ _
  have gap : (secant n * (1 + secant n) - 2)*(M^2-Q Y) ≤
      secant n * ((1+secant n)*M^2) - (secant n * Q Y + Q U + Q V) := by linarith
  constructor
  · linarith [mul_nonneg (strict_weight hn).le (sub_nonneg.mpr hy)]
  · intro h
    exact hy.eq_or_lt.resolve_right fun hl => by
      linarith [mul_pos (strict_weight hn) (sub_pos.mpr hl)]

end R42
