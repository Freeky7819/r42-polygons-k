import R42Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.GeomSum

/-! L0. Momenti poljubno zasukane mreže. -/
noncomputable section
namespace R42

open Real Finset

variable {n : ℕ}

def θ (φ : ℝ) (j : Fin n) := φ + angle n j.val

lemma harmonic (φ : ℝ) (m : ℕ) (hm : 0 < m) (hmn : m < n) :
    (∑ j : Fin n, cos (m * θ φ j)) = 0 ∧ (∑ j : Fin n, sin (m * θ φ j)) = 0 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast hm.trans hmn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let d := 2 * π * m / n
  have hd : 0 < d := by unfold d; positivity
  have hd' : d < 2 * π := (div_lt_iff₀ hn).2 (by gcongr)
  let z := Complex.exp (d * Complex.I)
  have hz : z ≠ 1 := by
    intro h
    have H := congrArg Complex.re h
    rw [show z = _ from rfl, Complex.exp_ofReal_mul_I_re, Complex.one_re] at H
    exact hd.ne' ((cos_eq_one_iff_of_lt_of_lt (by linarith) hd').mp H)
  have hp : z ^ n = 1 := by
    unfold z
    rw [← Complex.exp_nat_mul, ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      show (n : ℝ) * d = m * (2 * π) by unfold d; field_simp; ring]
    push_cast
    rw [mul_assoc, Complex.exp_nat_mul_two_pi_mul_I]
  have hs : (∑ j : Fin n, z ^ j.val) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => z ^ j)]
    exact (mul_eq_zero.mp ((geom_sum_mul z n).trans (sub_eq_zero.mpr hp))).resolve_right
      (sub_ne_zero.mpr hz)
  have H : (∑ j : Fin n, Complex.exp (↑(m * θ φ j : ℝ) * Complex.I)) = 0 := by
    rw [← mul_zero (Complex.exp (↑((m : ℝ) * φ) * Complex.I)), ← hs, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold z θ angle d
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    push_cast
    ring_nf
  constructor
  · simpa only [Complex.re_sum, Complex.exp_ofReal_mul_I_re, Complex.zero_re] using congrArg Complex.re H
  · simpa only [Complex.im_sum, Complex.exp_ofReal_mul_I_im, Complex.zero_im] using congrArg Complex.im H

def aff (a b c t : ℝ) := a + b * cos t + c * sin t

lemma sum_aff (hn : 4 ≤ n) (φ a b c : ℝ) :
    (∑ j : Fin n, aff a b c (θ φ j)) = n * a := by
  have h := harmonic (n := n) φ 1 (by decide) (by omega)
  simp only [Nat.cast_one, one_mul] at h
  simp [aff, sum_add_distrib, ← mul_sum, h.1, h.2]

set_option maxHeartbeats 800000 in
lemma moments (hn : 4 ≤ n) (φ a b c u v w : ℝ) :
    (∑ j : Fin n, aff a b c (θ φ j) ^ 2 * aff u v w (θ φ j)) =
      n * (u * (a^2 + (b^2+c^2)/2) + a * (b*v+c*w)) := by
  have h₁ := harmonic (n := n) φ 1 (by decide) (by omega)
  have h₂ := harmonic (n := n) φ 2 (by decide) (by omega)
  have h₃ := harmonic (n := n) φ 3 (by decide) (by omega)
  norm_num only [Nat.cast_ofNat, Nat.cast_one, one_mul] at h₁ h₂ h₃
  have e (t : ℝ) : aff a b c t ^ 2 * aff u v w t =
      u * (a^2 + (b^2+c^2)/2) + a * (b*v+c*w)
      + (2*a*b*u+a^2*v+(3*b^2*v+2*b*c*w+c^2*v)/4) * cos t
      + (2*a*c*u+a^2*w+(3*c^2*w+2*b*c*v+b^2*w)/4) * sin t
      + ((b^2-c^2)*u/2+a*b*v-a*c*w) * cos (2*t)
      + (b*c*u+a*b*w+a*c*v) * sin (2*t)
      + ((b^2*v-2*b*c*w-c^2*v)/4) * cos (3*t)
      + ((b^2*w+2*b*c*v-c^2*w)/4) * sin (3*t) := by
    unfold aff
    rw [cos_two_mul, sin_two_mul, cos_three_mul, sin_three_mul]
    linear_combination (c^2*u + 2*a*c*w + (2*b*c*w+c^2*v)*cos t +
      (2*b*c*v+b^2*w)*sin t) * sin_sq_add_cos_sq t
  simp only [e, sum_add_distrib, ← mul_sum, h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2,
    mul_zero, add_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end R42
