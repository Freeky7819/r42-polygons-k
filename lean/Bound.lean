import Slices

/-! L2. Homogena indukcija. Velja za poljubne začetne kote testov. -/
noncomputable section
namespace R42

open Real Finset

variable {k : ℕ} {φ : ℕ → ℝ}

lemma scaled_step {ι : Type} [Fintype ι] {m : ℕ} (hm : 4 ≤ m) (t : ℝ)
    (Y U V : ι → ℝ) (M x y R : ℝ) (hR : 0 < R)
    (hy : Q Y ≤ R*M^2)
    (hs : ∀ j : Fin m, 0 ≤ aff M x y (θ t j))
    (hh : ∀ j : Fin m, Q (line Y U V (θ t j)) ≤ R * aff M x y (θ t j)^2) :
    secant m * Q Y + Q U + Q V ≤ secant m * ((1+secant m)*R*M^2) ∧
    (secant m * Q Y + Q U + Q V = secant m * ((1+secant m)*R*M^2) → Q Y = R*M^2) := by
  have e (z : ℝ) : aff (√R*M) (√R*x) (√R*y) z = √R * aff M x y z := by unfold aff; ring
  have H := step_bound hm t Y U V (√R*M) (√R*x) (√R*y)
    (by rw [mul_pow,sq_sqrt hR.le]; exact hy)
    (fun j => by rw [e]; exact mul_nonneg (sqrt_nonneg _) (hs j))
    (fun j => by rw [e,mul_pow,sq_sqrt hR.le]; exact hh j)
  rwa [mul_pow, sq_sqrt hR.le, ← mul_assoc (1 + secant m) R] at H

lemma rad_succ (n : Site (k+1) → ℕ) :
    radiusSq n = (1 + secant (n 0)) * radiusSq (rest n) := by
  unfold radiusSq
  rw [Fin.prod_univ_succ]
  rfl

def Bounded (n : Site k → ℕ) (x : Tensor k) :=
  0 ≤ mass x ∧ Q x ≤ radiusSq n * mass x ^ 2

lemma cut_bound {n : Site (k+1) → ℕ} (hn : ∀ i, 4 ≤ n i) {x : Tensor (k+1)}
    (h : Good φ n x) (ih : ∀ y, Good φ (rest n) y → Bounded (rest n) y) :
    Bounded n x ∧ (Q x = radiusSq n * mass x ^ 2 →
      Q (sl x 0) = radiusSq (rest n) * mass x ^ 2) := by
  have H := ih _ (good_sl (hn 0) h)
  unfold Bounded at H
  rw [mass_sl] at H
  have hs (j : Fin (n 0)) := ih _ (good_cond h j)
  have he := scaled_step (hn 0) (φ (n 0)) (sl x 0) (col x (n 0) 1) (col x (n 0) 2)
    (mass (sl x 0)) (mass (col x (n 0) 1)) (mass (col x (n 0) 2)) _
    (Rpos (n := rest n) fun i => hn i.succ)
    (by rw [mass_sl]; exact H.2) (fun j => (hs j).1) (fun j => (hs j).2)
  rw [← Q_split x (hn 0), mass_sl, ← rad_succ] at he
  exact ⟨⟨H.1, le_of_mul_le_mul_left he.1 (sec_pos (hn 0))⟩,
    fun hq => he.2 (by rw [hq])⟩

theorem homogeneous {n : Site k → ℕ} (hn : ∀ i, 4 ≤ n i) {x : Tensor k}
    (h : Good φ n x) : Bounded n x := by
  induction k with
  | zero =>
    have H := h (fun i => Fin.elim0 i)
    simp [D,net] at H
    constructor
    · convert H using 1
      unfold mass
      exact congrArg x (Subsingleton.elim _ _)
    · simp [Q,radiusSq,mass]
      exact le_of_eq (congrArg (fun i => x i ^ 2) (Subsingleton.elim _ _))
  | succ k ih => exact (cut_bound hn h (fun _ hy => ih (fun i => hn i.succ) hy)).1

end R42
