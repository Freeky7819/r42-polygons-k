import Quadratic

/-! Mreži preskusov in razcep po prvem mestu. -/
noncomputable section
namespace R42

open Real Finset

variable {k : ℕ}

abbrev Words (n : Site k → ℕ) := (i : Site k) → Fin (n i)
def grid (φ : ℕ → ℝ) (n : ℕ) (j : Fin n) : LocalVec := fun a =>
  if a = 0 then 1 else if a = 1 then rad n * cos (θ (φ n) j) else rad n * sin (θ (φ n) j)

def net (φ : ℕ → ℝ) (n : Site k → ℕ) (j : Words n) : Tensor k :=
  fun a => ∏ i, grid φ (n i) (j i) (a i)

def Good (φ : ℕ → ℝ) (n : Site k → ℕ) (x : Tensor k) :=
  ∀ j : Words n, 0 ≤ D x (net φ n j)

def mass (x : Tensor k) := x (fun _ => 0)

lemma net_zero (n : Site k → ℕ) (j : Words n) :
    net (fun _ => 0) n j = pureTensor n j := by
  funext a
  simp [net,pureTensor,grid,θ,rad,vertex]

lemma Rpos {n : Site k → ℕ} (hn : ∀ i, 4 ≤ n i) : 0 < radiusSq n :=
  prod_pos fun i _ => add_pos zero_lt_one (sec_pos (hn i))

lemma Q_net {n : Site k → ℕ} (hn : ∀ i, 4 ≤ n i) (φ : ℕ → ℝ) (j : Words n) :
    Q (net φ n j) = radiusSq n := by
  have H (i : Site k) : (∑ a : Axis, grid φ (n i) (j i) a ^ 2) = 1 + secant (n i) := by
    rw [Fin.sum_univ_three]
    simp [grid, mul_pow,rad_sq (hn i)]
    linear_combination secant (n i) * cos_sq_add_sin_sq (θ (φ (n i)) (j i))
  unfold Q net radiusSq
  simp only [← prod_pow, ← Fintype.prod_sum (fun i a => grid φ (n i) (j i) a ^ 2), H]

def rest (n : Site (k+1) → ℕ) : Site k → ℕ := fun i => n i.succ

def sl (x : Tensor (k+1)) (a : Axis) : Tensor k := fun b => x (Fin.cons a b)
def col (x : Tensor (k+1)) (m : ℕ) (a : Axis) : Tensor k := fun b => rad m * sl x a b

def cond (x : Tensor (k+1)) (m : ℕ) := line (sl x 0) (col x m 1) (col x m 2)

lemma mass_sl (x : Tensor (k+1)) : mass (sl x 0) = mass x := by
  unfold mass sl
  congr 1
  funext i
  cases i using Fin.cases <;> simp

lemma split_sum (f : Index (k+1) → ℝ) :
    ∑ a, f a = ∑ b : Index k, ∑ i : Axis, f (Fin.cons i b) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => Axis)), Fintype.sum_prod_type, sum_comm]
  rfl

lemma Q_split (x : Tensor (k+1)) {m : ℕ} (hm : 4 ≤ m) :
    secant m * Q x = secant m * Q (sl x 0) + Q (col x m 1) + Q (col x m 2) := by
  unfold Q
  rw [split_sum]
  simp only [Fin.sum_univ_three,col,sl,mul_pow,rad_sq hm,sum_add_distrib,← mul_sum,mul_add]

variable {n : Site (k+1) → ℕ} {φ : ℕ → ℝ} {x : Tensor (k+1)}

lemma good_cond (h : Good φ n x) (j : Fin (n 0)) :
    Good φ (rest n) (cond x (n 0) (θ (φ (n 0)) j)) := by
  intro l
  let w : Words n := Fin.cons j l
  have he : D x (net φ n w) = D (cond x (n 0) (θ (φ (n 0)) j)) (net φ (rest n) l) := by
    unfold D
    rw [split_sum]
    refine sum_congr rfl fun b _ => ?_
    have e (i : Axis) : net φ n w (Fin.cons i b) =
        grid φ (n 0) j i * net φ (rest n) l b := by
      unfold net w rest
      rw [Fin.prod_univ_succ]
      simp
    rw [Fin.sum_univ_three,e,e,e]
    simp [grid,cond,line,aff,col,sl]
    ring
  exact he ▸ h w

lemma good_sl (hm : 4 ≤ n 0) (h : Good φ n x) : Good φ (rest n) (sl x 0) := by
  intro l
  have H := sum_nonneg (s := univ) (fun j _ => good_cond h j l)
  have he : ∑ j : Fin (n 0), D (cond x (n 0) (θ (φ (n 0)) j)) (net φ (rest n) l) =
      (n 0 : ℝ) * D (sl x 0) (net φ (rest n) l) := by
    unfold D cond line
    rw [sum_comm]
    simp only [← sum_mul, sum_aff hm, mul_assoc, ← mul_sum]
  rw [he] at H
  exact nonneg_of_mul_nonneg_right H (by positivity : 0 < (n 0 : ℝ))

end R42
