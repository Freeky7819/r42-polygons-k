import Dihedral

/-! Razpenjanje, ločevanje in omejitev na eno vlakno. -/
noncomputable section
namespace R42

open Real Finset

variable {k : ℕ} {n : Site k → ℕ}

def unitVec {ι : Type} [DecidableEq ι] (i : ι) : ι → ℝ := fun j => if i = j then 1 else 0
def coeff {ι : Type} [DecidableEq ι] (F : (ι → ℝ) →ₗ[ℝ] ℝ) := fun i => F (unitVec i)

lemma coeff_D {ι : Type} [Fintype ι] [DecidableEq ι] (F : (ι → ℝ) →ₗ[ℝ] ℝ) (x : ι → ℝ) :
    D x (coeff F) = F x := by
  have he : x = ∑ i, x i • unitVec i := by
    funext j
    simp [sum_apply,unitVec]
  conv => rhs; rw [he,map_sum]
  simp [D,coeff,map_smul]

lemma D_comm {ι : Type} [Fintype ι] (x y : ι → ℝ) : D x y = D y x := by
  simp [D,mul_comm]

def pair {ι : Type} [Fintype ι] (y : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun x := D x y
  map_add' x z := by simp [D,add_mul,sum_add_distrib]
  map_smul' r x := by simp [D,mul_assoc,mul_sum]

lemma span_pure (hn : ∀ i, 4 ≤ n i) (F G : Tensor k →ₗ[ℝ] ℝ)
    (h : ∀ p : Words n, F (pureTensor n p) = G (pureTensor n p)) :
    ∀ x, F x = G x := by
  let z := coeff (F-G)
  have he (p : Words n) : D z (net (fun _ => 0) n p) = 0 := by
    rw [net_zero,D_comm,coeff_D,LinearMap.sub_apply,h,sub_self]
  have h₁ := homogeneous hn (φ := fun _ => 0) (x := z) (fun p => (he p).ge)
  have h₂ := homogeneous hn (φ := fun _ => 0) (x := -z) (fun p => by
    have H := he p
    simp [D] at H ⊢
    linarith)
  have h₃ : 0 ≤ -mass z := h₂.1
  have hm := le_antisymm (neg_nonneg.mp h₃) h₁.1
  have hq := h₁.2
  rw [hm,zero_pow (by decide : 2 ≠ 0),mul_zero] at hq
  have hz := Q_zero (le_antisymm hq (Q_nn z))
  intro x
  apply sub_eq_zero.mp
  rw [← LinearMap.sub_apply,← coeff_D]
  change D x z = 0
  simp [D,hz]

def readAt (i : Site k) : Tensor k →ₗ[ℝ] LocalVec where
  toFun x a := x (fun j => if i = j then a else 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma read_pure (p : Words n) (i : Site k) :
    readAt i (pureTensor n p) = vertex (n i) (p i) := by
  funext a
  change (∏ j, vertex (n j) (p j) (if i = j then a else 0)) = _
  rw [prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj,vertex]
  · simp

lemma pure_inj (hn : ∀ i, 4 ≤ n i) : Function.Injective (pureTensor n) := by
  intro p q e
  funext i
  have H := congrArg (readAt i) e
  rw [read_pure,read_pure] at H
  by_contra h
  obtain ⟨z,hz,hz',_⟩ := chord (hn i) h h
  exact hz (H ▸ hz')

def insertAt (p : Words n) (i : Site k) : LocalVec →ₗ[ℝ] Tensor k where
  toFun v a := v (a i) * ∏ j ∈ univ.erase i, vertex (n j) (p j) (a j)
  map_add' u v := by funext a; simp [add_mul]
  map_smul' r u := by funext a; simp [mul_assoc]

lemma insert_pure (p : Words n) (i : Site k) (v : Fin (n i)) :
    insertAt p i (vertex (n i) v) = pureTensor n (Function.update p i v) := by
  funext a
  unfold pureTensor
  rw [← mul_prod_erase _ (fun j => vertex (n j) (Function.update p i v j) (a j)) (mem_univ i)]
  rw [Function.update_self]
  change vertex (n i) v (a i) * (∏ j ∈ univ.erase i, vertex (n j) (p j) (a j)) = _
  congr 1
  refine prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (mem_erase.mp hj).1]

end R42
