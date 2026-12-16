import R42Statements

/-! N-L. Negativna kontrola za dva trikotnika v izvornih koordinatah. -/
noncomputable section
namespace R42.Triangle

open Real Finset

abbrev sizes : Site 2 → ℕ := fun _ => 3
def V : LocalVec := vertex 3 0
def Z : LocalVec := unitVec 2

def reflY (v : LocalVec) : LocalVec := fun a => if a = 2 then -v a else v a
def pick (u : LocalVec) : LocalVec := (D V u / 3) • V

lemma V_formula : V = ![1,√2,0] := by
  funext a
  fin_cases a <;> norm_num [V,vertex,angle,secant,cos_pi_div_three]

lemma angles : cos (angle 3 1) = -(1/2) ∧
    cos (angle 3 2) = cos (angle 3 1) ∧ sin (angle 3 2) = -sin (angle 3 1) := by
  have he : angle 3 2 = 2 * π - angle 3 1 := by unfold angle; push_cast; ring
  rw [he,cos_two_pi_sub,sin_two_pi_sub,show angle 3 1 = π - π/3 by unfold angle; push_cast; ring,
    cos_pi_sub,cos_pi_div_three]
  simp

lemma distinguish (i : Fin 3) : D V (vertex 3 i) = if i = 0 then 3 else 0 := by
  have h := sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [V_formula]
  fin_cases i <;> simp [D,Fin.sum_univ_three,vertex,angles.2.1,angles.1]
  all_goals norm_num [angle,secant,cos_pi_div_three] <;> nlinarith

lemma mirror (j : Fin 3) :
    reflY (vertex 3 j) = vertex 3 (Equiv.swap (1 : Fin 3) 2 j) := by
  funext a
  fin_cases j <;> fin_cases a <;>
    simp [reflY,vertex,Equiv.swap_apply_def,angles.2.1,angles.2.2]
  all_goals simp [angle]

lemma mirror_D (v u : LocalVec) : D (reflY v) u = D v (reflY u) := by
  simp [D,Fin.sum_univ_three,reflY]

lemma mirror_positive {v : LocalVec} (hv : isEffect 3 v) : isEffect 3 (reflY v) := by
  intro j
  change 0 ≤ D (reflY v) (vertex 3 j)
  rw [mirror_D,mirror]
  exact hv _

lemma split_positive {u : LocalVec} (hu : isEffect 3 u) :
    isEffect 3 (pick u) ∧ isEffect 3 (u - pick u) := by
  have H (j : Fin 3) : D (pick u) (vertex 3 j) = if j = 0 then D u V else 0 := by
    change pair (vertex 3 j) ((D V u / 3) • V) = _
    rw [map_smul,smul_eq_mul,D_comm V u]
    change D u V / 3 * D V (vertex 3 j) = _
    rw [distinguish]
    split <;> ring
  constructor
  · intro j
    change 0 ≤ D (pick u) (vertex 3 j)
    rw [H]
    split
    · exact hu 0
    · exact le_rfl
  · intro j
    change 0 ≤ pair (vertex 3 j) (u - pick u)
    rw [map_sub]
    change 0 ≤ D u (vertex 3 j) - D (pick u) (vertex 3 j)
    rw [H]
    split
    · subst j; exact sub_nonneg.mpr le_rfl
    · rw [sub_zero]; exact hu j

def box (u v : LocalVec) : Tensor 2 := fun a => u (a 0) * v (a 1)

lemma box_D (u v w y : LocalVec) : D (box u v) (box w y) = D u w * D v y := by
  unfold D
  rw [split_sum, sum_mul]
  simp only [box,Fin.cons_zero,Fin.cons_succ,mul_sum]
  rw [sum_comm]
  let e : Axis ≃ Index 1 := {
    toFun := fun i _ => i
    invFun := fun a => a 0
    left_inv := fun _ => rfl
    right_inv := fun a => funext fun i => congrArg a (Subsingleton.elim 0 i) }
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun j _ => ?_
  change u i * v j * (w i * y j) = _
  ring

def z := box V Z

lemma zz : D z z = 3 := by
  have hv : D V V = 3 := distinguish 0
  unfold z
  rw [box_D,hv]
  simp [D,Z,unitVec,Fin.sum_univ_three]

/-- Zrcaljenje v ravnini, pravokotni na z. -/
def T : Tensor 2 →ₗ[ℝ] Tensor 2 where
  toFun x := x - (2 * pair z x / 3) • z
  map_add' x y := by
    rw [map_add]
    funext a
    simp
    ring
  map_smul' r x := by
    rw [map_smul]
    funext a
    simp
    ring

lemma involution : Function.Involutive T := by
  intro x
  change x - (2 * pair z x / 3) • z - (2 * pair z (x - (2 * pair z x / 3) • z) / 3) • z = x
  rw [map_sub,map_smul,show pair z z = 3 from zz]
  funext a
  simp
  ring

def control : Tensor 2 ≃ₗ[ℝ] Tensor 2 := LinearEquiv.ofInvolutive T involution

lemma symmetric (x y : Tensor 2) : D (control x) y = D x (control y) := by
  rw [D_comm x]
  change pair y (x - (2 * pair z x / 3) • z) = pair x (y - (2 * pair z y / 3) • z)
  rw [map_sub,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  change D x y - (2 * D x z / 3) * D z y = D y x - (2 * D y z / 3) * D z x
  rw [D_comm y x,D_comm z y,D_comm z x]
  ring

lemma control_box (u v : LocalVec) :
    control (box u v) = box (u - pick u) v + box (pick u) (reflY v) := by
  change box u v - (2 * D (box u v) (box V Z) / 3) • box V Z = _
  rw [box_D,D_comm u V,show D v Z = v 2 by simp [D,Z,unitVec]]
  funext a
  by_cases h : a 1 = 2 <;> simp [box,pick,Z,unitVec,reflY,h,eq_comm] <;> ring


lemma on_vertices (i j : Fin 3) : control (box (vertex 3 i) (vertex 3 j)) =
    box (vertex 3 i) (vertex 3 (if i = 0 then Equiv.swap (1 : Fin 3) 2 j else j)) := by
  rw [control_box,mirror]
  by_cases h : i = 0
  · subst i
    have e : pick (vertex 3 0) = vertex 3 0 := by
      unfold pick
      rw [distinguish]
      simp [V]
    rw [e]
    funext a
    simp [box]
  · have e : pick (vertex 3 i) = 0 := by simp [pick,distinguish,h]
    rw [e]
    funext a
    simp [box,h]

lemma eval_box (e : Site 2 → LocalVec) (x : Tensor 2) :
    evalProduct e x = D x (box (e 0) (e 1)) := by
  simp [evalProduct,D,box,Fin.prod_univ_two]

lemma positive_box {x : Tensor 2} (hx : x ∈ X sizes) {u v : LocalVec}
    (hu : isEffect 3 u) (hv : isEffect 3 v) : 0 ≤ D x (box u v) := by
  have H := hx.2 ![u,v] (fun i => by fin_cases i; exact hu; exact hv)
  rw [eval_box] at H
  exact H

lemma stable {x : Tensor 2} (hx : x ∈ X sizes) : control x ∈ X sizes := by
  constructor
  · change (x - (2 * pair z x / 3) • z) (fun _ => 0) = 1
    simp [z,box,Z,unitVec,hx.1]
  · intro e he
    rw [eval_box,symmetric,control_box,D_comm]
    obtain ⟨hu,hu'⟩ := split_positive (he 0)
    have h₁ := positive_box hx hu' (he 1)
    have h₂ := positive_box hx hu (mirror_positive (he 1))
    rw [D_comm] at h₁ h₂
    change 0 ≤ pair x (_ + _)
    rw [map_add]
    exact add_nonneg h₁ h₂

lemma nonlocal_control : ¬ hasLocalForm sizes control := by
  rintro ⟨perm,turn,flip,_,h⟩
  let a : Index 2 := ![0,2]
  let b : Index 2 := ![1,2]
  have hb : b (perm 0) ≠ 0 := by
    have H (i : Site 2) : b i ≠ 0 := by fin_cases i <;> decide
    exact H _
  have he := h (unitVec b) a
  rw [sum_eq_single b (fun c _ hc => by simp [unitVec, Ne.symm hc]) (by simp)] at he
  rw [Fin.prod_univ_two,show localEntry (sizes 0) (turn 0) (flip 0) (a 0) (b (perm 0)) = 0 by
    simp [localEntry,a,hb],zero_mul,mul_zero] at he
  change (unitVec b - (2 * D (unitVec b) z / 3) • z) a = 0 at he
  have hd : D (unitVec b) z = z b := by simp [D,unitVec]
  have hba : b ≠ a := fun e => (by have H := congrFun e 0; simp [a,b] at H)
  rw [hd] at he
  simp [unitVec,hba,z,box,Z,V_formula,a,b] at he

lemma products : P sizes ⊆ X sizes := by
  rintro x ⟨j,rfl⟩
  refine ⟨by simp [pureTensor,vertex], fun e he => ?_⟩
  change 0 ≤ D (pureTensor sizes j) (productVec e)
  rw [D_comm,product_D]
  exact prod_nonneg fun i _ => he i (j i)

theorem negative_control :
    P sizes ⊆ X sizes ∧ control '' X sizes = X sizes ∧ ¬ hasLocalForm sizes control := by
  refine ⟨products,Set.Subset.antisymm ?_ ?_,nonlocal_control⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact stable hx
  · intro x hx
    exact ⟨control x,stable hx,involution x⟩

#print axioms negative_control

end R42.Triangle
