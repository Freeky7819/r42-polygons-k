import Directions

/-! Lokalna linearna simetrija permutira oglišča. Prva dva momenta
dasta ortogonalnost. Slika ničtega oglišča določi zasuk. -/
noncomputable section
namespace R42

open Real Finset

variable {m : ℕ}

lemma affine_vertex (F : LocalVec →ₗ[ℝ] ℝ) (m : ℕ) :
    ∃ a b c, ∀ j : Fin m, F (vertex m j) = aff a b c (angle m j.val) := by
  let e : LocalVec := ![1,0,0]
  let u : LocalVec := ![0,rad m,0]
  let v : LocalVec := ![0,0,rad m]
  refine ⟨F e,F u,F v,fun j => ?_⟩
  have he : vertex m j = e + cos (angle m j.val) • u + sin (angle m j.val) • v := by
    funext a
    fin_cases a <;> simp [e,u,v,vertex,rad,mul_comm]
  rw [he,map_add,map_add,map_smul,map_smul]
  simp [aff,mul_comm]

lemma sum_aff_sq (hm : 4 ≤ m) (t a b c : ℝ) :
    (∑ j : Fin m, aff a b c (θ t j)^2) = m * (a^2+(b^2+c^2)/2) := by
  simpa [aff] using moments hm t a b c 1 0 0

lemma component (hm : 4 ≤ m) (σ : Equiv.Perm (Fin m)) (F : LocalVec →ₗ[ℝ] LocalVec)
    (hf : ∀ j, F (vertex m j) = vertex m (σ j)) (o : Fin m) (ho : o.val = 0)
    (u v : ℝ) : ∃ b c : ℝ,
      b = u*cos (angle m (σ o).val) + v*sin (angle m (σ o).val) ∧
      b^2 + c^2 = u^2 + v^2 ∧ ∀ j : Fin m,
      u*cos (angle m (σ j).val) + v*sin (angle m (σ j).val) =
        b*cos (angle m j.val) + c*sin (angle m j.val) := by
  let L : LocalVec →ₗ[ℝ] ℝ := {
    toFun := fun z => (u*z 1 + v*z 2)/rad m
    map_add' := by intro x y; simp; ring
    map_smul' := by intro r x; simp; ring }
  obtain ⟨a,b,c,h⟩ := affine_vertex (L.comp F) m
  have H (j : Fin m) : aff 0 u v (θ 0 (σ j)) = aff a b c (θ 0 j) := by
    rw [show θ 0 j = angle m j.val by simp [θ],← h,LinearMap.comp_apply,hf]
    have hr := rad_pos hm
    change _ = (u*vertex m (σ j) 1 + v*vertex m (σ j) 2)/rad m
    rw [eq_div_iff hr.ne']
    simp [aff,θ,vertex,rad]
    ring
  have hm' : (0 : ℝ) < m := by positivity
  have ha := Fintype.sum_equiv σ (fun j => aff a b c (θ 0 j)) (fun j => aff 0 u v (θ 0 j))
    (fun j => (H j).symm)
  rw [sum_aff hm,sum_aff hm] at ha
  have ha' := mul_left_cancel₀ hm'.ne' ha
  subst a
  have he := Fintype.sum_equiv σ (fun j => aff 0 b c (θ 0 j)^2) (fun j => aff 0 u v (θ 0 j)^2)
    (fun j => congrArg (fun x => x^2) (H j).symm)
  rw [sum_aff_sq hm,sum_aff_sq hm] at he
  refine ⟨b,c,?_,by linarith [mul_left_cancel₀ hm'.ne' he],fun j => ?_⟩
  · simpa [θ,aff,ho,angle] using (H o).symm
  · simpa [θ,aff] using H j

lemma dihedral {l : ℕ} (hm : 4 ≤ m) (σ : Fin l ≃ Fin m) (F : LocalVec →ₗ[ℝ] LocalVec)
    (hf : ∀ j, F (vertex l j) = vertex m (σ j)) :
    ∃ (t : Fin m) (flip : Bool), ∀ j a, vertex m (σ j) a =
        ∑ b, vertex l j b * localEntry m t flip a b := by
  have e : l = m := by simpa using Fintype.card_congr σ
  subst l
  let o : Fin m := ⟨0,by omega⟩
  let t := σ o
  let C := cos (angle m t.val)
  let S := sin (angle m t.val)
  have he : C^2+S^2 = 1 := cos_sq_add_sin_sq _
  obtain ⟨a,b,ha,hb,h₁⟩ := component hm σ F hf o rfl C S
  obtain ⟨c,d,hc,hd,h₂⟩ := component hm σ F hf o rfl (-S) C
  change a = C*C+S*S at ha
  change c = -S*C+C*S at hc
  have ea : a = 1 := by nlinarith
  have ec : c = 0 := by linarith
  have eb : b = 0 := by nlinarith
  have ed : d^2 = 1^2 := by nlinarith
  rw [ea,eb] at h₁
  rw [ec] at h₂
  have hx (j : Fin m) : cos (angle m (σ j).val) = C*cos (angle m j.val) - d*S*sin (angle m j.val) := by
    linear_combination C * h₁ j - S * h₂ j - cos (angle m (σ j).val) * he
  have hy (j : Fin m) : sin (angle m (σ j).val) = S*cos (angle m j.val) + d*C*sin (angle m j.val) := by
    linear_combination S * h₁ j + C * h₂ j - sin (angle m (σ j).val) * he
  obtain ⟨f,hef⟩ : ∃ f : Bool, d = (if f then -1 else 1) := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ ed with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  refine ⟨t,f,fun j i => ?_⟩
  rw [Fin.sum_univ_three]
  cases f <;> fin_cases i <;> simp [vertex,localEntry,hx j,hy j,hef,C,S] <;> ring

end R42
