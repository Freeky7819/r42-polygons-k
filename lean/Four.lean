import Separation

/-! L4. Natanko odvisne četverice določajo vlakna. -/
noncomputable section
namespace R42

open Real Finset

variable {k : ℕ} {n : Site k → ℕ}

def productVec (e : Site k → LocalVec) : Tensor k := fun a => ∏ i, e i (a i)

lemma product_D (e : Site k → LocalVec) (p : Words n) :
    D (productVec e) (pureTensor n p) = ∏ i, D (e i) (vertex (n i) (p i)) := by
  unfold D productVec pureTensor
  rw [Fintype.prod_sum]
  simp only [prod_mul_distrib]

lemma isolate (hn : ∀ i, 4 ≤ n i) (J : Fin 4 → Words n)
    (hin : Function.Injective J) (h : ¬Together J) (r : Fin 4) :
    ∃ z, D z (pureTensor n (J r)) ≠ 0 ∧ ∀ b, b ≠ r → D z (pureTensor n (J b)) = 0 := by
  obtain ⟨w,hw,hv⟩ := assign J hin h r
  let S := (univ : Finset (Fin 4)).erase r
  let T (i : Site k) := S.filter fun b => w b = i
  have H (i : Site k) : ∃ e : LocalVec, D e (vertex (n i) (J r i)) ≠ 0 ∧
      ∀ b ∈ T i, D e (vertex (n i) (J b i)) = 0 := by
    have hc : #(T i) < #S := by
      obtain ⟨b,hb,h'⟩ := hv i
      exact card_lt_card ((ssubset_iff_of_subset (filter_subset _ _)).mpr
        ⟨b,by simp [S,hb],by simp [T,h']⟩)
    have hS : #S = 3 := by simp [S,card_erase_of_mem]
    have ha : J r i ∉ (T i).image (fun b => J b i) := by
      intro he
      obtain ⟨b,hb,h'⟩ := mem_image.mp he
      obtain ⟨hb₁,hb₂⟩ := mem_filter.mp hb
      subst i
      exact hw b (mem_erase.mp hb₁).1 h'.symm
    obtain ⟨e,he,he'⟩ := separate (hn i) _ _ ha (card_image_le.trans (by omega))
    exact ⟨e,he,fun b hb => he' _ (mem_image_of_mem _ hb)⟩
  choose e he he' using H
  refine ⟨productVec e, ?_, ?_⟩
  · rw [product_D]
    exact prod_ne_zero_iff.mpr fun i _ => he i
  · intro b hb
    rw [product_D]
    exact prod_eq_zero (mem_univ (w b)) (he' _ b (by simp [T,S,hb]))

theorem four_iff (hn : ∀ i, 4 ≤ n i) (J : Fin 4 → Words n) (hin : Function.Injective J) :
    ¬ LinearIndependent ℝ (fun b => pureTensor n (J b)) ↔ Together J := by
  constructor
  · intro H
    by_contra h
    apply H
    rw [Fintype.linearIndependent_iff]
    intro c hc r
    obtain ⟨z,hz,hz'⟩ := isolate hn J hin h r
    have he := congrArg (D z) hc
    simp only [D,sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,mul_zero,sum_const_zero,
      mul_left_comm (z _),mul_sum] at he
    rw [sum_comm] at he
    simp only [← mul_sum] at he
    change ∑ b, c b * D z (pureTensor n (J b)) = 0 at he
    rw [sum_eq_single r (fun b _ hb => by rw [hz' b hb, mul_zero]) (by simp)] at he
    exact (mul_eq_zero.mp he).resolve_right hz
  · rintro ⟨i,hi⟩ h
    have hl : LinearIndependent ℝ (fun b => vertex (n i) (J b i)) := by
      rw [Fintype.linearIndependent_iff] at h ⊢
      intro c hc
      apply h c
      funext a
      have H := congrFun hc (a i)
      simp only [sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at H ⊢
      let F (b : Fin 4) := ∏ j ∈ univ.erase i, vertex (n j) (J b j) (a j)
      have e (b : Fin 4) : pureTensor n (J b) a = vertex (n i) (J b i) (a i) * F 0 := by
        have hf : F b = F 0 := prod_congr rfl fun j hj => by rw [hi b 0 j (mem_erase.mp hj).1]
        rw [← hf]
        exact (mul_prod_erase _ (fun j => vertex (n j) (J b j) (a j)) (mem_univ i)).symm
      simp only [e,← mul_assoc,← sum_mul,H,zero_mul]
    have H := hl.fintype_card_le_finrank
    simp [LocalVec,Axis,Module.finrank_pi] at H

end R42
