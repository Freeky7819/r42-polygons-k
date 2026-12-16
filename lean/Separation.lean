import Equality
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-! L4. Ločitev oglišča od največ dveh drugih s premico. -/
noncomputable section
namespace R42

open Real Finset

variable {m k : ℕ}

lemma angle_range (i : Fin m) : 0 ≤ angle m i.val ∧ angle m i.val < 2*π := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast i.pos
  exact ⟨by unfold angle; positivity, (div_lt_iff₀ hm).mpr
    (mul_lt_mul_of_pos_left (by exact_mod_cast i.isLt) (by positivity))⟩

lemma half_diff {a b : Fin m} (h : a ≠ b) :
    sin ((angle m a.val - angle m b.val)/2) ≠ 0 := by
  have he : angle m a.val ≠ angle m b.val := by
    have hm : 0 < (m : ℝ) := by exact_mod_cast a.pos
    intro H
    exact h (Fin.ext (by exact_mod_cast (mul_left_cancel₀ (by positivity : 2*π ≠ 0)
      ((div_left_inj' hm.ne').mp H))))
  obtain ⟨ha,ha'⟩ := angle_range a
  obtain ⟨hb,hb'⟩ := angle_range b
  rcases lt_or_gt_of_ne he with he|he
  · exact (sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)).ne
  · exact (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'

lemma chord (hm : 4 ≤ m) {a b c : Fin m} (hb : a ≠ b) (hc : a ≠ c) :
    ∃ e : LocalVec, D e (vertex m a) ≠ 0 ∧ D e (vertex m b) = 0 ∧ D e (vertex m c) = 0 := by
  let t := (angle m b.val + angle m c.val)/2
  let u := (angle m b.val - angle m c.val)/2
  let e : LocalVec := ![-rad m * cos u, cos t, sin t]
  have H (j : Fin m) : D e (vertex m j) = rad m * (cos (angle m j.val - t) - cos u) := by
    unfold D
    rw [Fin.sum_univ_three]
    simp [e,vertex,rad,cos_sub]
    ring
  refine ⟨e,?_,?_,?_⟩ <;> rw [H]
  · rw [cos_sub_cos, show (angle m a.val - t + u)/2 = (angle m a.val - angle m c.val)/2
        by unfold t u; ring,
      show (angle m a.val - t - u)/2 = (angle m a.val - angle m b.val)/2 by unfold t u; ring]
    exact mul_ne_zero (rad_pos hm).ne' (mul_ne_zero
      (mul_ne_zero (by norm_num) (half_diff hc)) (half_diff hb))
  · rw [show angle m b.val - t = u by unfold t u; ring]; simp
  · rw [show angle m c.val - t = -u by unfold t u; ring, cos_neg]; simp

lemma separate (hm : 4 ≤ m) (a : Fin m) (s : Finset (Fin m)) (ha : a ∉ s) (hs : #s ≤ 2) :
    ∃ e : LocalVec, D e (vertex m a) ≠ 0 ∧ ∀ b ∈ s, D e (vertex m b) = 0 := by
  rcases (show #s = 0 ∨ #s = 1 ∨ #s = 2 by omega) with h|h|h
  · have h' := card_eq_zero.mp h
    exact ⟨![1,0,0], by simp [D,Fin.sum_univ_three,vertex], by simp [h']⟩
  · obtain ⟨b,rfl⟩ := card_eq_one.mp h
    simp only [mem_singleton] at ha
    obtain ⟨e,h₁,h₂,_⟩ := chord hm ha ha
    exact ⟨e,h₁,by simpa using h₂⟩
  · obtain ⟨b,c,_,rfl⟩ := card_eq_two.mp h
    simp only [mem_insert, mem_singleton,not_or] at ha
    obtain ⟨e,h₁,h₂,h₃⟩ := chord hm ha.1 ha.2
    exact ⟨e,h₁,by simp [h₂,h₃]⟩

variable {n : Site k → ℕ}

def Fiber (i : Site k) (p q : Words n) := ∀ j, j ≠ i → p j = q j

def Together (J : Fin 4 → Words n) := ∃ i, ∀ a b, Fiber i (J a) (J b)

lemma assign (J : Fin 4 → Words n) (hin : Function.Injective J) (h : ¬Together J) (r : Fin 4) :
    ∃ w : Fin 4 → Site k, (∀ b, b ≠ r → J r (w b) ≠ J b (w b)) ∧
      ∀ i, ∃ b, b ≠ r ∧ w b ≠ i := by
  have hd (b : Fin 4) (hb : b ≠ r) : ∃ i, J r i ≠ J b i :=
    Function.ne_iff.mp (hin.ne hb.symm)
  obtain ⟨b,hb⟩ := exists_ne r
  obtain ⟨i,hi⟩ := hd b hb
  have hw (c : Fin 4) : ∃ j, c ≠ r → J r j ≠ J c j := by
    by_cases hc : c = r
    · exact ⟨i,by simp [hc]⟩
    exact (hd c hc).imp fun _ h' _ => h'
  choose w hw using hw
  by_cases H : ∀ i, ∃ b, b ≠ r ∧ w b ≠ i
  · exact ⟨w,hw,H⟩
  push_neg at H
  obtain ⟨l,hl⟩ := H
  have he : ∃ c, ¬ Fiber l (J r) (J c) := by
    by_contra! h'
    exact h ⟨l,fun a b j hj => (h' a j hj).symm.trans (h' b j hj)⟩
  obtain ⟨c,hc⟩ := he
  unfold Fiber at hc
  push_neg at hc
  obtain ⟨j,hj,h'⟩ := hc
  have hcr : c ≠ r := fun e => h' (by rw [e])
  refine ⟨Function.update w c j,?_,?_⟩
  · intro a ha
    by_cases e : a = c
    · subst a; rw [Function.update_self]; exact h'
    rw [Function.update_of_ne e]; exact hw a ha
  intro t
  by_cases e : j = t
  · obtain ⟨d,hd'⟩ : ∃ d : Fin 4, d ≠ c ∧ d ≠ r := by
      have hh := exists_mem_ne (s := (univ : Finset (Fin 4)).erase c)
        (by simp [card_erase_of_mem]) r
      simpa using hh
    exact ⟨d,hd'.2,by rw [Function.update_of_ne hd'.1,hl d hd'.2,← e]; exact hj.symm⟩
  exact ⟨c,hcr,by simpa using e⟩

end R42
