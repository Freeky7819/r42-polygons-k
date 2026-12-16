import Four

/-! L5. Sosednost in lokalne smeri Hammingovega grafa. -/
noncomputable section
namespace R42

open Real Finset

variable {k : ℕ} {n : Site k → ℕ} {p q r : Words n} {i j : Site k}

def Edge (i : Site k) (p q : Words n) := Fiber i p q ∧ p i ≠ q i
def Adj (p q : Words n) := ∃ i, Edge i p q

lemma Fiber.symm (h : Fiber i p q) : Fiber i q p := fun l hl => (h l hl).symm
lemma Fiber.trans (h : Fiber i p q) (h' : Fiber i q r) : Fiber i p r :=
  fun l hl => (h l hl).trans (h' l hl)
lemma Fiber.eq (h : Fiber i p q) (e : p i = q i) : p = q := by
  funext l
  by_cases hl : l = i
  · subst l; exact e
  exact h l hl
lemma Fiber.edge (h : Fiber i p q) (e : p ≠ q) : Edge i p q := ⟨h, fun H => e (h.eq H)⟩
lemma Edge.ne (h : Edge i p q) : p ≠ q := fun H => h.2 (H ▸ rfl)
lemma Edge.symm (h : Edge i p q) : Edge i q p := ⟨h.1.symm,h.2.symm⟩
lemma Edge.unique (h : Edge i p q) (h' : Edge j p q) : i = j :=
  by_contra fun he => h.2 (h'.1 i he)

lemma triangle (h : Edge i p q) (h' : Edge j p r) (ha : Adj q r) : i = j := by
  obtain ⟨l,hl⟩ := ha
  by_contra he
  have e : i = l := by
    by_contra hi
    exact h.2 ((h'.1 i he).trans (hl.1 i hi).symm)
  subst l
  exact h'.2 ((h.1 j (Ne.symm he)).trans (hl.1 j (Ne.symm he)))

lemma upd (p : Words n) (i : Site k) (v : Fin (n i)) : Fiber i p (Function.update p i v) :=
  fun _ hl => (Function.update_of_ne hl v p).symm

lemma other (hn : ∀ i, 4 ≤ n i) (p : Words n) (i : Site k) : ∃ q, Edge i p q := by
  have hi := hn i
  letI : Nontrivial (Fin (n i)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨u,hu⟩ := exists_ne (p i)
  exact ⟨_, upd p i u, by rw [Function.update_self]; exact hu.symm⟩

lemma embed_pair {m : ℕ} (hm : 4 ≤ m) {a b : Fin m} (hab : a ≠ b) :
    ∃ f : Fin 4 → Fin m, Function.Injective f ∧ f 0 = a ∧ f 1 = b := by
  let u := Equiv.swap (Fin.castLE hm 0) a
  let v := Equiv.swap (u (Fin.castLE hm 1)) b
  have hu : u (Fin.castLE hm 0) = a := Equiv.swap_apply_left _ _
  have hv : a ≠ u (Fin.castLE hm 1) := by
    rw [← hu]
    exact u.injective.ne (Fin.castLE_injective hm |>.ne (by decide))
  exact ⟨v ∘ u ∘ Fin.castLE hm, v.injective.comp (u.injective.comp (Fin.castLE_injective hm)),
    by simp only [Function.comp_apply,hu]; exact Equiv.swap_apply_of_ne_of_ne hv hab,
    Equiv.swap_apply_left _ _⟩

lemma preserve (hn : ∀ i, 4 ≤ n i) (g : Tensor k ≃ₗ[ℝ] Tensor k)
    (f : Equiv.Perm (Words n)) (hf : ∀ p, g (pureTensor n p) = pureTensor n (f p))
    (h : Adj p q) : Adj (f p) (f q) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨v,hv,h₀,h₁⟩ := embed_pair (hn i) hi.2
  let J (b : Fin 4) := Function.update p i (v b)
  have he (b) : J b i = v b := Function.update_self _ _ _
  have hin : Function.Injective J := fun a b e => hv ((he a).symm.trans ((congrFun e i).trans (he b)))
  have ht : Together J := ⟨i,fun a b => (upd p i (v a)).symm.trans (upd p i (v b))⟩
  have H := (four_iff hn J hin).mpr ht
  have ht' : Together (f ∘ J) := by
    apply (four_iff hn _ (f.injective.comp hin)).mp
    intro hl
    have H' := hl.map' g.symm.toLinearMap (LinearMap.ker_eq_bot.mpr g.symm.injective)
    apply H
    simpa only [Function.comp_def,LinearEquiv.coe_coe,← hf,g.symm_apply_apply] using H'
  obtain ⟨j,hj⟩ := ht'
  have hj' := hj 0 1
  have hp : J 0 = p := by simp [J,h₀]
  have hq : J 1 = q := ((upd p i (v 1)).symm.trans hi.1).eq ((he 1).trans h₁)
  simp only [Function.comp_apply,hp,hq] at hj'
  exact ⟨j,hj'.edge (f.injective.ne hi.ne)⟩

variable (f : Equiv.Perm (Words n))

def GraphIso := ∀ p q, Adj (f p) (f q) ↔ Adj p q

lemma directions (hn : ∀ i, 4 ≤ n i) (hf : GraphIso f) (p : Words n) :
    ∃ d : Equiv.Perm (Site k), ∀ i q, Edge i p q → Edge (d i) (f p) (f q) := by
  choose q hq using other hn p
  choose d hd using fun i => (hf _ _).mpr ⟨i,hq i⟩
  have inj : Function.Injective d := by
    intro i j e
    by_cases h : q i = q j
    · exact (hq i).unique (by rw [h]; exact hq j)
    have h' : Fiber (d j) (f (q i)) (f (q j)) :=
      (show Fiber (d j) (f p) (f (q i)) by rw [← e]; exact (hd i).1).symm.trans (hd j).1
    exact triangle (hq i) (hq j) ((hf _ _).mp ⟨_,h'.edge (f.injective.ne h)⟩)
  refine ⟨Equiv.ofBijective d ⟨inj,Finite.surjective_of_injective inj⟩, ?_⟩
  intro i r hr
  change Edge (d i) _ _
  by_cases e : q i = r
  · rw [← e]; exact hd i
  obtain ⟨l,hl⟩ := (hf _ _).mpr ⟨i,hr⟩
  have ha := (hf _ _).mpr ⟨i,((hq i).1.symm.trans hr.1).edge e⟩
  rw [triangle (hd i) hl ha]
  exact hl

end R42
