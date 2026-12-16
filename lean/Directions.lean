import Graph

/-! Prenos smeri po kvadratih in po poteh. -/
noncomputable section
namespace R42

open Real Finset

variable {k : ℕ} {n : Site k → ℕ} {i j : Site k} {p q r s : Words n}

lemma opposite (h : Edge i p q) (h' : Edge j p r) {l m : Site k}
    (h₁ : Edge l q s) (h₂ : Edge m r s) (hij : i ≠ j) (hil : i ≠ l) : j = l := by
  have he : i = m := by
    by_contra e
    exact h.2 (((h'.1 i hij).trans (h₂.1 i e)).trans (h₁.1 i hil).symm)
  subst m
  by_contra hj
  exact h'.2 (((h.1 j hij.symm).trans (h₁.1 j hj)).trans (h₂.1 j hij.symm).symm)

lemma square (h : Edge i p q) (h' : Edge j p r) (hij : i ≠ j) :
    ∃ s, Edge j q s ∧ Edge i r s := by
  let s := Function.update q j (r j)
  have he : s j = r j := Function.update_self _ _ _
  refine ⟨s, ⟨upd q j (r j), ?_⟩, ⟨?_,?_⟩⟩
  · rw [he,← h.1 j hij.symm]; exact h'.2
  · intro l hl
    by_cases hj : l = j
    · subst l; exact he.symm
    exact ((h'.1 l hj).symm.trans (h.1 l hl)).trans (upd q j (r j) l hj)
  · unfold s; rw [← h'.1 i hij,← upd q j (r j) i hij]; exact h.2

lemma along_path {α : Type} (F : Words n → α) (S : Finset (Site k))
    (hf : ∀ i ∈ S, ∀ p q, Edge i p q → F p = F q)
    (hp : ∀ i ∉ S, p i = q i) : F p = F q := by
  induction S using Finset.induction_on generalizing p with
  | empty => exact congrArg F (funext fun i => hp i (by simp))
  | @insert i S hi ih =>
    let r := Function.update p i (q i)
    have H : F p = F r := by
      by_cases h : p = r
      · rw [h]
      exact hf i (mem_insert_self _ _) p r ((upd p i (q i)).edge h)
    refine H.trans (ih (fun l hl => hf l (mem_insert_of_mem hl)) ?_)
    intro l hl
    by_cases e : l = i
    · subst l; exact Function.update_self _ _ _
    exact (upd p i (q i) l e).symm.trans (hp l (by simp [e,hl]))

def base (hn : ∀ i, 4 ≤ n i) : Words n := fun i => ⟨0,by have := hn i; omega⟩

lemma global_dir (hn : ∀ i, 4 ≤ n i) (f : Equiv.Perm (Words n)) (hf : GraphIso f) :
    ∃ d : Equiv.Perm (Site k), ∀ p q i, Edge i p q → Edge (d i) (f p) (f q) := by
  choose d hd using directions f hn hf
  have stab (i : Site k) (p q : Words n) (h : Edge i p q) : d p = d q := by
    have e : d p i = d q i := (hd p i q h).unique (hd q i p h.symm).symm
    apply Equiv.ext
    intro j
    by_cases he : i = j
    · subst j; exact e
    obtain ⟨r,hr⟩ := other hn p j
    obtain ⟨s,hs,hs'⟩ := square h hr he
    exact opposite (hd p i q h) (hd p j r hr) (hd q j s hs) (hd r i s hs')
      ((d p).injective.ne he) (by rw [e]; exact (d q).injective.ne he)
  refine ⟨d (base hn),fun p q i h => ?_⟩
  have he : d (base hn) = d p := along_path d univ (fun j _ => stab j) (by simp)
  rw [he]; exact hd p i q h

theorem hamming (hn : ∀ i, 4 ≤ n i) (f : Equiv.Perm (Words n)) (hf : GraphIso f) :
    ∃ (perm : Equiv.Perm (Site k)) (σ : ∀ i, Fin (n (perm i)) ≃ Fin (n i)),
      ∀ p i, f p i = σ i (p (perm i)) := by
  obtain ⟨d,hd⟩ := global_dir hn f hf
  let perm := d.symm
  have step (i : Site k) (p q : Words n) (h : p (perm i) = q (perm i)) : f p i = f q i := by
    refine along_path (fun p => f p i) (univ.erase (perm i)) ?_ ?_
    · intro l hl a b hab
      apply (hd a b l hab).1
      intro e
      exact (mem_erase.mp hl).1 (show l = d.symm i by rw [e,d.symm_apply_apply])
    · intro l hl
      have e : l = perm i := by simpa using hl
      subst l; exact h
  let v (i : Site k) (u : Fin (n (perm i))) := f (Function.update (base hn) (perm i) u) i
  have he (p : Words n) (i : Site k) : f p i = v i (p (perm i)) :=
    step i _ _ (by rw [Function.update_self])
  have hb (i : Site k) : Function.Bijective (v i) := by
    constructor
    · intro a b hab
      by_contra h
      have e : Edge (perm i) (Function.update (base hn) (perm i) a) (Function.update (base hn) (perm i) b) :=
        ⟨(upd _ _ a).symm.trans (upd _ _ b), by rw [Function.update_self,Function.update_self]; exact h⟩
      have H := hd _ _ _ e
      rw [show d (perm i) = i from d.apply_symm_apply _] at H
      exact H.2 hab
    · intro u
      obtain ⟨p,hp⟩ := f.surjective (Function.update (base hn) i u)
      exact ⟨p (perm i),by rw [← he,hp,Function.update_self]⟩
  exact ⟨perm, fun i => Equiv.ofBijective _ (hb i),he⟩

end R42
