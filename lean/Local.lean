import Span

/-! Sklep L5 na celotnem tenzorskem prostoru. -/
noncomputable section
namespace R42

open Real Finset

variable {k : ℕ} {n : Site k → ℕ}

lemma permuted_sum (perm : Equiv.Perm (Site k)) (A B : Site k → LocalVec) :
    (∏ i, ∑ b : Axis, A (perm i) b * B i b) =
      ∑ b : Index k, (∏ i, A i (b i)) * ∏ i, B i (b (perm i)) := by
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (perm.arrowCongr (Equiv.refl Axis)) _ _ fun b => ?_
  rw [prod_mul_distrib]
  simp only [Equiv.arrowCongr_apply,Function.comp_apply,Equiv.refl_apply,perm.symm_apply_apply]
  rw [← Equiv.prod_comp perm (fun i => A i (b (perm.symm i)))]
  simp

theorem local_of_permutation (hn : ∀ i, 4 ≤ n i) (g : Tensor k ≃ₗ[ℝ] Tensor k)
    (f : Equiv.Perm (Words n)) (hf : ∀ p, g (pureTensor n p) = pureTensor n (f p)) :
    hasLocalForm n g := by
  have hg (p : Words n) : g.symm (pureTensor n p) = pureTensor n (f.symm p) := by
    rw [← g.symm_apply_apply (pureTensor n (f.symm p)),hf,f.apply_symm_apply]
  have hi : GraphIso f := by
    intro p q
    refine ⟨fun h => ?_,preserve hn g f hf⟩
    simpa using preserve hn g.symm f.symm hg h
  obtain ⟨perm,σ,he⟩ := hamming hn f hi
  have H (i : Site k) : ∃ (t : Fin (n i)) (flip : Bool), ∀ j a, vertex (n i) (σ i j) a =
        ∑ b, vertex (n (perm i)) j b * localEntry (n i) t flip a b := by
    let F := (readAt i).comp (g.toLinearMap.comp (insertAt (base hn) (perm i)))
    apply dihedral (hn i) (σ i) F
    intro j
    unfold F
    rw [LinearMap.comp_apply,LinearMap.comp_apply,insert_pure,LinearEquiv.coe_coe,
      hf,read_pure,he,Function.update_self]
  choose t flip ht using H
  refine ⟨perm,t,flip,fun i => by simpa using Fintype.card_congr (σ i),fun x a => ?_⟩
  let B (i : Site k) := localEntry (n i) (t i) (flip i) (a i)
  let L : Tensor k →ₗ[ℝ] ℝ := (LinearMap.proj a).comp g.toLinearMap
  let z : Tensor k := fun b => ∏ i, B i (b (perm i))
  refine span_pure hn L (pair z) (fun p => ?_) x
  change g (pureTensor n p) a = ∑ b : Index k, (∏ i, vertex (n i) (p i) (b i)) * ∏ i, B i (b (perm i))
  rw [hf,← permuted_sum perm (fun i => vertex (n i) (p i)) B]
  unfold pureTensor
  exact prod_congr rfl fun i _ => by rw [he]; exact ht i _ _

theorem local_of_inverse (hn : ∀ i, 4 ≤ n i) (g : Tensor k ≃ₗ[ℝ] Tensor k)
    (h : ∀ p : Words n, g.symm (pureTensor n p) ∈ P n) : hasLocalForm n g := by
  choose v hv using h
  have hi : Function.Injective v := by
    intro p q hp
    apply pure_inj hn
    apply g.symm.injective
    rw [← hv,← hv,hp]
  let e := Equiv.ofBijective v ⟨hi,Finite.surjective_of_injective hi⟩
  apply local_of_permutation hn g e.symm
  intro p
  apply g.symm.injective
  rw [g.symm_apply_apply,← hv]
  exact congrArg (pureTensor n) (e.apply_symm_apply p).symm

end R42
