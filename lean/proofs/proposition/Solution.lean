import Target
import ListCount

open Finset

private def permutationInput {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ :=
  List.ofFn fun i => (σ i).val

private theorem permutationInput_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permutationInput σ).Perm (List.range n) := by
  apply (List.perm_ext_iff_of_nodup
    (List.nodup_ofFn_ofInjective (Fin.val_injective.comp σ.injective)) List.nodup_range).mpr
  intro x
  change x ∈ List.ofFn (fun i => (σ i).val) ↔ x ∈ List.range n
  rw [List.mem_ofFn, List.mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    exact (σ i).isLt
  · intro hx
    exact ⟨σ.symm ⟨x,hx⟩, congrArg Fin.val (σ.apply_symm_apply _)⟩

private theorem permutationInput_injective (n : ℕ) :
    Function.Injective (@permutationInput n) := by
  intro s t h
  have hf := (List.ofFn_injective h : (fun i => (s i).val) = (fun i => (t i).val))
  ext i
  exact congrFun hf i

private theorem permutationInput_surjective_onto_range {l : List ℕ} {n : ℕ}
    (hp : l.Perm (List.range n)) : ∃ σ : Equiv.Perm (Fin n), permutationInput σ = l := by
  have hl : l.length = n := by simpa using hp.length_eq
  let idx (i : Fin n) : Fin l.length := i.cast hl.symm
  let f (i : Fin n) : Fin n :=
    ⟨l.get (idx i), List.mem_range.mp (hp.mem_iff.mp (List.get_mem l (idx i)))⟩
  have hfi : Function.Injective f := by
    intro i j he
    have hg := congrArg Fin.val he
    change l.get (idx i) = l.get (idx j) at hg
    have heq : idx i = idx j := (hp.nodup_iff.mpr List.nodup_range).injective_get hg
    exact Fin.ext (congrArg (fun a : Fin l.length => a.val) heq)
  refine ⟨Equiv.ofBijective f hfi.bijective_of_finite, ?_⟩
  change (List.ofFn fun i => l.get (idx i)) = l
  unfold idx
  subst n
  simp

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  classical
  let selected : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter (fun σ => zhaoTable4Has231 (zhaoTable4StackSort (permutationInput σ) []) = false)
  change selected.card = _
  have hc : selected.card = (sortableInputLists n).card := by
    apply Finset.card_nbij permutationInput
    · intro σ hσ
      exact mem_sortableInputLists.mpr ⟨permutationInput_perm σ,(mem_filter.mp hσ).2⟩
    · exact (permutationInput_injective n).injOn
    · intro input hin
      obtain ⟨hp,hgood⟩ := mem_sortableInputLists.mp hin
      obtain ⟨σ,hσ⟩ := permutationInput_surjective_onto_range hp
      exact ⟨σ,mem_filter.mpr ⟨mem_univ _,hσ.symm ▸ hgood⟩,hσ⟩
  exact hc.trans (sortableInputLists_card hn)
