import SortedSplit

open Finset
open scoped List

noncomputable def reducedFamily (bottom : ℕ) (labels : List ℕ) : Finset (List ℕ) := by
  classical
  exact labels.permutations.toFinset.filter (reducedDecreasing bottom)

theorem mem_reducedFamily {bottom : ℕ} {labels input : List ℕ} :
    input ∈ reducedFamily bottom labels ↔ input.Perm labels ∧ reducedDecreasing bottom input := by
  classical
  simp only [reducedFamily, mem_filter, List.mem_toFinset, List.mem_permutations]

theorem reducedFamily_card_of_small_bottom (bottom : ℕ) {labels : List ℕ}
    (hord : labels.Pairwise (· < ·)) (hb : ∀ a ∈ labels, bottom ≤ a) :
    (reducedFamily bottom labels).card = 1 := by
  have he : reducedFamily bottom labels = {labels} := by
    ext input
    rw [mem_reducedFamily, mem_singleton]
    constructor
    · rintro ⟨hp,hdec⟩
      have h := (reduced_of_bottom_smaller bottom input (hp.nodup_iff.mpr hord.nodup)
        (fun a ha => hb a (hp.mem_iff.mp ha))).mp hdec
      exact hp.eq_of_pairwise' (h.imp (fun h => h.le)) (hord.imp (fun h => h.le))
    · intro he
      subst input
      exact ⟨List.Perm.refl _, (reduced_of_bottom_smaller bottom labels hord.nodup hb).mpr hord⟩
  rw [he,card_singleton]

theorem reducedFamily_recurrence (bottom m : ℕ) (labels : List ℕ)
    (hord : (m :: labels).Pairwise (· < ·)) (hm : m < bottom) :
    (reducedFamily bottom (m :: labels)).card =
      ∑ i ∈ range (labels.length+1), (reducedFamily bottom (labels.drop i)).card := by
  classical
  let candidates (i : ℕ) :=
    (reducedFamily bottom (labels.drop i)).image (fun input => input ++ m :: labels.take i)
  have he : reducedFamily bottom (m :: labels) = (range (labels.length+1)).biUnion candidates := by
    ext input
    rw [mem_reducedFamily,mem_biUnion]
    constructor
    · rintro ⟨hp,hdec⟩
      obtain ⟨i,hi,left,hl,hleft,rfl⟩ := (list_split_by_minimum hm hord hp).mp hdec
      exact ⟨i,mem_range.mpr (by omega),mem_image.mpr ⟨left,mem_reducedFamily.mpr ⟨hl,hleft⟩,rfl⟩⟩
    · rintro ⟨i,hi,hi'⟩
      obtain ⟨left,hl,rfl⟩ := mem_image.mp hi'
      obtain ⟨hp,hred⟩ := mem_reducedFamily.mp hl
      have hperm : (left ++ m :: labels.take i).Perm (m :: labels) := by
        apply List.perm_middle.trans
        apply List.Perm.cons
        calc
          _ ~ labels.drop i ++ labels.take i := hp.append_right _
          _ ~ labels.take i ++ labels.drop i := List.perm_append_comm
          _ = _ := List.take_append_drop _ _
      exact ⟨hperm,(list_split_by_minimum hm hord hperm).mpr
        ⟨i,by have := mem_range.mp hi; omega,left,hp,hred,rfl⟩⟩
  have hdisj : ((range (labels.length+1) : Finset ℕ) : Set ℕ).PairwiseDisjoint candidates := by
    intro i hi j hj hij
    apply disjoint_left.mpr
    intro input hI hJ
    obtain ⟨left,hl,heL⟩ := mem_image.mp hI
    obtain ⟨right,hr,heR⟩ := mem_image.mp hJ
    have hmin := (List.pairwise_cons.mp hord).1
    have hp := (mem_reducedFamily.mp hl).1
    have hq := (mem_reducedFamily.mp hr).1
    have hleft : m ∉ left := fun hx => (Nat.lt_irrefl m)
      (hmin _ (List.mem_of_mem_drop (hp.mem_iff.mp hx)))
    have hright : m ∉ right := fun hx => (Nat.lt_irrefl m)
      (hmin _ (List.mem_of_mem_drop (hq.mem_iff.mp hx)))
    have hindex := congrArg (List.idxOf m) (heL.trans heR.symm)
    rw [List.idxOf_append_of_notMem hleft,List.idxOf_append_of_notMem hright,
      List.idxOf_cons_self,List.idxOf_cons_self,Nat.add_zero,Nat.add_zero] at hindex
    have hh : labels.length-i = labels.length-j := by
      simpa only [hp.length_eq,hq.length_eq,List.length_drop] using hindex
    have hI' := mem_range.mp (mem_coe.mp hi)
    have hJ' := mem_range.mp (mem_coe.mp hj)
    exact hij (by omega)
  rw [he,card_biUnion hdisj]
  refine sum_congr rfl fun i _ => ?_
  exact card_image_iff.mpr fun x _ y _ h => List.append_cancel_right h
