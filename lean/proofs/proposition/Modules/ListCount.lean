import ClosedForm
import SortableCharacterization

open Finset
open scoped List

def labelsAfterFirst (n b : ℕ) : List ℕ :=
  List.range b ++ List.range' (b+1) (n-b-1)

theorem range_split_first {n b : ℕ} (hb : b < n) :
    (b :: labelsAfterFirst n b).Perm (List.range n) := by
  unfold labelsAfterFirst
  apply List.perm_middle.symm.trans
  have hn : b + (n-b)=n := by omega
  have hm : n-b = (n-b-1)+1 := by omega
  have he : List.range b ++ List.range' b (n-b) = List.range n := by
    simp only [List.range_eq_range']
    simpa only [Nat.zero_add,hn] using (List.range'_append_1 (s := 0) (m := b) (n := n-b))
  rw [hm,List.range'_succ] at he
  exact List.Perm.of_eq he

theorem reducedFamily_range_card {n b : ℕ} :
    (reducedFamily b (labelsAfterFirst n b)).card = reducedCountFormula (n-b-1) b := by
  unfold labelsAfterFirst
  refine (reducedFamily_closed_form b (List.range b) (List.range' (b+1) (n-b-1)) ?_ ?_ ?_).trans ?_
  · exact List.pairwise_append.mpr ⟨List.pairwise_lt_range,
      (List.sortedLT_range' _ _ one_ne_zero).pairwise,
      fun a ha z hz => (List.mem_range.mp ha).trans_le (by
        have h := (List.mem_range'_1.mp hz).1
        omega)⟩
  · exact fun a ha => List.mem_range.mp ha
  · exact fun a ha => (Nat.le_succ b).trans (List.mem_range'_1.mp ha).1
  · simp

noncomputable def sortableInputLists (n : ℕ) : Finset (List ℕ) := by
  classical
  exact (List.range n).permutations.toFinset.filter fun input =>
    zhaoTable4Has231 (zhaoTable4StackSort input []) = false

theorem mem_sortableInputLists {n : ℕ} {input : List ℕ} :
    input ∈ sortableInputLists n ↔ input.Perm (List.range n) ∧
      zhaoTable4Has231 (zhaoTable4StackSort input []) = false := by
  classical
  simp only [sortableInputLists, mem_filter, List.mem_toFinset, List.mem_permutations]

theorem sortableInputLists_card_sum {n : ℕ} (hn : 0 < n) :
    (sortableInputLists n).card = ∑ b ∈ range n, reducedCountFormula (n-b-1) b := by
  classical
  let first (b : ℕ) := (reducedFamily b (labelsAfterFirst n b)).image (List.cons b)
  have he : sortableInputLists n = (range n).biUnion first := by
    ext input
    rw [mem_sortableInputLists,mem_biUnion]
    constructor
    · rintro ⟨hp,hgood⟩
      cases input with
      | nil =>
        have hl := hp.length_eq
        simp at hl
        omega
      | cons b tail =>
        have hb := List.mem_range.mp (hp.mem_iff.mp List.mem_cons_self)
        have hPerm := (hp.trans (range_split_first hb).symm).cons_inv
        have hRed := (sortable_iff_reduced b tail (hp.nodup_iff.mpr List.nodup_range)).mp hgood
        exact ⟨b,mem_range.mpr hb,mem_image.mpr ⟨tail,mem_reducedFamily.mpr ⟨hPerm,hRed⟩,rfl⟩⟩
    · rintro ⟨b,hb,hmem⟩
      obtain ⟨tail,ht,rfl⟩ := mem_image.mp hmem
      obtain ⟨hPerm,hRed⟩ := mem_reducedFamily.mp ht
      have hp := (hPerm.cons b).trans (range_split_first (mem_range.mp hb))
      exact ⟨hp,(sortable_iff_reduced b tail (hp.nodup_iff.mpr List.nodup_range)).mpr hRed⟩
  have hdis : ((range n : Finset ℕ) : Set ℕ).PairwiseDisjoint first := by
    intro a _ b _ hab
    apply disjoint_left.mpr
    intro input ha hb
    obtain ⟨l,_,heL⟩ := mem_image.mp ha
    obtain ⟨r,_,heR⟩ := mem_image.mp hb
    exact hab (List.cons.inj (heL.trans heR.symm)).1
  rw [he,card_biUnion hdis]
  refine sum_congr rfl fun b _ => ?_
  rw [card_image_iff.mpr (by intro a _ c _ h; exact (List.cons.inj h).2)]
  exact reducedFamily_range_card

theorem weighted_powers_of_two (n : ℕ) :
    (∑ i ∈ range n, (n-i)*2^i) + (n+2) = 2^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    have he (i : ℕ) : (n.succ-(i+1))*2^(i+1) = ((n-i)*2^i)*2 := by
      rw [show n.succ-(i+1)=n-i by omega, pow_succ, Nat.mul_assoc]
    simp only [he, ← sum_mul, Nat.sub_zero, pow_zero, Nat.mul_one]
    rw [show n.succ+1=n+1+1 by rfl, pow_succ]
    omega

theorem sortableInputLists_card {n : ℕ} (hn : 0 < n) :
    (sortableInputLists n).card = 2^n - n := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1,by omega⟩
  rw [sortableInputLists_card_sum hn,sum_range_succ']
  have hsum :
      (∑ i ∈ range k, reducedCountFormula (k+1-(i+1)-1) (i+1)) =
        ∑ i ∈ range k, (k-i)*2^i := by
    refine sum_congr rfl fun i hi => ?_
    have hk := mem_range.mp hi
    unfold reducedCountFormula
    rw [ite_eq_right (Nat.add_one_ne_zero i),Nat.add_sub_cancel]
    congr 1
    omega
  rw [hsum]
  have h0 : reducedCountFormula (k+1-0-1) 0 = 1 := rfl
  rw [h0]
  have h := weighted_powers_of_two k
  omega
