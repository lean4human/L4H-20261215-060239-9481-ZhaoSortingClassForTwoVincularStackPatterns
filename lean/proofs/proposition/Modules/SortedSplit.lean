import Characterization

open scoped List

theorem sorted_split_perm {left right labels : List ℕ}
    (hp : (left ++ right).Perm labels) (hlabels : labels.Pairwise (· < ·))
    (hright : right.Pairwise (· < ·)) (hcross : ∀ a ∈ left, ∀ b ∈ right, b < a) :
    right = labels.take right.length ∧ left.Perm (labels.drop right.length) := by
  let ascending := left.mergeSort (· ≤ ·)
  have hA : ascending.Perm left := List.mergeSort_perm _ _
  have hAsc : ascending.Pairwise (· ≤ ·) := List.pairwise_mergeSort' (· ≤ ·) left
  have hsp : (right ++ ascending).Perm labels :=
    ((hA.append_left right).trans List.perm_append_comm).trans hp
  have hsorted : (right ++ ascending).Pairwise (· ≤ ·) :=
    List.pairwise_append.mpr ⟨hright.imp (fun h => h.le), hAsc, fun u hu v hv =>
      (hcross v (hA.mem_iff.mp hv) u hu).le⟩
  have hEq := hsp.eq_of_pairwise' hsorted (hlabels.imp (fun h => h.le))
  refine ⟨?_, ?_⟩
  · conv_rhs => rw [← hEq]
    simp
  · have hdrop : labels.drop right.length = ascending := by
      rw [← hEq]
      simp
    rw [hdrop]
    exact hA.symm

theorem list_split_by_minimum {m bottom : ℕ} {labels input : List ℕ}
    (hb : m < bottom) (hlabels : (m :: labels).Pairwise (· < ·))
    (hp : input.Perm (m :: labels)) :
    reducedDecreasing bottom input ↔
      ∃ i ≤ labels.length, ∃ left, left.Perm (labels.drop i) ∧
        reducedDecreasing bottom left ∧ input = left ++ m :: labels.take i := by
  obtain ⟨hmin,hord⟩ := List.pairwise_cons.mp hlabels
  constructor
  · intro hdec
    have hm : m ∈ input := hp.mem_iff.mpr List.mem_cons_self
    obtain ⟨left,right,he⟩ := List.append_of_mem hm
    have hP : (left ++ right).Perm labels := by
      rw [he] at hp
      exact (List.perm_middle.symm.trans hp).cons_inv
    have hmL (z : ℕ) (hz : z ∈ left) : m < z :=
      hmin z (hP.mem_iff.mp (List.mem_append_left _ hz))
    have hmR (z : ℕ) (hz : z ∈ right) : m < z :=
      hmin z (hP.mem_iff.mp (List.mem_append_right _ hz))
    have hnd : (left ++ right).Nodup := hP.nodup_iff.mpr hord.nodup
    rw [he, reduced_minimum_split left right m bottom hb hmL hmR
      (List.nodup_append.mp hnd).2.1] at hdec
    obtain ⟨hleft,hright,hcross⟩ := hdec
    obtain ⟨hr,hl⟩ := sorted_split_perm hP hord hright hcross
    have hsize := hP.length_eq
    rw [List.length_append] at hsize
    exact ⟨right.length,by omega,left,hl,hleft,he.trans (congrArg (fun l => left ++ m :: l) hr)⟩
  · rintro ⟨i,hi,left,hl,hleft,rfl⟩
    have hparts : (labels.take i ++ labels.drop i).Pairwise (· < ·) := by
      simpa only [List.take_append_drop] using hord
    obtain ⟨hTake,_,hcross⟩ := List.pairwise_append.mp hparts
    have hmL (z : ℕ) (hz : z ∈ left) : m < z :=
      hmin z (List.mem_of_mem_drop (hl.mem_iff.mp hz))
    have hmR (z : ℕ) (hz : z ∈ labels.take i) : m < z :=
      hmin z (List.mem_of_mem_take hz)
    rw [reduced_minimum_split left (labels.take i) m bottom hb hmL hmR hTake.nodup]
    exact ⟨hleft,hTake,fun a ha b hb' => hcross b hb' a (hl.mem_iff.mp ha)⟩
