import Characterization

open scoped List

theorem sortable_iff_reduced (bottom : ℕ) (input : List ℕ)
    (hn : (bottom :: input).Nodup) :
    zhaoTable4Has231 (zhaoTable4StackSort (bottom :: input) []) = false ↔
      reducedDecreasing bottom input := by
  rw [sort_on_cons]
  constructor
  · intro h
    by_cases hb : ∀ a ∈ input, bottom ≤ a
    · let out := zhaoTable4StackSort input []
      have he : zhaoTable4StackSort input [bottom] = out ++ [bottom] :=
        sort_protected_single input bottom hb
      rw [he] at h
      have hp : out.Perm input := by simpa only [out,List.append_nil] using sort_perm_input input []
      have hn' := List.nodup_cons.mp hn
      exact ⟨out,he,decreasing_before_min_of_avoids (hp.nodup_iff.mpr hn'.2)
        (fun a ha => lt_of_le_of_ne (hb a (hp.mem_iff.mp ha))
          (fun hh => hn'.1 (hh.symm ▸ (hp.mem_iff.mp ha)))) h⟩
    · push Not at hb
      obtain ⟨a,ha,hab⟩ := hb
      let labels := input.toFinset
      have hlabels : labels.Nonempty := ⟨a,List.mem_toFinset.mpr ha⟩
      let m := labels.min' hlabels
      have hm : m ∈ input := List.mem_toFinset.mp (Finset.min'_mem labels hlabels)
      have hmin (z : ℕ) (hz : z ∈ input) : m ≤ z :=
        Finset.min'_le labels _ (List.mem_toFinset.mpr hz)
      have hmb := (hmin a ha).trans_lt hab
      obtain ⟨left,right,he⟩ := List.append_of_mem hm
      have hnd : (left ++ m :: right).Nodup := he ▸ (List.nodup_cons.mp hn).2
      have hmd : m ∉ left ∧ m ∉ right := by
        rw [List.nodup_append] at hnd
        exact ⟨fun hmem => hnd.2.2 m hmem m List.mem_cons_self rfl,(List.nodup_cons.mp hnd.2.1).1⟩
      have hl (z : ℕ) (hz : z ∈ left) : m < z :=
        lt_of_le_of_ne (hmin z (he.symm ▸ List.mem_append_left _ hz))
          (fun hh => hmd.1 (hh.symm ▸ hz))
      have hr (z : ℕ) (hz : z ∈ right) : m < z :=
        lt_of_le_of_ne (hmin z (he.symm ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hz)))
          (fun hh => hmd.2 (hh.symm ▸ hz))
      obtain ⟨out,_,hout,hsplit⟩ := sort_minimum_split left right m bottom hmb hl hr
      let R := out ++ zhaoTable4StackSort right []
      have he' : zhaoTable4StackSort input [bottom] = R ++ [m,bottom] := by rw [he,hsplit]
      rw [he'] at h
      have hp : (R ++ [m]).Perm input := by
        have hp' := sort_perm_input input [bottom]
        rw [he', show R ++ [m,bottom] = (R ++ [m]) ++ [bottom] by simp [List.append_assoc]] at hp'
        exact (List.perm_append_right_iff [bottom]).mp hp'
      have hnR := (List.nodup_append.mp (hp.nodup_iff.mpr (List.nodup_cons.mp hn).2)).1
      have hltR (z : ℕ) (hz : z ∈ R) : m < z := by
        rcases List.mem_append.mp hz with hz | hz
        · exact hl z (hout.mem_iff.mp hz)
        · exact hr z (by simpa only [List.append_nil] using (sort_perm_input right []).mem_iff.mp hz)
      have hdec := decreasing_before_min_of_avoids hnR hltR (ys := [bottom]) h
      refine ⟨R ++ [m], by simpa [List.append_assoc] using he',?_⟩
      rw [List.pairwise_append]
      exact ⟨hdec,by simp,fun z hz x hx => (List.mem_singleton.mp hx).symm ▸ hltR z hz⟩
  · rintro ⟨out,he,hout⟩
    rw [he]
    exact no_231_decreasing_then_last out bottom hout
