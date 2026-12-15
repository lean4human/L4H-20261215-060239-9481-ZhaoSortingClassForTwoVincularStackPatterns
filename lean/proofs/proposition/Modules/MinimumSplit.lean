import Trace

open scoped List

theorem sort_perm_input (input stack : List ℕ) :
    (zhaoTable4StackSort input stack).Perm (input ++ stack) := by
  rw [runStack_sort]
  exact (runStack_perm input stack).trans ((List.reverse_perm input).append_right stack)

theorem sort_protected_single (xs : List ℕ) (b : ℕ) (hb : ∀ a ∈ xs, b ≤ a) :
    zhaoTable4StackSort xs [b] = zhaoTable4StackSort xs [] ++ [b] :=
  stackSort_protected xs [] [] b hb (fun _ _ => rfl)

theorem sort_on_cons (a : ℕ) (as : List ℕ) :
    zhaoTable4StackSort (a :: as) [] = zhaoTable4StackSort as [a] := rfl

theorem sort_keeps_bottom (xs : List ℕ) (b : ℕ) :
    ∃ out, zhaoTable4StackSort xs [b] = out ++ [b] ∧ out.Perm xs := by
  obtain ⟨stack,hstack⟩ := run_keeps_bottom xs [] b
  have heq : zhaoTable4StackSort xs [b] = ((runStack xs [b]).1 ++ stack) ++ [b] := by
    rw [runStack_sort]
    change _ ++ (runStack xs ([] ++ [b])).2 = _
    rw [hstack, List.append_assoc]
  refine ⟨_,heq,?_⟩
  have hp := sort_perm_input xs [b]
  rw [heq] at hp
  exact (List.perm_append_right_iff [b]).mp hp

theorem sort_minimum_split (left right : List ℕ) (m bottom : ℕ)
    (hb : m < bottom) (hl : ∀ a ∈ left, m < a) (hr : ∀ a ∈ right, m < a) :
    ∃ out, zhaoTable4StackSort left [bottom] = out ++ [bottom] ∧ out.Perm left ∧
      zhaoTable4StackSort (left ++ m :: right) [bottom] =
        out ++ zhaoTable4StackSort right [] ++ [m,bottom] := by
  obtain ⟨S,hS⟩ := run_keeps_bottom left [] bottom
  change (runStack left [bottom]).2 = S ++ [bottom] at hS
  let W := (runStack left [bottom]).1
  have hSmin (a : ℕ) (ha : a ∈ S) : m < a := by
    have hm : a ∈ (runStack left [bottom]).1 ++ (runStack left [bottom]).2 := by
      rw [hS]
      exact List.mem_append_right _ (List.mem_append_left _ ha)
    have h := (runStack_perm left [bottom]).mem_iff.mp hm
    rcases List.mem_append.mp h with h | h
    · exact hl _ (List.mem_reverse.mp h)
    · exact (List.mem_singleton.mp h).symm ▸ hb
  have hp : (W ++ S).Perm left := by
    have hh := sort_perm_input left [bottom]
    rw [runStack_sort,hS,← List.append_assoc] at hh
    exact (List.perm_append_right_iff [bottom]).mp hh
  have hright : zhaoTable4StackSort right [m,bottom] =
      zhaoTable4StackSort right [] ++ [m,bottom] :=
    stackSort_protected right [] [bottom] m (fun a ha => (hr a ha).le) (fun a ha => by
      simp [zhaoTable4HasAdjacentLargerPair, not_lt_of_ge (hr a ha).le])
  refine ⟨W ++ S, ?_,hp,?_⟩
  · rw [runStack_sort,hS,List.append_assoc]
  · rw [runStack_sort,runStack_append]
    dsimp only
    rw [hS]
    change (W ++ ((zhaoTable4Push m (S ++ [bottom])).1 ++
        (runStack right (zhaoTable4Push m (S ++ [bottom])).2).1)) ++
        (runStack right (zhaoTable4Push m (S ++ [bottom])).2).2 =
      W ++ S ++ zhaoTable4StackSort right [] ++ [m,bottom]
    rw [push_global_min m bottom S hb hSmin]
    dsimp only
    simp only [List.append_assoc, ← runStack_sort, hright]

theorem sort_decreasing_iff_increasing (xs : List ℕ) (hn : xs.Nodup) :
    (zhaoTable4StackSort xs []).Pairwise (fun a b => b < a) ↔ xs.Pairwise (· < ·) := by
  induction xs with
  | nil => simp [zhaoTable4StackSort]
  | cons x xs ih =>
    rw [sort_on_cons]
    obtain ⟨out,hout,hperm⟩ := sort_keeps_bottom xs x
    obtain ⟨_,hn'⟩ := List.nodup_cons.mp hn
    rw [List.pairwise_cons]
    constructor
    · intro h
      have hs := h
      rw [hout,List.pairwise_append] at hs
      have hx (a : ℕ) (ha : a ∈ xs) : x < a :=
        hs.2.2 a (hperm.mem_iff.mpr ha) x (by simp)
      have he := sort_protected_single xs x (fun a ha => (hx a ha).le)
      rw [he,List.pairwise_append] at h
      exact ⟨hx,(ih hn').mp h.1⟩
    · intro h
      rw [sort_protected_single xs x (fun a ha => (h.1 a ha).le), List.pairwise_append]
      refine ⟨(ih hn').mpr h.2,by simp,?_⟩
      intro a ha b hb
      obtain rfl := List.mem_singleton.mp hb
      have hp := sort_perm_input xs []
      exact h.1 a (by simpa using hp.mem_iff.mp ha)
