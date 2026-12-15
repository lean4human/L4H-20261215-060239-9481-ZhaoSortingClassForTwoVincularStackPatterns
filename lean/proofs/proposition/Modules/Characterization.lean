import MinimumSplit

open scoped List

def reducedDecreasing (bottom : ℕ) (input : List ℕ) : Prop :=
  ∃ out, zhaoTable4StackSort input [bottom] = out ++ [bottom] ∧
    out.Pairwise (fun a b => b < a)

theorem reduced_iff_of_output {b : ℕ} {xs out : List ℕ}
    (he : zhaoTable4StackSort xs [b] = out ++ [b]) :
    reducedDecreasing b xs ↔ out.Pairwise (fun a b => b < a) := by
  constructor
  · rintro ⟨out',he',hp⟩
    have h : out = out' := List.append_cancel_right (he.symm.trans he')
    exact h ▸ hp
  · exact fun h => ⟨out,he,h⟩

theorem reduced_of_bottom_smaller (b : ℕ) (xs : List ℕ) (hn : xs.Nodup)
    (hb : ∀ a ∈ xs, b ≤ a) :
    reducedDecreasing b xs ↔ xs.Pairwise (· < ·) := by
  rw [reduced_iff_of_output (sort_protected_single xs b hb)]
  exact sort_decreasing_iff_increasing xs hn

theorem reduced_minimum_split (left right : List ℕ) (m bottom : ℕ)
    (hb : m < bottom) (hl : ∀ a ∈ left, m < a) (hr : ∀ a ∈ right, m < a) (hn : right.Nodup) :
    reducedDecreasing bottom (left ++ m :: right) ↔
      reducedDecreasing bottom left ∧
      right.Pairwise (· < ·) ∧ ∀ a ∈ left, ∀ b ∈ right, b < a := by
  obtain ⟨out,hout,hperm,hsplit⟩ := sort_minimum_split left right m bottom hb hl hr
  let R := zhaoTable4StackSort right []
  have hright : R.Perm right := by simpa [R] using sort_perm_input right []
  have he : zhaoTable4StackSort (left ++ m :: right) [bottom] = (out ++ R ++ [m]) ++ [bottom] := by
    rw [hsplit]
    simp [R,List.append_assoc]
  rw [reduced_iff_of_output he, reduced_iff_of_output hout]
  rw [List.pairwise_append (l₁ := out ++ R) (l₂ := [m])]
  have hlast : ∀ a ∈ out ++ R, ∀ b ∈ [m], b < a := by
    intro a ha b hb'
    obtain rfl := List.mem_singleton.mp hb'
    rcases List.mem_append.mp ha with h | h
    · exact hl a (hperm.mem_iff.mp h)
    · exact hr a (hright.mem_iff.mp h)
  rw [List.pairwise_append (l₁ := out) (l₂ := R)]
  constructor
  · intro h
    refine ⟨h.1.1,(sort_decreasing_iff_increasing right hn).mp h.1.2.1,?_⟩
    intro a ha b hb'
    exact h.1.2.2 a (hperm.mem_iff.mpr ha) b (hright.mem_iff.mpr hb')
  · rintro ⟨ho,hr',hh⟩
    refine ⟨⟨ho,(sort_decreasing_iff_increasing right hn).mpr hr',?_⟩,by simp,hlast⟩
    intro a ha b hb'
    exact hh a (hperm.mem_iff.mp ha) b (hright.mem_iff.mp hb')

theorem has231After_before_min {a b m : ℕ} {xs ys : List ℕ}
    (hab : a < b) (hma : m < a) (hb : b ∈ xs) :
    zhaoTable4Has231After a (xs ++ m :: ys) = true := by
  induction xs with
  | nil => simp at hb
  | cons x xs ih =>
    rcases List.mem_cons.mp hb with rfl | h
    · simp [zhaoTable4Has231After, hab, hma, List.any_append]
    · simp [zhaoTable4Has231After, ih h]

theorem decreasing_before_min_of_avoids {m : ℕ} {xs ys : List ℕ}
    (hn : xs.Nodup) (hmin : ∀ a ∈ xs, m < a)
    (h : zhaoTable4Has231 (xs ++ m :: ys) = false) :
    xs.Pairwise (fun a b => b < a) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have hparts : zhaoTable4Has231After a (xs ++ m :: ys) = false ∧
        zhaoTable4Has231 (xs ++ m :: ys) = false := by simpa [zhaoTable4Has231] using h
    obtain ⟨hna,hn'⟩ := List.nodup_cons.mp hn
    apply List.pairwise_cons.mpr
    refine ⟨fun b hb => ?_, ih hn' (fun b hb => hmin b (List.mem_cons_of_mem _ hb)) hparts.2⟩
    have hne : a ≠ b := fun he => hna (he.symm ▸ hb)
    by_contra! hle
    have hh := has231After_before_min (lt_of_le_of_ne hle hne)
      (hmin a List.mem_cons_self) hb (ys := ys)
    rw [hparts.1] at hh
    contradiction

theorem no_231_decreasing_then_last (l : List ℕ) (sentinel : ℕ)
    (h : l.Pairwise (fun a b => b < a)) : zhaoTable4Has231 (l ++ [sentinel]) = false := by
  have noAfter (xs : List ℕ) (a : ℕ) (ha : ∀ x ∈ xs, x < a) :
      zhaoTable4Has231After a (xs ++ [sentinel]) = false := by
    induction xs with
    | nil => simp [zhaoTable4Has231After]
    | cons x xs ih =>
      have hn : ¬ a < x := not_lt_of_ge (ha x List.mem_cons_self).le
      simpa [zhaoTable4Has231After, hn] using
        ih (fun y hy => ha y (List.mem_cons_of_mem _ hy))
  induction l with
  | nil => simp [zhaoTable4Has231,zhaoTable4Has231After]
  | cons a xs ih =>
    obtain ⟨ha,hxs⟩ := List.pairwise_cons.mp h
    simp [zhaoTable4Has231, ih hxs, noAfter xs a ha]
