import Target

open scoped List

theorem push_cons_eq (x top : ℕ) (rest : List ℕ) :
    zhaoTable4Push x (top :: rest) =
      if zhaoTable4HasAdjacentLargerPair x (top :: rest) then
        (top :: (zhaoTable4Push x rest).1, (zhaoTable4Push x rest).2)
      else ([],x :: top :: rest) := by
  rw [zhaoTable4Push]

theorem push_splits (x : ℕ) (stack : List ℕ) :
    ∃ rem, (zhaoTable4Push x stack).2 = x :: rem ∧
      stack = (zhaoTable4Push x stack).1 ++ rem := by
  induction stack with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons top rest ih =>
    rw [push_cons_eq]
    by_cases h : zhaoTable4HasAdjacentLargerPair x (top :: rest) = true
    · obtain ⟨rem,hnew,hrest⟩ := ih
      exact ⟨rem,by simp [h,hnew],by simp [h,← hrest]⟩
    · exact ⟨top :: rest,by simp [h],by simp [h]⟩

theorem push_perm (x : ℕ) (stack : List ℕ) :
    ((zhaoTable4Push x stack).1 ++ (zhaoTable4Push x stack).2).Perm
      (x :: stack) := by
  obtain ⟨rem, hnew, hrest⟩ := push_splits x stack
  rw [hnew]
  calc
    _ ~ x :: ((zhaoTable4Push x stack).1 ++ rem) := List.perm_middle
    _ = _ := congrArg (List.cons x) hrest.symm

def runStack (input stack : List ℕ) : List ℕ × List ℕ :=
  match input with
  | [] => ([], stack)
  | x :: xs =>
    let step := zhaoTable4Push x stack
    let rest := runStack xs step.2
    (step.1 ++ rest.1, rest.2)

theorem runStack_perm (input stack : List ℕ) :
    ((runStack input stack).1 ++ (runStack input stack).2).Perm (input.reverse ++ stack) := by
  induction input generalizing stack with
  | nil => simp [runStack]
  | cons x xs ih =>
    let step := zhaoTable4Push x stack
    change ((step.1 ++ (runStack xs step.2).1) ++ (runStack xs step.2).2).Perm _
    rw [List.append_assoc, List.reverse_cons, List.append_assoc]
    calc
      _ ~ step.1 ++ xs.reverse ++ step.2 := by
        rw [List.append_assoc]
        exact (ih step.2).append_left _
      _ ~ xs.reverse ++ (step.1 ++ step.2) := by
        rw [← List.append_assoc]
        exact (List.perm_append_comm (l₁ := step.1) (l₂ := xs.reverse)).append_right _
      _ ~ xs.reverse ++ (x :: stack) := (push_perm x stack).append_left _

theorem runStack_sort (input stack : List ℕ) :
    zhaoTable4StackSort input stack = (runStack input stack).1 ++ (runStack input stack).2 := by
  induction input generalizing stack with
  | nil => rfl
  | cons x xs ih =>
    simp only [runStack, zhaoTable4StackSort, ih, List.append_assoc]

theorem runStack_append (left right stack : List ℕ) :
    runStack (left ++ right) stack =
      (let a := runStack left stack
       let b := runStack right a.2
       (a.1 ++ b.1, b.2)) := by
  induction left generalizing stack with
  | nil => simp [runStack]
  | cons x xs ih => simp [runStack, ih, List.append_assoc]

theorem push_keeps_bottom (x b : ℕ) (stack : List ℕ) :
    ∃ S, (zhaoTable4Push x (stack ++ [b])).2 = S ++ [b] := by
  induction stack with
  | nil => exact ⟨[x],rfl⟩
  | cons a as ih =>
    rw [List.cons_append, push_cons_eq]
    by_cases h : zhaoTable4HasAdjacentLargerPair x (a :: (as ++ [b])) = true
    · obtain ⟨S,hS⟩ := ih
      exact ⟨S,by simpa [h] using hS⟩
    · exact ⟨x :: a :: as,by simp [h]⟩

theorem run_keeps_bottom (input stack : List ℕ) (bottom : ℕ) :
    ∃ S, (runStack input (stack ++ [bottom])).2 = S ++ [bottom] := by
  induction input generalizing stack with
  | nil => exact ⟨stack,rfl⟩
  | cons x xs ih =>
    obtain ⟨S,hS⟩ := push_keeps_bottom x bottom stack
    change ∃ T, (runStack xs (zhaoTable4Push x (stack ++ [bottom])).2).2 = T ++ [bottom]
    rw [hS]
    exact ih S

theorem push_global_min (x bottom : ℕ) (stack : List ℕ) (hb : x < bottom)
    (hstack : ∀ a ∈ stack, x < a) :
    zhaoTable4Push x (stack ++ [bottom]) = (stack,[x,bottom]) := by
  induction stack with
  | nil => rfl
  | cons a as ih =>
    have ha := hstack a List.mem_cons_self
    have htail (z : ℕ) (hz : z ∈ as) := hstack z (List.mem_cons_of_mem _ hz)
    have hs : zhaoTable4HasAdjacentLargerPair x (a :: (as ++ [bottom])) = true := by
      cases as with
      | nil => simp [zhaoTable4HasAdjacentLargerPair, ha, hb]
      | cons y ys => simp [zhaoTable4HasAdjacentLargerPair, ha, htail y List.mem_cons_self]
    rw [List.cons_append, push_cons_eq, ite_eq_left hs, ih htail]

theorem adjacent_pair_protected (x b : ℕ) (stack tail : List ℕ) (hb : b ≤ x)
    (ht : zhaoTable4HasAdjacentLargerPair x (b :: tail) = false) :
    zhaoTable4HasAdjacentLargerPair x (stack ++ b :: tail) =
      zhaoTable4HasAdjacentLargerPair x stack := by
  induction stack with
  | nil => exact ht
  | cons a as ih =>
    cases as with
    | nil =>
      cases tail with
      | nil => simp [zhaoTable4HasAdjacentLargerPair, not_lt_of_ge hb]
      | cons y ys =>
        simpa only [List.cons_append, List.nil_append, zhaoTable4HasAdjacentLargerPair,
          not_lt_of_ge hb, and_false, decide_false, Bool.false_or] using ht
    | cons y ys =>
      change (decide (x < a ∧ x < y) ||
          zhaoTable4HasAdjacentLargerPair x ((y :: ys) ++ b :: tail)) =
        (decide (x < a ∧ x < y) || zhaoTable4HasAdjacentLargerPair x (y :: ys))
      rw [ih]

theorem push_protected (x b : ℕ) (stack tail : List ℕ) (hb : b ≤ x)
    (ht : zhaoTable4HasAdjacentLargerPair x (b :: tail) = false) :
    zhaoTable4Push x (stack ++ b :: tail) =
      let step := zhaoTable4Push x stack
      (step.1,step.2 ++ b :: tail) := by
  induction stack with
  | nil =>
    change zhaoTable4Push x (b :: tail) = ([],[x] ++ b :: tail)
    rw [push_cons_eq]
    simp [ht]
  | cons a as ih =>
    have he := adjacent_pair_protected x b (a :: as) tail hb ht
    rw [List.cons_append] at he ⊢
    rw [push_cons_eq x a (as ++ b :: tail), push_cons_eq x a as, he]
    by_cases h : zhaoTable4HasAdjacentLargerPair x (a :: as) = true
    · simp [h,ih]
    · simp [h]

theorem stackSort_protected (input stack tail : List ℕ) (bottom : ℕ)
    (hb : ∀ a ∈ input, bottom ≤ a)
    (ht : ∀ a ∈ input, zhaoTable4HasAdjacentLargerPair a (bottom :: tail) = false) :
    zhaoTable4StackSort input (stack ++ bottom :: tail) =
      zhaoTable4StackSort input stack ++ bottom :: tail := by
  induction input generalizing stack with
  | nil => rfl
  | cons x xs ih =>
    have he := push_protected x bottom stack tail (hb x List.mem_cons_self) (ht x List.mem_cons_self)
    simp only [zhaoTable4StackSort, he]
    rw [ih _ (fun a ha => hb a (List.mem_cons_of_mem _ ha))
      (fun a ha => ht a (List.mem_cons_of_mem _ ha)), List.append_assoc]
