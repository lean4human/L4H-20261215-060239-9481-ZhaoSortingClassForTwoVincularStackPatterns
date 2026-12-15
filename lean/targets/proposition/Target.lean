import Mathlib

/-- The last two entries of either forbidden pattern form an adjacent pair
strictly larger than its first entry. Stack lists are read from top to bottom. -/
def zhaoTable4HasAdjacentLargerPair (x : Nat) : List Nat → Bool
  | [] => false
  | a :: tail =>
      match tail with
      | [] => false
      | b :: _ =>
          decide (x < a ∧ x < b) || zhaoTable4HasAdjacentLargerPair x tail

/-- Return the entries popped before pushing `x`, followed by the resulting stack.
The current stack avoids both patterns, so a forbidden occurrence after a
tentative push must use `x` as its first entry. Distinctness of the adjacent
entries gives one of the two relative orders 123 and 132. -/
def zhaoTable4Push (x : Nat) : List Nat → List Nat × List Nat
  | [] => ([], [x])
  | a :: tail =>
      if zhaoTable4HasAdjacentLargerPair x (a :: tail) then
        let (popped, stack) := zhaoTable4Push x tail
        (a :: popped, stack)
      else
        ([], x :: a :: tail)

/-- Process the input in order and drain the stack once the input is exhausted. -/
def zhaoTable4StackSort : List Nat → List Nat → List Nat
  | [], stack => stack
  | x :: input, stack =>
      let (popped, stackAfterPush) := zhaoTable4Push x stack
      popped ++ zhaoTable4StackSort input stackAfterPush

/-- Search the suffix for the second and third entries of a classical 231
occurrence whose first entry is `a`. -/
def zhaoTable4Has231After (a : Nat) : List Nat → Bool
  | [] => false
  | b :: tail =>
      (decide (a < b) && tail.any (fun c => decide (c < a))) ||
        zhaoTable4Has231After a tail

def zhaoTable4Has231 : List Nat → Bool
  | [] => false
  | a :: tail => zhaoTable4Has231After a tail || zhaoTable4Has231 tail

/-- Zhao, arXiv:2410.17057v1, Section 5, Table 4, first row (OEIS A000325). -/
def wishpool_target_prop : Prop :=
  ∀ n : Nat, 0 < n →
    (Finset.univ.filter (fun τ : Equiv.Perm (Fin n) =>
      zhaoTable4Has231 (zhaoTable4StackSort (List.ofFn fun i => (τ i).val) []) =
        false)).card = 2 ^ n - n
