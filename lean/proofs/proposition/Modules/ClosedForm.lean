import ReducedFamily

open Finset
open scoped List

def reducedCountFormula (large small : ℕ) : ℕ :=
  if small = 0 then 1 else (large+1) * 2^(small-1)

theorem reducedCountFormula_sum (large small : ℕ) :
    (∑ i ∈ range (small+large+1), reducedCountFormula (large-(i-small)) (small-i)) =
      reducedCountFormula large (small+1) := by
  induction small with
  | zero =>
    simp [reducedCountFormula]
  | succ small ih =>
    have hrange : small.succ+large+1 = (small+large+1)+1 := by omega
    rw [hrange,sum_range_succ']
    have hidx (i : ℕ) :
        reducedCountFormula (large-(i+1-small.succ)) (small.succ-(i+1)) =
          reducedCountFormula (large-(i-small)) (small-i) := by
      congr 1 <;> omega
    simp only [hidx, ih, Nat.zero_sub, Nat.sub_zero]
    change reducedCountFormula large (small+1) + reducedCountFormula large (small+1) =
      reducedCountFormula large (small+1+1)
    simp only [reducedCountFormula, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [pow_succ]
    ring

theorem reducedFamily_closed_form (bottom : ℕ) (small large : List ℕ)
    (hord : (small ++ large).Pairwise (· < ·))
    (hlow : ∀ a ∈ small, a < bottom) (hhigh : ∀ a ∈ large, bottom ≤ a) :
    (reducedFamily bottom (small ++ large)).card =
      reducedCountFormula large.length small.length := by
  induction hs : small.length using Nat.strong_induction_on generalizing small with
  | h n ih =>
    cases small with
    | nil =>
      have hz : n = 0 := hs.symm
      rw [hz]
      exact reducedFamily_card_of_small_bottom bottom hord hhigh
    | cons m tail =>
      have hm := hlow m List.mem_cons_self
      have hord' : (tail ++ large).Pairwise (· < ·) := (List.pairwise_cons.mp hord).2
      have hl (a : ℕ) (ha : a ∈ tail) := hlow a (List.mem_cons_of_mem _ ha)
      change (reducedFamily bottom (m :: (tail ++ large))).card =
        reducedCountFormula large.length n
      rw [reducedFamily_recurrence bottom m (tail ++ large) hord hm, List.length_append]
      rw [← hs, List.length_cons, ← reducedCountFormula_sum large.length tail.length]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i ≤ tail.length
      · rw [List.drop_append_of_le_length hi, show i-tail.length=0 by omega, Nat.sub_zero]
        have hsub : tail.drop i <+ tail := List.drop_sublist ..
        have hdrop : (tail.drop i ++ large).Pairwise (· < ·) := hord'.sublist (hsub.append_right _)
        have hlt : (tail.drop i).length < n := by
          rw [← hs,List.length_cons,List.length_drop]
          omega
        have hh := ih (tail.drop i).length hlt (tail.drop i) hdrop
          (fun a ha => hl a (hsub.subset ha)) rfl
        simpa only [List.length_drop] using hh
      · have hi' : tail.length ≤ i := by omega
        rw [List.drop_append, List.drop_eq_nil_of_le hi', List.nil_append, show tail.length-i=0 by omega]
        exact reducedFamily_card_of_small_bottom bottom
          ((List.pairwise_append.mp hord').2.1.sublist (List.drop_sublist ..))
          (fun a ha => hhigh a (List.mem_of_mem_drop ha))
