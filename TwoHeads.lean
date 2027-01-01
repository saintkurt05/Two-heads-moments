module

public import TwoHeads.Basic
public import TwoHeads.Coins
public import TwoHeads.Main

/-!
# Two heads in a row: every moment and cumulant is even

Main result: `TwoHeads.two_heads_even`. The examples below are sanity checks against the
first terms listed in the OEIS (A302922: 1, 6, 58, 822; A302924: 1, 0, 22; A302926: 0, 6, 22).
-/

open ProbabilityTheory Finset

namespace TwoHeads

lemma raw_values : rawSum 1 = 6 ∧ rawSum 2 = 58 ∧ rawSum 3 = 822 := by
  have h1 : rawSum 1 = 6 := by rw [rawSum_rec]; norm_num [rawSum_zero]
  have h2 : rawSum 2 = 58 := by rw [rawSum_rec]; norm_num [sum_range_succ, rawSum_zero, h1]
  refine ⟨h1, h2, ?_⟩
  rw [rawSum_rec]; norm_num [sum_range_succ, rawSum_zero, h1, h2, Nat.choose]

example : moment T 1 tossMeasure = 6 := by rw [moment_eq]; exact raw_values.1
example : moment T 2 tossMeasure = 58 := by rw [moment_eq]; exact raw_values.2.1
example : moment T 3 tossMeasure = 822 := by rw [moment_eq]; exact raw_values.2.2

lemma cumulant_one : cumulant 1 = 6 := by
  have h := rawSum_succ_eq 0
  simpa [rawSum_zero, raw_values.1] using h.symm

example : cumulant 2 = 22 := by
  have h := rawSum_succ_eq 1
  norm_num [sum_range_succ, rawSum_zero, raw_values.1, raw_values.2.1, cumulant_one] at h
  linarith

end TwoHeads

#print axioms TwoHeads.two_heads_even
#print axioms TwoHeads.prob_eq_count
