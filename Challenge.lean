module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Probability.Moments.Basic

/-!
# Two heads in a row: the statement

This is the file to read if you want to know what is claimed. It holds only definitions and
statements. Each `sorry` is intentional: `lake comparator` checks that the theorems proved in
`TwoHeads` have exactly these statements, built on exactly these definitions.

Toss a fair coin until two heads in a row first appear, and let `T` be the number of tosses.
The OEIS entries A302922, A302924 and A302926 give `P(T = k) = F(k-1) / 2^k`, with `F` the
Fibonacci numbers, and remark that the raw moments, central moments and cumulants of `T`
"appear to be" even integers.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace TwoHeads

/-! ### The distribution -/

/-- `F(k-1) / 2^k`. Note `prob 0 = 0`, since `0 - 1 = 0` in `ℕ` and `F 0 = 0`. -/
noncomputable def prob (k : ℕ) : ℝ := (Nat.fib (k - 1) : ℝ) / 2 ^ k

/-- The distribution of the number of tosses, as a measure on `ℕ`: mass `prob k` at each `k`. -/
noncomputable def tossMeasure : Measure ℕ :=
  Measure.sum fun k => ENNReal.ofReal (prob k) • Measure.dirac k

/-- The number of tosses, as a real random variable. -/
def T : ℕ → ℝ := fun k => (k : ℝ)

/-- The masses add up to `1`. -/
theorem isProbabilityMeasure_tossMeasure : IsProbabilityMeasure tossMeasure := by
  sorry

/-! ### The link to coins -/

/-- `w` (with `true` = heads) ends in two heads, and no two heads in a row occur earlier. -/
def FirstTwoHeads (w : List Bool) : Prop :=
  [true, true] <:+ w ∧ ¬ [true, true] <:+: w.dropLast

instance : DecidablePred FirstTwoHeads := fun _ => by unfold FirstTwoHeads; infer_instance

/-- Number of length-`k` toss sequences whose first two-heads run finishes at toss `k`. -/
def count (k : ℕ) : ℕ := #{w : Fin k → Bool | FirstTwoHeads (List.ofFn w)}

/-- `prob k` is the fraction of the `2^k` equally likely sequences that stop at toss `k`. -/
theorem prob_eq_count (k : ℕ) :
    prob k = (count k : ℝ) / Fintype.card (Fin k → Bool) := by
  sorry

/-! ### The main result -/

/-- For every `n ≥ 1`, the raw moment `E[T^n]`, the central moment `E[(T - E[T])^n]` and the
`n`-th cumulant (the `n`-th derivative at `0` of `log E[exp(t T)]`) are even integers.
`moment`, `centralMoment` and `cgf` are Mathlib's own definitions. -/
theorem two_heads_even (n : ℕ) (hn : 1 ≤ n) :
    (∃ m : ℕ, Even m ∧ moment T n tossMeasure = m) ∧
    (∃ m : ℤ, Even m ∧ centralMoment T n tossMeasure = m) ∧
    (∃ m : ℤ, Even m ∧ iteratedDeriv n (cgf T tossMeasure) 0 = m) := by
  sorry

end TwoHeads
