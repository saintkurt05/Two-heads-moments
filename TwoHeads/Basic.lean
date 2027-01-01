module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.LinearCombination

open Filter Topology Finset
open scoped BigOperators

@[expose] public section

namespace TwoHeads

/-- `prob k = F(k-1) / 2^k`, with `F` the Fibonacci numbers: the chance that the first
run of two heads is completed on toss `k`. (`prob 0 = 0`, since `F 0 = 0`.) -/
noncomputable def prob (k : ℕ) : ℝ := (Nat.fib (k - 1) : ℝ) / 2 ^ k

lemma prob_nonneg (k : ℕ) : 0 ≤ prob k := by unfold prob; positivity

lemma fib_le (n : ℕ) : (Nat.fib n : ℝ) ≤ (5 / 3) ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => norm_num
  | more n h0 h1 =>
    rw [Nat.fib_add_two]; push_cast
    have : (0 : ℝ) < (5 / 3) ^ n := by positivity
    rw [pow_succ] at h1 ⊢
    rw [pow_succ]
    nlinarith

lemma prob_le (k : ℕ) : prob k ≤ (5 / 6) ^ k := by
  unfold prob
  rw [div_le_iff₀ (by positivity), ← mul_pow]
  calc (Nat.fib (k - 1) : ℝ) ≤ (5 / 3) ^ (k - 1) := fib_le _
    _ ≤ (5 / 3) ^ k := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    _ = (5 / 6 * 2) ^ k := by norm_num

/-- Conditioning on the first tosses: `4 p(k+2) = 2 p(k+1) + p(k)`, plus `1` when `k = 0`. -/
lemma prob_rec (k : ℕ) : 4 * prob (k + 2) = 2 * prob (k + 1) + prob k + if k = 0 then 1 else 0 := by
  rcases k with _ | k
  · norm_num [prob]
  · have h : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
    simp only [prob, Nat.add_sub_cancel, show k + 1 + 2 - 1 = k + 2 by omega, h]
    push_cast
    field_simp
    simp
    ring

/-- First-step analysis, for any summable observable `f`. -/
lemma first_step (f : ℕ → ℝ) (h0 : Summable fun k => f k * prob k)
    (h1 : Summable fun k => f (k + 1) * prob k) (h2 : Summable fun k => f (k + 2) * prob k) :
    4 * ∑' k, f k * prob k
      = f 2 + 2 * ∑' k, f (k + 1) * prob k + ∑' k, f (k + 2) * prob k := by
  have p0 : prob 0 = 0 := by simp [prob]
  have p1 : prob 1 = 0 := by simp [prob]
  have e0 : ∑' k, f k * prob k = ∑' k, f (k + 2) * prob (k + 2) := by
    rw [← h0.sum_add_tsum_nat_add 2]; simp [Finset.sum_range_succ, p0, p1]
  have e1 : ∑' k, f (k + 1) * prob k = ∑' k, f (k + 2) * prob (k + 1) := by
    rw [← h1.sum_add_tsum_nat_add 1]; simp [p0, add_assoc]
  have s1 : Summable fun k => f (k + 2) * prob (k + 1) := by
    have := (summable_nat_add_iff 1).2 h1; simpa [add_assoc] using this
  have s3 : HasSum (fun k => f (k + 2) * if k = 0 then (1 : ℝ) else 0) (f 2) := by
    have := hasSum_ite_eq (0 : ℕ) (f 2)
    convert this using 2 with k
    split_ifs with h <;> simp [h]
  rw [e0, e1, ← tsum_mul_left]
  have key := ((s1.hasSum.mul_left 2).add h2.hasSum).add s3
  rw [show f 2 + 2 * ∑' k, f (k + 2) * prob (k + 1) + ∑' k, f (k + 2) * prob k
      = 2 * ∑' k, f (k + 2) * prob (k + 1) + ∑' k, f (k + 2) * prob k + f 2 by ring,
    ← key.tsum_eq]
  refine tsum_congr fun k => ?_
  linear_combination f (k + 2) * prob_rec k

lemma summable_pow_shift (n j : ℕ) : Summable fun k : ℕ => ((k + j : ℕ) : ℝ) ^ n * prob k := by
  have h : Summable fun k : ℕ => ((k : ℝ) ^ n * (5 / 6 : ℝ) ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one n (by norm_num)
  have h' := ((summable_nat_add_iff j).2 h).mul_left ((6 / 5 : ℝ) ^ j)
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (prob_nonneg k))
    (fun k => ?_) h'
  calc ((k + j : ℕ) : ℝ) ^ n * prob k ≤ ((k + j : ℕ) : ℝ) ^ n * (5 / 6) ^ k := by
        gcongr; exact prob_le k
    _ = (6 / 5 : ℝ) ^ j * (((k + j : ℕ) : ℝ) ^ n * (5 / 6) ^ (k + j)) := by
        rw [pow_add (5 / 6 : ℝ)]
        have : (6 / 5 : ℝ) ^ j * (5 / 6) ^ j = 1 := by rw [← mul_pow]; norm_num
        linear_combination (-((k + j : ℕ) : ℝ) ^ n * (5 / 6) ^ k) * this

/-- The raw moments as plain series. -/
noncomputable def rawSum (n : ℕ) : ℝ := ∑' k : ℕ, (k : ℝ) ^ n * prob k

lemma summable_pow (n : ℕ) : Summable fun k : ℕ => (k : ℝ) ^ n * prob k := by
  simpa using summable_pow_shift n 0

lemma tsum_shift (n j : ℕ) : ∑' k : ℕ, ((k + j : ℕ) : ℝ) ^ n * prob k
    = ∑ i ∈ range (n + 1), (j : ℝ) ^ (n - i) * (n.choose i) * rawSum i := by
  have : ∀ k : ℕ, ((k + j : ℕ) : ℝ) ^ n * prob k
      = ∑ i ∈ range (n + 1), (j : ℝ) ^ (n - i) * (n.choose i) * ((k : ℝ) ^ i * prob k) := by
    intro k; push_cast; rw [add_pow, sum_mul]
    exact sum_congr rfl fun i _ => by ring
  simp_rw [this, rawSum, ← tsum_mul_left]
  exact Summable.tsum_finsetSum fun i _ => (summable_pow i).mul_left _

/-- **Key recurrence.** `a(n) = 2^n + ∑_{i<n} C(n,i) (2 + 2^(n-i)) a(i)`. -/
lemma rawSum_rec (n : ℕ) :
    rawSum n = 2 ^ n + ∑ i ∈ range n, (n.choose i) * (2 + 2 ^ (n - i)) * rawSum i := by
  have h := first_step (fun k => (k : ℝ) ^ n) (summable_pow n)
    (summable_pow_shift n 1) (summable_pow_shift n 2)
  simp only [tsum_shift] at h
  rw [sum_range_succ, sum_range_succ] at h
  change 4 * rawSum n = _ at h
  have e : ∑ i ∈ range n, (n.choose i : ℝ) * (2 + 2 ^ (n - i)) * rawSum i
      = 2 * ∑ i ∈ range n, ((1 : ℕ) : ℝ) ^ (n - i) * (n.choose i) * rawSum i
        + ∑ i ∈ range n, ((2 : ℕ) : ℝ) ^ (n - i) * (n.choose i) * rawSum i := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by push_cast; ring
  rw [e]
  simp at h ⊢
  linarith

lemma rawSum_zero : rawSum 0 = 1 := by simpa using rawSum_rec 0

lemma tsum_prob : ∑' k, prob k = 1 := by simpa [rawSum] using rawSum_zero

/-- Raw moments are integers, and even for `n ≥ 1`. -/
lemma rawSum_even (n : ℕ) : ∃ m : ℕ, rawSum n = m ∧ (1 ≤ n → Even m) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    choose! m hm _ using ih
    refine ⟨2 ^ n + ∑ i ∈ range n, n.choose i * (2 + 2 ^ (n - i)) * m i, ?_, fun hn => ?_⟩
    · rw [rawSum_rec]; push_cast
      congr 1
      exact sum_congr rfl fun i hi => by rw [hm i (mem_range.1 hi)]
    · refine (Nat.even_pow.2 ⟨even_two, by omega⟩).add (even_sum _ fun i hi => ?_)
      have : n - i ≠ 0 := by have := mem_range.1 hi; omega
      exact ((even_two.add (Nat.even_pow.2 ⟨even_two, this⟩)).mul_left _).mul_right _

end TwoHeads
