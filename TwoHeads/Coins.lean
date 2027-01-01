module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.Infix
public import TwoHeads.Basic

/-! Ties `prob` to actual coin tosses, by counting heads/tails strings. -/

open Finset

@[expose] public section

namespace TwoHeads

/-- `w` (with `true` = heads) ends in two heads, and no two heads in a row occur earlier. -/
def FirstTwoHeads (w : List Bool) : Prop :=
  [true, true] <:+ w ∧ ¬ [true, true] <:+: w.dropLast

instance : DecidablePred FirstTwoHeads := fun _ => by unfold FirstTwoHeads; infer_instance

lemma first_nil : ¬ FirstTwoHeads [] := by decide

lemma first_false (w : List Bool) : FirstTwoHeads (false :: w) ↔ FirstTwoHeads w := by
  rcases w with _ | ⟨b, w⟩
  · decide
  · simp [FirstTwoHeads, List.suffix_cons_iff, List.infix_cons_iff]

lemma first_true_false (w : List Bool) :
    FirstTwoHeads (true :: false :: w) ↔ FirstTwoHeads w := by
  rcases w with _ | ⟨b, w⟩
  · decide
  · simp [FirstTwoHeads, List.suffix_cons_iff, List.infix_cons_iff]

lemma first_true_true (w : List Bool) : FirstTwoHeads (true :: true :: w) ↔ w = [] := by
  rcases w with _ | ⟨b, w⟩
  · decide
  · simp [FirstTwoHeads, List.infix_cons_iff]

/-- Number of length-`k` toss sequences whose first two-heads run finishes at toss `k`. -/
def count (k : ℕ) : ℕ := #{w : Fin k → Bool | FirstTwoHeads (List.ofFn w)}

lemma card_cons (k : ℕ) (P : List Bool → Prop) [DecidablePred P] :
    #{w : Fin (k + 1) → Bool | P (List.ofFn w)}
      = #{w : Fin k → Bool | P (true :: List.ofFn w)}
        + #{w : Fin k → Bool | P (false :: List.ofFn w)} := by
  simp only [card_filter]
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  simp [Fin.consEquiv, List.ofFn_succ]

lemma count_succ_succ (k : ℕ) : count (k + 2) = count (k + 1) + count k + if k = 0 then 1 else 0 := by
  have h1 : count (k + 2) = #{w : Fin (k + 1) → Bool | FirstTwoHeads (true :: List.ofFn w)}
      + count (k + 1) := by
    rw [count, card_cons (k + 1) FirstTwoHeads]; simp only [first_false, count]
  have h2 := card_cons k fun w => FirstTwoHeads (true :: w)
  simp only [first_true_false, first_true_true] at h2
  rw [h1, h2, ← count]
  rcases k with _ | k
  · simp; ring
  · simp [List.ofFn_succ]; ring

/-- Exactly `F(k-1)` toss sequences of length `k` first show two heads in a row at the end. -/
theorem count_eq_fib (k : ℕ) : count k = Nat.fib (k - 1) := by
  induction k using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more k h0 h1 =>
    rw [count_succ_succ, h0, h1]
    rcases k with _ | k
    · decide
    · simp [show k + 1 + 2 - 1 = k + 2 by omega, Nat.fib_add_two, add_comm]

/-- So `prob k` is the fraction of the `2^k` equally likely sequences that stop at toss `k`. -/
theorem prob_eq_count (k : ℕ) :
    prob k = (count k : ℝ) / Fintype.card (Fin k → Bool) := by
  simp [prob, count_eq_fib]

end TwoHeads
