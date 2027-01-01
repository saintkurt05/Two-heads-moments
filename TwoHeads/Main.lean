module

public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import TwoHeads.Basic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped BigOperators ENNReal

@[expose] public section

namespace TwoHeads

lemma summable_prob : Summable prob := by simpa using summable_pow 0

/-- The distribution of the number of tosses of a fair coin until two heads in a row. -/
noncomputable def tossPMF : PMF ℕ :=
  ⟨fun k => ENNReal.ofReal (prob k), by
    rw [CompleteLattice.summable.hasSum_iff, ← ENNReal.ofReal_tsum_of_nonneg prob_nonneg summable_prob,
      tsum_prob, ENNReal.ofReal_one]⟩

/-- The distribution of the number of tosses, as a measure on `ℕ`: mass `prob k` at each `k`. -/
noncomputable def tossMeasure : Measure ℕ :=
  Measure.sum fun k => ENNReal.ofReal (prob k) • Measure.dirac k

lemma tossMeasure_eq : tossMeasure = tossPMF.toMeasure := by
  refine Measure.ext_of_singleton fun k => ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k), tossMeasure,
    Measure.sum_apply _ (measurableSet_singleton k), tsum_eq_single k]
  · simp; rfl
  · intro j hj; simp [hj]

/-- The masses add up to `1`. -/
theorem isProbabilityMeasure_tossMeasure : IsProbabilityMeasure tossMeasure := by
  rw [tossMeasure_eq]; infer_instance

instance : IsProbabilityMeasure tossMeasure := isProbabilityMeasure_tossMeasure

/-- The number of tosses, as a real random variable. -/
def T : ℕ → ℝ := fun k => (k : ℝ)

lemma tossPMF_toReal (k : ℕ) : (tossPMF k).toReal = prob k :=
  ENNReal.toReal_ofReal (prob_nonneg k)

lemma integrable_of_summable {f : ℕ → ℝ} (h : Summable fun k => |f k| * prob k) :
    Integrable f tossMeasure := by
  refine ⟨measurable_from_nat.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_countable']
  have : ∀ k, ‖f k‖ₑ * tossMeasure {k} = ENNReal.ofReal (|f k| * prob k) := by
    intro k
    rw [tossMeasure_eq, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k),
      ENNReal.ofReal_mul (abs_nonneg _), ← Real.norm_eq_abs, ofReal_norm]
    rfl
  simp_rw [this]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun k => mul_nonneg (abs_nonneg _) (prob_nonneg k)) h]
  exact ENNReal.ofReal_lt_top

lemma integrable_pow (n : ℕ) : Integrable (fun k => T k ^ n) tossMeasure := by
  apply integrable_of_summable
  simpa [T] using summable_pow n

lemma integral_pow (n : ℕ) : ∫ k, T k ^ n ∂tossMeasure = rawSum n := by
  have h := integrable_pow n
  rw [tossMeasure_eq] at h ⊢
  rw [PMF.integral_eq_tsum _ _ h, rawSum]
  exact tsum_congr fun k => by rw [tossPMF_toReal, smul_eq_mul, mul_comm, T]

lemma moment_eq (n : ℕ) : moment T n tossMeasure = rawSum n := by
  rw [moment_def]; exact integral_pow n

lemma mean_eq : ∫ k, T k ∂tossMeasure = 6 := by
  have h := integral_pow 1
  simp only [pow_one] at h
  rw [h, rawSum_rec]; norm_num [rawSum_zero]

/-- **Raw moments** (A302922): `E[T^n]` is an even natural number for every `n ≥ 1`. -/
theorem moment_even (n : ℕ) (hn : 1 ≤ n) :
    ∃ m : ℕ, Even m ∧ moment T n tossMeasure = m := by
  obtain ⟨m, hm, he⟩ := rawSum_even n
  exact ⟨m, he hn, by rw [moment_eq, hm]⟩

/-- **Central moments** (A302924): `E[(T - E[T])^n]` is an even integer for every `n ≥ 1`. -/
theorem centralMoment_even (n : ℕ) (hn : 1 ≤ n) :
    ∃ m : ℤ, Even m ∧ centralMoment T n tossMeasure = m := by
  choose m hm he using rawSum_even
  refine ⟨∑ i ∈ range (n + 1), (m i : ℤ) * (-6) ^ (n - i) * n.choose i, ?_, ?_⟩
  · refine even_sum _ fun i hi => ?_
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · have : Even ((-6 : ℤ) ^ (n - 0)) := (Int.even_pow.2 ⟨by decide, by omega⟩)
      exact (this.mul_left _).mul_right _
    · have : Even (m i : ℤ) := by exact_mod_cast he i hpos
      exact (this.mul_right _).mul_right _
  · have e : centralMoment T n tossMeasure = ∫ k, (T k + (-6)) ^ n ∂tossMeasure := by
      simp only [centralMoment, mean_eq, sub_eq_add_neg]
      rfl
    rw [e]
    simp_rw [add_pow]
    rw [integral_finsetSum _ fun i _ => ((integrable_pow i).mul_const _).mul_const _]
    push_cast
    refine sum_congr rfl fun i _ => ?_
    rw [integral_mul_const, integral_mul_const, integral_pow, hm]

/-- The moment generating function is finite near `0`. -/
lemma zero_mem_interior : (0 : ℝ) ∈ interior (integrableExpSet T tossMeasure) := by
  rw [mem_interior]
  refine ⟨Set.Iio (Real.log (11 / 10)), fun t ht => ?_, isOpen_Iio, Real.log_pos (by norm_num)⟩
  apply integrable_of_summable
  have ht' : Real.exp t < 11 / 10 := by
    rw [← Real.exp_log (show (0 : ℝ) < 11 / 10 by norm_num)]; exact Real.exp_lt_exp.2 ht
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (abs_nonneg _) (prob_nonneg k))
    (fun k => ?_) (summable_geometric_of_lt_one (r := 11 / 12) (by norm_num) (by norm_num))
  rw [abs_of_pos (Real.exp_pos _), show t * T k = k * t by simp [T, mul_comm], Real.exp_nat_mul]
  calc Real.exp t ^ k * prob k ≤ (11 / 10) ^ k * (5 / 6) ^ k := by
        gcongr
        · exact prob_nonneg k
        · exact prob_le k
    _ = (11 / 12) ^ k := by rw [← mul_pow]; norm_num

/-- The `n`-th cumulant: the `n`-th derivative at `0` of the cumulant generating function. -/
noncomputable def cumulant (n : ℕ) : ℝ := iteratedDeriv n (cgf T tossMeasure) 0

/-- The moment–cumulant recurrence, from differentiating `M' = K' M`. -/
lemma rawSum_succ_eq (n : ℕ) :
    rawSum (n + 1) = ∑ i ∈ range (n + 1), n.choose i * cumulant (i + 1) * rawSum (n - i) := by
  have hM : ∀ j, iteratedDeriv j (mgf T tossMeasure) 0 = rawSum j := fun j => by
    rw [iteratedDeriv_mgf_zero zero_mem_interior]; exact integral_pow j
  have hev : deriv (mgf T tossMeasure) =ᶠ[𝓝 0] deriv (cgf T tossMeasure) * mgf T tossMeasure := by
    filter_upwards [isOpen_interior.mem_nhds zero_mem_interior] with v hv
    have hpos := mgf_pos (X := T) (μ := tossMeasure) (interior_subset hv)
    rw [Pi.mul_apply, deriv_cgf hv, deriv_mgf hv, div_mul_cancel₀ _ hpos.ne']
  have hK : ContDiffAt ℝ n (deriv (cgf T tossMeasure)) 0 :=
    (analyticAt_cgf zero_mem_interior).deriv.contDiffAt
  have hm : ContDiffAt ℝ n (mgf T tossMeasure) 0 := (analyticAt_mgf zero_mem_interior).contDiffAt
  rw [← hM (n + 1), iteratedDeriv_succ', hev.iteratedDeriv_eq n, iteratedDeriv_mul hK hm]
  refine sum_congr rfl fun i _ => ?_
  rw [hM, cumulant, iteratedDeriv_succ']

/-- **Cumulants** (A302926): every cumulant of `T` is an even integer. -/
theorem cumulant_even (n : ℕ) : ∃ m : ℤ, Even m ∧ cumulant n = m := by
  choose a ha he using rawSum_even
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · exact ⟨0, by simp, by simp [cumulant]⟩
    · choose! c hc hc' using ih
      refine ⟨a (n + 1) - ∑ i ∈ range n, n.choose i * c (i + 1) * a (n - i), ?_, ?_⟩
      · refine Even.sub (by exact_mod_cast he (n + 1) (by omega)) (even_sum _ fun i hi => ?_)
        exact ((hc (i + 1) (by have := mem_range.1 hi; omega)).mul_left _).mul_right _
      · have h := rawSum_succ_eq n
        rw [sum_range_succ] at h
        simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, rawSum_zero,
          mul_one] at h
        push_cast
        rw [← ha (n + 1), h]
        have : ∑ i ∈ range n, (n.choose i : ℝ) * cumulant (i + 1) * rawSum (n - i)
            = ∑ i ∈ range n, (n.choose i : ℝ) * (c (i + 1) : ℝ) * (a (n - i) : ℝ) :=
          sum_congr rfl fun i hi => by
            rw [hc' (i + 1) (by have := mem_range.1 hi; omega), ha]
        rw [this]; ring

/-- All three statements together. -/
theorem two_heads_even (n : ℕ) (hn : 1 ≤ n) :
    (∃ m : ℕ, Even m ∧ moment T n tossMeasure = m) ∧
    (∃ m : ℤ, Even m ∧ centralMoment T n tossMeasure = m) ∧
    (∃ m : ℤ, Even m ∧ iteratedDeriv n (cgf T tossMeasure) 0 = m) :=
  ⟨moment_even n hn, centralMoment_even n hn, cumulant_even n⟩

end TwoHeads
