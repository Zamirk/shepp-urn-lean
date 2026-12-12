import RedCard.Voepel

/-!
# Standardized moments from raw moments

The finite-deck definitions use the total payout under Voepel's rule,
including stopping on ties. Scaling the payout by the square root of the
deck size leaves the standardized moments unchanged. The binomial theorem
then reduces their convergence to convergence of finitely many raw moments.
-/

noncomputable section
namespace RedCard
open Filter Real Topology

/-- Raw moment of the payout divided by the square root of the deck size. -/
def rawMoment (j m : ℕ) : ℝ :=
  payoffExpectation m m (fun u => (u / Real.sqrt ((m:ℝ)+m))^j)

/-- Central moment divided by the corresponding power of the standard
deviation. In particular order four gives ordinary kurtosis. -/
def stdMoment (j m : ℕ) : ℝ :=
  payoffExpectation m m (fun u =>
    ((u - payoffExpectation m m (fun v => v)) / Real.sqrt (voepelVariance m))^j)

/-- Convert a sequence of raw moments to a standardized moment. -/
def standardize (u : ℕ → ℝ) (j : ℕ) : ℝ :=
  (∑ i ∈ Finset.range (j+1), u i * (-u 1)^(j-i) * (j.choose i : ℝ)) /
    (Real.sqrt (u 2 - (u 1)^2))^j

/-- Constants factor out of the expectation of the final payoff. -/
theorem payoffExpectation_mul (r b : ℕ) (f : ℝ → ℝ) (c : ℝ) :
    payoffExpectation r b (fun u => f u * c) = payoffExpectation r b f * c := by
  induction r generalizing b f with
  | zero => simp only [payoffExpectation]
  | succ r ih =>
    induction b generalizing f with
    | zero => simp only [payoffExpectation]
    | succ b jh =>
      simp only [payoffExpectation]
      split
      · rw [ih (b+1) (fun u => f (1+u)), jh (fun u => f (u-1))]
        unfold drawAverage
        ring
      · rfl

theorem payoffExpectation_div (r b : ℕ) (f : ℝ → ℝ) (c : ℝ) :
    payoffExpectation r b (fun u => f u / c) = payoffExpectation r b f / c := by
  simp only [div_eq_mul_inv]
  exact payoffExpectation_mul _ _ _ _

/-- The expected value of a finite sum is the sum of the expected values. -/
theorem payoffExpectation_sum (r b : ℕ) (s : Finset ℕ) (f : ℕ → ℝ → ℝ) :
    payoffExpectation r b (fun u => ∑ i ∈ s, f i u) =
      ∑ i ∈ s, payoffExpectation r b (f i) := by
  induction r generalizing b f with
  | zero => simp only [payoffExpectation]
  | succ r ih =>
    induction b generalizing f with
    | zero => simp only [payoffExpectation]
    | succ b jh =>
      by_cases h : 0 < oneDraw r b
      · simp only [payoffExpectation, if_pos h]
        rw [ih (b+1) (fun i u => f i (1+u)), jh (fun i u => f i (u-1))]
        simp only [drawAverage, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      · simp only [payoffExpectation, if_neg h]

/-- Expand a central moment before taking its expectation. -/
theorem payoffExpectation_centered (r b : ℕ) (f : ℝ → ℝ) (c : ℝ) (j : ℕ) :
    payoffExpectation r b (fun u => (f u - c)^j) =
      ∑ i ∈ Finset.range (j+1),
        payoffExpectation r b (fun u => (f u)^i) * (-c)^(j-i) * (j.choose i : ℝ) := by
  have he (u : ℝ) : (f u - c)^j =
      ∑ i ∈ Finset.range (j+1), (f u)^i * (-c)^(j-i) * (j.choose i : ℝ) := by
    rw [sub_eq_add_neg, add_pow]
  simp_rw [he]
  rw [payoffExpectation_sum r b _ (fun i u => (f u)^i * (-c)^(j-i) * (j.choose i : ℝ))]
  apply Finset.sum_congr rfl
  intro i _
  rw [payoffExpectation_mul r b (fun u => (f u)^i * (-c)^(j-i)),
    payoffExpectation_mul r b (fun u => (f u)^i)]

/-- On a balanced deck the payoff equals the black surplus at the stop. -/
theorem rawMoment_eq_stopped (j m : ℕ) :
    rawMoment j m = stopped (fun r b => ((b:ℝ)-r)^j) m m / (Real.sqrt ((m:ℝ)+m))^j := by
  unfold rawMoment
  simp_rw [div_pow]
  rw [payoffExpectation_div m m (fun u => u^j), payoff_eq_stopped]
  simp only [sub_self, zero_add]

theorem rawMoment_mean (m : ℕ) :
    rawMoment 1 m = payoffExpectation m m (fun v => v) / Real.sqrt ((m:ℝ)+m) := by
  simp only [rawMoment, pow_one]
  exact payoffExpectation_div _ _ (fun v => v) _

/-- The variance of the scaled payout is the unscaled variance divided
by the square of the scale. -/
theorem rawMoment_variance (m : ℕ) :
    rawMoment 2 m - (rawMoment 1 m)^2 =
      voepelVariance m / (Real.sqrt ((m:ℝ)+m))^2 := by
  rw [rawMoment_eq_stopped, rawMoment_eq_stopped, voepelVariance_eq, urnVariance_eq]
  simp only [pow_one, stopped_mean, div_pow, sub_div]

/-- The normalized and unnormalized payouts yield the same result. -/
theorem stdMoment_eq (j m : ℕ) (hm : 0 < m) :
    stdMoment j m = standardize (fun i => rawMoment i m) j := by
  let s := Real.sqrt ((m:ℝ)+m)
  let μ := payoffExpectation m m (fun v => v)
  have hs : 0 < s := by unfold s; positivity
  have hscale : √(rawMoment 2 m - (rawMoment 1 m)^2) =
      √(voepelVariance m) / s := by
    rw [rawMoment_variance, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hs.le]
  have hid (u : ℝ) :
      ((u - μ) / √(voepelVariance m))^j =
        (u/s - rawMoment 1 m)^j / (√(rawMoment 2 m - (rawMoment 1 m)^2))^j := by
    rw [hscale, show rawMoment 1 m = μ/s from rawMoment_mean m, ← sub_div, ← div_pow,
      div_div_div_cancel_right₀ hs.ne']
  change payoffExpectation m m (fun u => ((u - μ) / √(voepelVariance m))^j) = _
  simp_rw [hid]
  rw [payoffExpectation_div m m (fun u => (u/s - rawMoment 1 m)^j),
      payoffExpectation_centered m m (fun u => u/s)]
  rfl

/-- At a positive limiting variance, standardization preserves componentwise
convergence of raw moments. -/
theorem tendsto_standardize (v : ℕ → ℕ → ℝ) (u : ℕ → ℝ)
    (h : ∀ i, Tendsto (fun m => v m i) atTop (𝓝 (u i)))
    (hv : 0 < u 2 - (u 1)^2) (j : ℕ) :
    Tendsto (fun m => standardize (v m) j) atTop (𝓝 (standardize u j)) := by
  unfold standardize
  apply Tendsto.div
  · apply tendsto_finsetSum
    intro i _
    exact ((h i).mul ((h 1).neg.pow (j-i))).mul tendsto_const_nhds
  · exact ((h 2).sub ((h 1).pow 2)).sqrt.pow j
  · exact pow_ne_zero j (Real.sqrt_pos.mpr hv).ne'

/-- The standardized moments converge whenever all scaled raw moments
converge and the limiting variance is positive. -/
theorem std_limit (u : ℕ → ℝ) (h : ∀ j, Filter.Tendsto (rawMoment j) Filter.atTop (𝓝 (u j)))
    (hv : 0 < u 2 - (u 1)^2) (j : ℕ) :
    Filter.Tendsto (stdMoment j) Filter.atTop (𝓝 (standardize u j)) := by
  apply (tendsto_standardize (fun m i => rawMoment i m) u h hv j).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  exact (stdMoment_eq j m hm).symm

end RedCard
