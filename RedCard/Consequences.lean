import RedCard.HigherMoments

/-! Two consequences of the moment limits.
The variance remains bounded for a fixed strict red majority.
The balanced limiting third standardized moment is strictly positive.
-/
noncomputable section
namespace RedCard
open Filter Real Topology

/-- At every fixed strict red majority the variance of the actual
winnings tends to a finite positive constant. Its value is also
the limit of the variances from the independent-colour mixtures. -/
theorem majority_variance (k₁ k₂ : ℕ) (hk : 1 ≤ k₁) (hs : k₁ < k₂) :
    ∃ v : ℝ, 0 < v ∧
      Tendsto (fun m : ℕ =>
        let μ := payoffExpectation (k₂*m) (k₁*m) (fun u => u)
        payoffExpectation (k₂*m) (k₁*m) (fun u => (u - μ)^2)) atTop (𝓝 v) ∧
      Tendsto (fun k : ℕ => prefixMoment k₁ k₂ 2 k - (prefixMoment k₁ k₂ 1 k)^2)
        atTop (𝓝 v) := by
  choose u hu hv using (fun j => biased_raw j k₂ k₁ hk hs)
  refine ⟨_, surplus_variance k₂ k₁ hk hs u hu, ?_, (hv 2).sub ((hv 1).pow 2)⟩
  simp only [payoff_variance_surplus]
  exact (hu 2).sub ((hu 1).pow 2)

private theorem third_formula {a : ℝ} (ha : IsContact a) :
    standardize (limitingRaw a) 3 =
      (1-a^2) * √(π/2) * (a^2*(a^2-1/2)-varianceRate a) /
        (√(varianceRate a/2))^3 := by
  have ha0 := ha.1
  have h3 : limitingRaw a 3 = a^2*(1-a^2)*√(π/2)/2 := by
    norm_num [limitingRaw, initialCoef, contactCoef]
    field_simp
    ring
  have h1 : limitingRaw a 1 = (1-a^2)*√(π/2) := by
    norm_num [limitingRaw, initialCoef, contactCoef]
  have h2 : limitingRaw a 2 = a^2*(1-a^2) := by
    norm_num [limitingRaw, initialCoef, contactCoef]
  have hsq := Real.sq_sqrt (by positivity : 0 ≤ π/2)
  have he : limitingRaw a 2 - (limitingRaw a 1)^2 = varianceRate a / 2 := by
    rw [h1,h2,mul_pow,hsq,varianceRate]
    ring
  rw [standardize, he]
  congr 1
  norm_num [Finset.sum_range_succ, Nat.choose, h1, h2, h3,
    show limitingRaw a 0 = 1 from rfl, varianceRate]
  rw [← Real.sqrt_div (by positivity : 0 ≤ π)]
  linear_combination 2 * (1-a^2)^3 * √(π/2) * hsq

/-- The balanced skewness converges to a number in (0.0369, 0.0371).
In particular its limit differs from the Gaussian third moment. -/
theorem balanced_skewness :
    ∃ s : ℝ, 0.0369 < s ∧ s < 0.0371 ∧
      Tendsto (fun m : ℕ => stdPayoff 3 m m) atTop (𝓝 s) := by
  obtain ⟨a,ha,_,h⟩ := voepel_balanced
  refine ⟨_, ?_, ?_, h 3⟩
  all_goals rw [third_formula ha]
  all_goals
    obtain ⟨hl,hu⟩ := contact_interval ha
    obtain ⟨vl,vu⟩ := variance_digits ha
    have al : 0.7054706 ≤ a^2 := by nlinarith
    have au : a^2 ≤ 0.7054724 := by nlinarith [ha.1]
    have sl : 1.25331 ≤ √(π/2) := by
      apply Real.le_sqrt_of_sq_le
      linarith [Real.pi_gt_d6]
    have su : √(π/2) ≤ 1.25332 := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by norm_num, by linarith [Real.pi_lt_d6]⟩
    have dl : 0.26743 ≤ √(varianceRate a / 2) := by
      apply Real.le_sqrt_of_sq_le
      linarith
    have du : √(varianceRate a / 2) ≤ 0.267433 := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by norm_num, by linarith⟩
    have dp : 0 < (√(varianceRate a / 2))^3 :=
      pow_pos (by linarith) _
  · rw [lt_div_iff₀ dp]
    have am : 0.144953 ≤ a^2 * (a^2-1/2) := by
      nlinarith only [al, sq_nonneg (a^2 - 0.7054706)]
    have ml := mul_le_mul (show 0.2945276 ≤ 1-a^2 by linarith) sl
      (by norm_num) (by linarith)
    have hm := mul_le_mul ml
      (show 0.001913 ≤ a^2*(a^2-1/2)-varianceRate a by linarith)
      (by norm_num) (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
    linarith only [hm, pow_le_pow_left₀ (Real.sqrt_nonneg _) du 3]
  · rw [div_lt_iff₀ dp]
    have bm : a^2 * (a^2-1/2) ≤ 0.144956 := by
      nlinarith only [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr au), al, au]
    have mu := mul_le_mul (show 1-a^2 ≤ 0.2945294 by linarith) su
      (Real.sqrt_nonneg _) (by norm_num)
    have hn := mul_le_mul_of_nonneg_left
      (show a^2*(a^2-1/2)-varianceRate a ≤ 0.001918 by linarith)
      (mul_nonneg (show 0 ≤ 1-a^2 by linarith) (Real.sqrt_nonneg (π/2)))
    linarith only [hn, mu, pow_le_pow_left₀ (by norm_num) dl 3]

end RedCard
