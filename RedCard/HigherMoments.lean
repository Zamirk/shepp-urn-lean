import RedCard.CutComparison
import RedCard.MomentLimit
import RedCard.PositiveVariance

/-!
# Voepel Problem 3.1

The negative and positive counts in Voepel's order are k₁m and k₂m.
Our functions take the positive count first. A single sequence of
constants describes all fixed standardized moments for each pair of
multipliers. The theorem supplies an independent specification of that
sequence in each case.
-/
noncomputable section
namespace RedCard
open Filter Real Topology

/-- At fixed negative and positive multipliers, take the expectation
over the binomial distribution of k independent colours. The function
inside the mixture is the exact raw surplus moment of that small urn. -/
def prefixMoment (k₁ k₂ j k : ℕ) : ℝ :=
  independentCut (atOrder j) k k₂ k₁

/-- Every standardized moment of the original payout has a limit.
For equal counts the constants come from two recurrences. In the strict
case they are the limits of explicit finite binomial mixtures.
The third argument of stdPayoff is the negative count. -/
theorem voepel_3_1 (k₁ k₂ : ℕ) (hk : 1 ≤ k₁) (hle : k₁ ≤ k₂) :
    ∃ u : ℕ → ℝ, 0 < u 2 - (u 1)^2 ∧
      (k₁ = k₂ → ∃ a : ℝ, IsContact a ∧ u = limitingRaw a) ∧
      (k₁ < k₂ → ∀ i : ℕ, Tendsto (prefixMoment k₁ k₂ i) atTop (𝓝 (u i))) ∧
      ∀ j : ℕ, Tendsto (fun m : ℕ => stdPayoff j (k₂*m) (k₁*m)) atTop
        (𝓝 (standardize u j)) := by
  rcases hle.eq_or_lt with he|hs
  · subst k₂
    obtain ⟨a,ha,_,h⟩ := voepel_balanced
    refine ⟨limitingRaw a,limitingRaw_variance ha,fun _ => ⟨a,ha,rfl⟩,
      fun hlt => (Nat.lt_irrefl _ hlt).elim,?_⟩
    intro j
    have hm : Tendsto (fun m : ℕ => k₁*m) atTop atTop :=
      tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m hk) tendsto_id
    exact (h j).comp hm
  · choose u hu hv using (fun j => biased_raw j k₂ k₁ hk hs)
    exact ⟨u,surplus_variance k₂ k₁ hk hs u hu,fun he => (hs.ne he).elim,
      fun _ => hv,surplus_std_limit k₂ k₁ hk hs u hu⟩

end RedCard
