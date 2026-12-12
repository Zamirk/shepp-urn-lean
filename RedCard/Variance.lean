import RedCard.VarianceEstimate
import RedCard.VarianceGap
import RedCard.VarianceAlgebra
import RedCard.Uniform
import RedCard.Stopped

/-!
# Variance of the optimally stopped balanced urn

Voepel, *Experimental Results and Generalizations for the Stopping Problem
of Shepp's Urn*, Eq. (2.3) and Problem 3.2. The parameter m counts pairs.
Red pays +1 and black pays -1. On a tie the player stops.
-/
noncomputable section
namespace RedCard
open Filter Real Topology

/-- Starting with m of each colour, at a stop with i reds and j blacks the
payoff is (m-i) - (m-j) = j-i. Take its squared deviation from its own mean. -/
def urnVariance (m : ℕ) : ℝ :=
  let μ := stopped (fun i j => (j:ℝ)-i) m m
  stopped (fun i j => (((j:ℝ)-i)-μ)^2) m m

theorem urnVariance_eq (m : ℕ) :
    urnVariance m = stopped (fun i j => ((j:ℝ)-i)^2) m m - (V m m)^2 := by
  unfold urnVariance
  rw [stopped_mean]
  dsimp only
  rw [stopped_centered]
  ring

/-- After averaging the pointwise estimate, only the comparison error
at the initial deck remains. The other stopped terms are exact. -/
theorem balanced_second_moment {a : ℝ} (ha : IsContact a) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ m : ℕ, 1 ≤ m →
      |stopped (fun r b => ((b:ℝ)-r)^2) m m - (a^2*(1-a^2))*((m:ℝ)+m)| ≤
        (100*K*(m:ℝ)^(3/4:ℝ))*(K - D (1-a^2) m m) := by
  obtain ⟨K,hK,gap⟩ := variance_gap ha
  refine ⟨K,hK,?_⟩
  intro m hm
  rw [← quarter_power, show K - D (1-a^2) m m =
      K + (1-a^2)*H m m - V m m by unfold D; ring]
  apply stopped_bound
  intro r b ht hr hx
  obtain ⟨hR,hg⟩ := gap r b hr hx
  have hw : 1 ≤ √(√m) := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (by exact_mod_cast hm))
  have hs : √(r+b:ℝ) ≤ 2*(√(√m))^2 := by
    rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hh : (r:ℝ)+b ≤ (m:ℝ)+m := by exact_mod_cast ht
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hb := variance_algebra ha.1 ha.2.1 hK hw (Real.sqrt_nonneg _) hs
    (sub_nonneg.mpr (Nat.cast_le.mpr hr)) hx hR hg
  rw [Real.sq_sqrt (by positivity : 0 ≤ (r+b:ℝ))] at hb
  exact hb

/-- A single error constant works for every nonempty balanced deck. -/
theorem variance_bound {a : ℝ} (ha : IsContact a) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      |urnVariance m - varianceRate a * m| ≤ C * (m:ℝ)^(3/4:ℝ) := by
  obtain ⟨K,hK,hsecond⟩ := balanced_second_moment ha
  obtain ⟨e,he,_,B,hB,tube⟩ := tube_estimate ha
  have hk : 0 < K := by linarith
  have hl : 0 ≤ 1 - a^2 := by nlinarith [ha.1,ha.2.1]
  refine ⟨100*K*(K+B) + (B*(B+6)+2), by positivity, ?_⟩
  intro m hm
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hD : |D (1-a^2) m m| ≤ B :=
    (tube m hm m m (by omega) (by rw [sub_self,abs_zero]; positivity)).trans
      (mul_le_of_le_one_right hB.le (Real.rpow_le_one_of_one_le_of_nonpos hm' (by linarith)))
  have hb := square_mean_bound hl (by nlinarith) hB m hm hD
  have hp : √m ≤ (m:ℝ)^(3/4:ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hm' (by norm_num)
  have hc : K - D (1-a^2) m m ≤ K + B := by linarith [(abs_le.mp hD).1]
  have h₁ := (hsecond m hm).trans (mul_le_mul_of_nonneg_left hc (by positivity))
  have h₂ := hb.trans (mul_le_mul_of_nonneg_left hp (by positivity))
  rw [urnVariance_eq, varianceRate]
  rw [show ∀ x y : ℝ, x - y - (2*a^2*(1-a^2)-π*(1-a^2)^2)*m =
      (x - (a^2*(1-a^2))*((m:ℝ)+m)) - (y - π*(1-a^2)^2*m) by intros; ring]
  exact (abs_sub ..).trans ((add_le_add h₁ h₂).trans (le_of_eq (by ring)))

theorem variance_limit {a : ℝ} (ha : IsContact a) :
    Tendsto (fun m : ℕ => urnVariance m / m) atTop (𝓝 (varianceRate a)) := by
  obtain ⟨_,_,h⟩ := variance_bound ha
  exact limit_of_variance_bound h

/-- Voepel's Problem 3.2. The limiting variance per pair is positive,
and the error in the unscaled variance is O(m^(3/4)). -/
theorem voepel_3_2 :
    ∃ a : ℝ, IsContact a ∧ (∀ b : ℝ, IsContact b → b = a) ∧
      (0.143038 < varianceRate a ∧ varianceRate a < 0.143040) ∧
      Tendsto (fun m : ℕ => urnVariance m / m) atTop (𝓝 (varianceRate a)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
        |urnVariance m - varianceRate a * m| ≤ C * (m:ℝ)^(3/4:ℝ) := by
  obtain ⟨a,ha,hu⟩ := existsUnique_contact
  exact ⟨a,ha,hu,variance_digits ha,variance_limit ha,variance_bound ha⟩

end RedCard
