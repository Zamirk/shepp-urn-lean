import RedCard.Premium
import RedCard.Consequences
import RedCard.HigherMoments
import RedCard.Voepel
import RedCard.Main
import RedCard.Recurrence

/-! Entry point. Complete statement using the public recurrence. -/
namespace RedCard
open Real

/-- Two quantitative error estimates with a common, strictly positive exponent.
The constants and cutoff may depend on the fixed signed offset d. -/
theorem card_game :
    ∃ a : ℝ, IsContact a ∧ (∀ b : ℝ, IsContact b → b = a) ∧
    (0.70547 < a^2 ∧ a^2 < 0.70548) ∧
    ∃ e : ℝ, 0 < e ∧ e ≤ 1/100 ∧ ∀ d : ℤ,
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 ≤ (n:ℤ)+d ∧
      |gameValue ((n:ℤ)+d).toNat n - (1-a^2)*√π*√n - a^2*d| ≤ K*(n:ℝ)^(-e) ∧
      |gameValue ((n:ℤ)+d).toNat n - gameValue n n - a^2*d -
        (1-a^2)*√π*((d:ℝ)^2 + d)/(4*√n)| ≤ K*(n:ℝ)^(-e)/√n := by
  obtain ⟨a,ha,hu⟩ := existsUnique_contact
  refine ⟨a,ha,hu,cents ha,?_⟩
  simpa only [game_eq_gameValue] using signed_expansion ha

end RedCard
