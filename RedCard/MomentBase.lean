import RedCard.Conserved
import RedCard.VarianceGap
import RedCard.VarianceAlgebra

/-! The contact coefficients are indexed one below the moment order.
They avoid denominators at the stopping point. -/
noncomputable section
namespace RedCard

def contactCoef (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | j+2 => a^2 * (contactCoef a (j+1) + ((j:ℝ)+1)*contactCoef a j)

theorem contactCoef_pos {a : ℝ} (ha : IsContact a) (j : ℕ) :
    0 < contactCoef a j := by
  induction j using Nat.twoStepInduction with
  | zero => norm_num [contactCoef]
  | one => norm_num [contactCoef]
  | more j h₀ h₁ =>
    rw [contactCoef]
    have := ha.1
    positivity

end RedCard
