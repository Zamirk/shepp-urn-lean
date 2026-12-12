import RedCard.Control
import RedCard.Decay

/-! A decaying supersolution for the error in the optimal stopping problem.
This replaces the survival estimate and central limit theorem in the informal proof.
The comparison is only needed below a fixed square-root boundary. -/
noncomputable section
namespace RedCard
open Real

def barrier (A e : ℝ) (r b : ℕ) : ℝ :=
  wt e (r+b : ℝ) * (A * √(r+b : ℝ) - H r b - ((b:ℝ)-r)/16)

private theorem drift (A e t x y : ℝ)
    (ht : 2 ≤ t) (hA : 0 ≤ A) (he : 0 < e) (he' : e ≤ 1/100)
    (heA : A*e ≤ 1/1024) (hx : x ≤ 2*√t)
    (hy : 0 ≤ y) (hl : -√t/4 ≤ x → √t/4 ≤ y) :
    wt e (t-1) * (A * √(t-1) - y - (x - x/t)/16) ≤
    wt e t * (A * √t - y - x/16) := by
  obtain ⟨hlc,huc,hq⟩ := wt_ratio he he' ht
  have ht0 : 0 < t := by linarith
  have hs : 0 < √t := by positivity
  have hw : 0 < wt e (t-1) := wt_pos (by linarith)
  have h := drift_scalar hs hy hlc huc hq heA hA hx hl
  have hk := mul_le_mul_of_nonneg_left h hw.le
  rw [← sub_nonneg]
  apply nonneg_of_mul_nonneg_right _ ht0
  convert sub_nonneg.mpr hk using 1
  field_simp
  ring

private theorem expected_barrier (A e : ℝ) (r b : ℕ) (u v t x : ℝ)
    (hu : u = r+1) (hv : v = b+1) (ht : t = u+v) (hx : x = v-u) :
    (u * barrier A e r (b+1) + v * barrier A e (r+1) b) / t =
    wt e (t-1) * (A * √(t-1) - H (r+1) (b+1) - (x-x/t)/16) := by
  unfold barrier
  push_cast
  rw [show (r:ℝ)+(b+1) = t-1 by linarith, show (r:ℝ)+1+b = t-1 by linarith,
      H_harmonic, show (r:ℝ)+b+2 = t by linarith]
  have ht0 : 0 < t := by have := Nat.cast_nonneg (α:=ℝ) r; have := Nat.cast_nonneg (α:=ℝ) b; linarith
  field_simp
  rw [hx, ht, hu, hv]
  ring

theorem barrier_super (A e : ℝ) (r b : ℕ) (hA : 0 ≤ A)
    (he : 0 < e) (he' : e ≤ 1/100) (heA : A*e ≤ 1/1024)
    (hx : (b:ℝ)-r ≤ 2*√((r:ℝ)+b+2)) :
    ((r+1 : ℝ) * barrier A e r (b+1) + (b+1 : ℝ) * barrier A e (r+1) b) /
      (r+b+2 : ℝ) ≤ barrier A e (r+1) (b+1) := by
  rw [expected_barrier _ _ _ _ _ _ _ ((b:ℝ)-r) rfl rfl (by ring) (by ring)]
  conv_rhs => unfold barrier
  push_cast
  rw [show (r:ℝ)+1+(b+1)=r+b+2 by ring, show (b:ℝ)+1-(r+1)=b-r by ring]
  have ht : (2:ℝ) ≤ (r:ℝ)+b+2 := by norm_num; positivity
  refine drift _ _ _ _ _ ht hA he he' heA hx (H_pos _ _).le ?_
  exact H_lower_central _ _ _ _ (by push_cast; ring) (by push_cast; ring) (by linarith)

theorem barrier_lower (A e : ℝ) (r b : ℕ) (he : 0 < e) (he' : e ≤ 1/100)
    (ht : 1 ≤ (r+b:ℝ))
    (hH : H r b ≤ (A-2)*√(r+b : ℝ)) (hx : (b:ℝ)-r ≤ 3*√(r+b : ℝ)) :
    1 / √(r+b:ℝ) ≤ barrier A e r b := by
  have hp : (0:ℝ) < r+b := by linarith
  have h := wt_lower he he' ht
  have hw : 0 < wt e (r+b : ℝ) := wt_pos hp
  have hs := Real.sqrt_pos.mpr hp
  change _ ≤ wt e (r+b : ℝ) * _
  calc
    _ = 1 / (r+b : ℝ) * √(r+b:ℝ) := by field_simp; nlinarith [Real.sq_sqrt hp.le]
    _ ≤ wt e (r+b : ℝ) * √(r+b:ℝ) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hw.le

theorem barrier_upper (A e : ℝ) (r b : ℕ)
    (ht : 0 < (r+b : ℝ)) (hx : -(3*√(r+b:ℝ)) ≤ (b:ℝ)-r) :
    barrier A e r b ≤ (A+1) * (r+b:ℝ)^(-e) := by
  have hw : 0 < wt e (r+b : ℝ) := wt_pos ht
  have hs := Real.sqrt_pos.mpr ht
  apply (mul_le_mul_of_nonneg_left (show A * √(r+b:ℝ) - H r b - ((b:ℝ)-r)/16 ≤
      (A+1) * √(r+b:ℝ) by linarith [H_pos r b]) hw.le).trans_eq
  unfold wt
  field_simp

end RedCard
