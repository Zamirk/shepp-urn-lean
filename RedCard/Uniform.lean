import RedCard.Boundary
import RedCard.Comparison
import RedCard.Gap

/-! Uniform comparison on an expanding band of states. -/
noncomputable section
namespace RedCard
open Real

private theorem red_axis (A e K a : ℝ) (r : ℕ) (hr : 16 < (r:ℝ)) (ha : IsContact a)
    (hA : 5 ≤ A) (he : 0 < e) (he' : e ≤ 1/100) (hK : 16 ≤ K) :
    |D (1-a^2) r 0| ≤ K * barrier A e r 0 := by
  have ht : 1 ≤ (r:ℝ) := by linarith
  have hl := wt_lower he he' ht
  have hw : 0 < wt e r := wt_pos (by linarith)
  have hs : 1 ≤ √(r:ℝ) := Real.one_le_sqrt.mpr ht
  have hbar : 1/16 ≤ barrier A e r 0 := by
    unfold barrier
    rw [H_zero, Nat.cast_zero, add_zero]
    calc
      _ = 1/(r:ℝ) * ((r:ℝ)/16) := by
        have hp : (0:ℝ)<r := by linarith
        field_simp
      _ ≤ wt e r * ((r:ℝ)/16) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) hw.le
  have hV : V r 0 = 0 := by cases r <;> simp [V]
  rw [D, hV, H_zero, mul_one, zero_sub, abs_neg, abs_le]
  have h0 := ha.1
  have h1 := ha.2.1
  have hk : 1 ≤ K * barrier A e r 0 := by nlinarith
  constructor <;> nlinarith

/-- Uniform power saving for every contact parameter. -/
theorem tube_estimate {a : ℝ} (ha : IsContact a) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1/100 ∧ ∃ B : ℝ, 0 < B ∧
    ∀ n : ℕ, 1 ≤ n → ∀ r b : ℕ, n ≤ r+b → |(b:ℝ)-r| ≤ √n/2+2 →
      |D (1-a^2) r b| ≤ B*(n:ℝ)^(-e) := by
  obtain ⟨C,hC,bd⟩ := boundary_data ha
  obtain ⟨F,hF,sm⟩ := small_constant (l:=1-a^2)
  let A := C+2
  let e := 1/(1024*A)
  let K := F+C+16
  have hA : 5 ≤ A := by unfold A; linarith
  have hA0 : 0 < A := by linarith
  have he : 0 < e := by unfold e; positivity
  have he' : e ≤ 1/100 := by unfold e; rw [div_le_iff₀ (by positivity)]; linarith
  have heA : A*e ≤ 1/1024 := by unfold e; field_simp; norm_num
  have hK : 16 ≤ K := by unfold K; linarith
  have hK0 : 0 < K := by linarith
  let E (r b : ℕ) := K * barrier A e r b
  have lower (r b : ℕ) (ht : 1 ≤ (r+b:ℝ)) (hx : (b:ℝ)-r ≤ 3*√(r+b:ℝ)) :
      K / √(r+b:ℝ) ≤ E r b := by
    have hu := (bd r b ht hx).1
    rw [show K / √(r+b:ℝ) = K * (1 / √(r+b:ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left (barrier_lower A e r b he he' ht
      (by unfold A; linarith) hx) hK0.le
  have upper (r b : ℕ) (ht : 1 ≤ (r+b:ℝ)) (hx : (b:ℝ)-r ≤ 3*√(r+b:ℝ)) :
      C / √(r+b:ℝ) ≤ E r b :=
    le_trans (div_le_div_of_nonneg_right (by unfold K; linarith)
      (Real.sqrt_nonneg _)) (lower r b ht hx)
  have hsmall : ∀ r b : ℕ, 1 ≤ (r+b:ℝ) → (r+b:ℝ) ≤ 16 →
      (b:ℝ)-r ≤ 3*√(r+b:ℝ) → |D (1-a^2) r b| ≤ E r b := by
    intro r b ht hu hx
    apply (sm r b ht hu).trans
    exact le_trans (div_le_div_of_nonneg_right (by unfold K; linarith)
      (Real.sqrt_nonneg _)) (lower r b ht hx)
  have htop : ∀ r b : ℕ, 16 < (r+b:ℝ) → (b:ℝ)-r ≤ 3*√(r+b:ℝ) →
      (b:ℝ)-r-(1-a^2)*H r b ≤ E r b := by
    intro r b ht hx
    have hp : 1 ≤ (r+b:ℝ) := by linarith
    exact (bd r b hp hx).2.1.trans (upper r b hp hx)
  have hbot : ∀ r b : ℕ, 16 < (r+b:ℝ) → a*√(r+b:ℝ) ≤ (b:ℝ)-r →
      (b:ℝ)-r ≤ a*√(r+b:ℝ)+2 → (1-a^2)*H r b-((b:ℝ)-r) ≤ E r b := by
    intro r b ht hx hy
    have hp : 1 ≤ (r+b:ℝ) := by linarith
    have hz : (b:ℝ)-r ≤ 3*√(r+b:ℝ) := by nlinarith [Real.one_le_sqrt.mpr hp, ha.2.1]
    exact ((bd r b hp hz).2.2 hx hy).trans (upper r b hp hz)
  have hstep : ∀ r b : ℕ, (b:ℝ)-r ≤ 2*√(r+b+2:ℝ) →
      ((r+1 : ℝ)*E r (b+1) + (b+1 : ℝ)*E (r+1) b)/(r+b+2 : ℝ) ≤ E (r+1) (b+1) := by
    intro r b hx
    have hs := barrier_super A e r b hA0.le he he' heA hx
    apply le_trans _ (mul_le_mul_of_nonneg_left hs hK0.le)
    unfold E
    exact le_of_eq (by ring)
  refine ⟨e,he,he',K*(A+1),by positivity,?_⟩
  intro n hn r b ht hx
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (n:ℝ) ≤ r+b := by exact_mod_cast ht
  have ht1 := hn1.trans hn2
  have hs := Real.sqrt_le_sqrt hn2
  have ha0 := ha.large
  have hx1 := abs_le.mp hx
  have hs1 := Real.one_le_sqrt.mpr ht1
  have hx' : |(b:ℝ)-r| ≤ 3*√(r+b:ℝ) := by linarith
  have hxa : (b:ℝ)-r ≤ a*√(r+b:ℝ)+2 := by nlinarith [hx1.2]
  obtain ⟨hi,hj⟩ := compare_game a (1-a^2) ha.1 ha.2.1 E hsmall
    (fun r hr => red_axis A e K a r hr ha hA he he' hK) htop hbot hstep r b ht1
  have hle : |D (1-a^2) r b| ≤ E r b :=
    abs_le.mpr ⟨by linarith [hj hxa], hi (abs_le.mp hx').2⟩
  apply hle.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hK0.le
  refine (barrier_upper A e r b (by linarith) (abs_le.mp hx').1).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
    (by linarith) hn2 (by linarith)) (by positivity)

end RedCard
