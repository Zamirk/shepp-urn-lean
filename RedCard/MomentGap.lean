import RedCard.MomentBase

/-!
# Pointwise comparison for all positive orders

On the stopping strip let x be the payoff, t the remaining deck size and
R the shifted residual K + (1-a²)H - x. The variance estimate controls
the distance from the contact curve. In the recurrence for the next order,
the only new error is proportional to x² - a²(t+j+2).
-/

noncomputable section
namespace RedCard
open Real

/-- Here w is the fourth root of the initial number of pairs. -/
private lemma contact_square {a K w s x R : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hk : 1 ≤ K) (hw : 1 ≤ w) (hs : 0 ≤ s) (hs' : s ≤ 2*w^2)
    (hx : 0 ≤ x) (hx' : x ≤ 4*s) (hr : 1 ≤ R)
    (hd : (x-a*s)^2 ≤ K*s*R) :
    |x^2 - a^2*s^2| ≤ 20*K*w*w^2*R := by
  have hr0 : 0 < R := by linarith
  have hk0 : 0 < K := by linarith
  have hw0 : 0 < w := by linarith
  have hgap : |x-a*s| ≤ 2*K*w*R := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    have h1 : 1 ≤ K*R := hk.trans (le_mul_of_one_le_right hk0.le hr)
    have h2 : K*R ≤ 2*(K*R)^2 := by nlinarith only [h1]
    calc
      (x-a*s)^2 ≤ K*s*R := hd
      _ ≤ K*(2*w^2)*R := by gcongr
      _ = 2*w^2*(K*R) := by ring
      _ ≤ 2*w^2*(2*(K*R)^2) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (2*K*w*R)^2 := by ring
  have hsum : x+a*s ≤ 10*w^2 := by
    linarith only [hx', hs', mul_le_mul_of_nonneg_right ha'.le hs]
  rw [show x^2 - a^2*s^2 = (x-a*s)*(x+a*s) by ring, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ x+a*s)]
  exact (mul_le_mul hgap hsum (by positivity) (by positivity)).trans_eq (by ring)

/-- Constant for the next order. The first two terms propagate the previous
two errors. The last term controls the displacement from the contact curve. -/
private def nextBound (j : ℕ) (q c K C D : ℝ) : ℝ :=
  q * 8 * D + ((j : ℝ)+1) * q^2 * (2 + (j+2 : ℝ)) * C +
    ((j : ℝ)+1) * q * c * 8^(j+1) * (20*K + q*(j+2 : ℝ))

private lemma propagate (j : ℕ) {q c K C D w p t x R A B : ℝ}
    (hq : 0 < q) (hc : 0 < c) (hk : 1 ≤ K)
    (hw : 1 ≤ w) (hp : 1 ≤ p) (hr : 1 ≤ R)
    (ht : 0 ≤ t) (ht' : t ≤ 2*p^2) (hx : 0 ≤ x) (hx' : x ≤ 8*p)
    (hd : |x^2 - q*t| ≤ 20*K*w*p*R)
    (hA : |A| ≤ C*w*p^j*R) (hB : |B| ≤ D*w*p^(j+1)*R) :
    |q*x*B + ((j:ℝ)+1)*q^2*(t+(j+2 : ℝ))*A +
      ((j:ℝ)+1)*q*c*x^(j+1)*(x^2-q*(t+(j+2 : ℝ)))| ≤
      nextBound j q c K C D * w * p^(j+2) * R := by
  have hp0 : 0 < p := by linarith
  have hw0 : 0 < w := by linarith
  have hR0 : 0 < R := by linarith
  have hK0 : 0 < K := by linarith
  let u := (j : ℝ)+1
  let v := (j : ℝ)+2
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  have htime : t+v ≤ (2+v)*p^2 := by
    linarith only [ht', le_mul_of_one_le_right hv.le (one_le_pow₀ hp (n:=2))]
  have hgap : |x^2 - q*(t+v)| ≤ (20*K+q*v)*w*p*R := by
    rw [mul_add q t v, ← sub_sub]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos (by positivity : 0 < q*v)]
    have h1 : 1 ≤ w*p*R := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hw hp) hr
    linarith only [hd, le_mul_of_one_le_right (by positivity : 0 ≤ q*v) h1]
  have first : |q*x*B| ≤ (q*8*D)*w*p^(j+2)*R := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ q*x)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hx' hq.le) hB
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have second : |u*q^2*(t+v)*A| ≤ (u*q^2*(2+v)*C)*w*p^(j+2)*R := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ u*q^2*(t+v))]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left htime (by positivity : 0 ≤ u*q^2))
      hA (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have last : |u*q*c*x^(j+1)*(x^2-q*(t+v))| ≤
      (u*q*c*8^(j+1)*(20*K+q*v))*w*p^(j+2)*R := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ u*q*c*x^(j+1))]
    have hpow := pow_le_pow_left₀ hx hx' (j+1)
    rw [mul_pow] at hpow
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ u*q*c))
      hgap (abs_nonneg _) (by positivity)).trans_eq (by ring)
  refine (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans
    (add_le_add first second)) last).trans_eq ?_)
  unfold nextBound u v
  ring

private def discrepancy (a : ℝ) (j r b : ℕ) :=
  contactCoef a j * ((b:ℝ)-r)^(j+1) - (a^2)^j * (1-a^2) * conserved (j+1) r b

private lemma discrepancy_step (a : ℝ) (j r b : ℕ) :
    discrepancy a (j+2) r b =
      a^2*((b : ℝ)-r)*discrepancy a (j+1) r b +
      ((j:ℝ)+1)*(a^2)^2*((r+b:ℝ)+(j+2 : ℝ))*discrepancy a j r b +
      ((j:ℝ)+1)*a^2*contactCoef a j*((b:ℝ)-r)^(j+1)*
        (((b:ℝ)-r)^2-a^2*((r+b:ℝ)+(j+2 : ℝ))) := by
  unfold discrepancy
  rw [contactCoef.eq_3 a j, conserved.eq_4 r b j]
  ring

private lemma root_bound {p t : ℝ} (hp : 1 ≤ p) (ht : t ≤ 2*p^2) :
    √t ≤ 2*(√p)^2 := by
  have hp0 : 0 ≤ p := by linarith
  rw [Real.sq_sqrt hp0]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg p]⟩

/-- Order two uses the variance comparison with a correction of one in M₂. -/
private lemma second_order {a K p t x h : ℝ} (ha : IsContact a)
    (hk : 1 ≤ K) (hp : 1 ≤ p) (ht : 0 ≤ t) (ht' : t ≤ 2*p^2)
    (hx : 0 ≤ x) (hx' : x ≤ 4*√t) (hr : 1 ≤ K+(1-a^2)*h-x)
    (hd : (x-a*√t)^2 ≤ K*√t*(K+(1-a^2)*h-x)) :
    |x^2-a^2*(1-a^2)*(x*h+(t+1))| ≤
      (100*K+1)*√p*p*(K+(1-a^2)*h-x) := by
  have hw := Real.one_le_sqrt.mpr hp
  have hv := variance_algebra ha.1 ha.2.1 hk hw (sqrt_nonneg _) (root_bound hp ht')
    hx hx' hr hd
  rw [Real.sq_sqrt ht, pow_succ (√p) 2, Real.sq_sqrt (by linarith : 0 ≤ p)] at hv
  have hq : |a^2*(1-a^2)| ≤ 1 := by
    have h1 : a^2 ≤ 1 := by nlinarith [ha.1, ha.2.1]
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg a) (sub_nonneg.mpr h1))]
    exact (mul_le_of_le_one_right (sq_nonneg a) (sub_le_self _ (sq_nonneg a))).trans h1
  have hex : 1 ≤ √p*p*(K+(1-a^2)*h-x) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hw hp) hr
  rw [show x^2-a^2*(1-a^2)*(x*h+(t+1)) =
    x^2-a^2*(1-a^2)*(t+x*h) - a^2*(1-a^2) by ring]
  exact (abs_sub _ _).trans ((add_le_add hv (hq.trans hex)).trans_eq (by ring))

/-- Uniform comparison between a positive power of the stopped surplus and
the conserved quantity of that order. The same residual controls all orders. -/
theorem moment_gap {a : ℝ} (ha : IsContact a) (j : ℕ) :
    ∃ K C : ℝ, 1 ≤ K ∧ 0 < C ∧ ∀ (m r b : ℕ), 1 ≤ m → r+b ≤ m+m →
      r ≤ b → (b:ℝ)-r ≤ 4*√(r+b:ℝ) →
      |contactCoef a j * ((b:ℝ)-r)^(j+1) - (a^2)^j*(1-a^2)*conserved (j+1) r b| ≤
        C * √(√m) * (√m)^j * (K + (1-a^2)*H r b - ((b:ℝ)-r)) := by
  obtain ⟨K,hK,hgap⟩ := variance_gap ha
  have hK0 : 0 < K := by linarith
  let R (r b : ℕ) := K + (1-a^2)*H r b - ((b:ℝ)-r)
  have aux (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (p : ℝ) (r b : ℕ),
      1 ≤ p → (r+b:ℝ) ≤ 2*p^2 → r ≤ b → (b:ℝ)-r ≤ 4*√(r+b:ℝ) →
        |discrepancy a k r b| ≤ C * √p * p^k * R r b := by
    induction k using Nat.twoStepInduction with
    | zero =>
      refine ⟨K,hK0,?_⟩
      intro p r b hp _ hr hx
      have hR : 1 ≤ R r b := (hgap r b hr hx).1
      have hR0 : 0 ≤ R r b := by linarith
      have hkR : K ≤ K * R r b := le_mul_of_one_le_right hK0.le hR
      have hRk : R r b ≤ K * R r b := le_mul_of_one_le_left hR0 hK
      have e : discrepancy a 0 r b = K - R r b := by
        simp only [discrepancy, contactCoef, conserved, pow_zero, one_mul, R]
        ring
      rw [e, pow_zero, mul_one]
      calc
        _ ≤ K * R r b := abs_le.mpr ⟨by linarith, by linarith⟩
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right hK0.le (Real.one_le_sqrt.mpr hp)) hR0
    | one =>
      refine ⟨100*K+1,by positivity,?_⟩
      intro p r b hp ht hr hx
      obtain ⟨hR,hd⟩ := hgap r b hr hx
      simp only [discrepancy, contactCoef, conserved, pow_one, one_mul]
      exact second_order ha hK hp (by positivity) ht (sub_nonneg.mpr (Nat.cast_le.mpr hr))
        hx hR hd
    | more k ih ih' =>
      obtain ⟨C,hC,hc⟩ := ih
      obtain ⟨D,hD,hd⟩ := ih'
      have hq : 0 < a^2 := pow_pos ha.1 _
      have hcoef := contactCoef_pos ha k
      refine ⟨nextBound k (a^2) (contactCoef a k) K C D, by unfold nextBound; positivity, ?_⟩
      intro p r b hp ht hr hx
      obtain ⟨hR,hdev⟩ := hgap r b hr hx
      have hx0 : 0 ≤ (b:ℝ)-r := sub_nonneg.mpr (Nat.cast_le.mpr hr)
      have hs := root_bound hp ht
      have hsq := contact_square ha.1 ha.2.1 hK (Real.one_le_sqrt.mpr hp)
        (sqrt_nonneg _) hs hx0 hx hR hdev
      have hp0 : 0 ≤ p := by linarith
      rw [Real.sq_sqrt (by positivity : 0 ≤ (r+b:ℝ)), Real.sq_sqrt hp0] at hsq
      rw [Real.sq_sqrt hp0] at hs
      rw [discrepancy_step]
      exact propagate k hq hcoef hK (Real.one_le_sqrt.mpr hp) hp hR
        (by positivity) ht hx0 (by linarith only [hx,hs]) hsq
        (hc p r b hp ht hr hx) (hd p r b hp ht hr hx)
  obtain ⟨C,hC,hc⟩ := aux j
  refine ⟨K,C,hK,hC,?_⟩
  intro m r b hm ht hr hx
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have ht' : (r+b:ℝ) ≤ 2*(√m)^2 := by
    rw [Real.sq_sqrt (by positivity), two_mul]
    exact_mod_cast ht
  exact hc (√m) r b (Real.one_le_sqrt.mpr hm') ht' hr hx

end RedCard
