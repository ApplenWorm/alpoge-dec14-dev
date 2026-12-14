module
public import P.M43376
public import P.M10489
public import P.M33987
public import P.M48898
public import P.M70161
public import P.M61436
public import P.M59559
public import P.M14274
public import P.M63565
public import P.M38826
public import P.M03106
public import P.M02033
public import P.M47120
public import P.M47292
public import P.M33698

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
namespace w883580
open w357961 w357961.w080701 w903466

theorem w850479 {K : Type} [Field K] (W : w058570 K) {q : ℕ} [NeZero q] {X : w131897 → ZMod q} (hX : w369767 X)
    {Γ : Type} (f : ZMod q → Γ) {T : ℝ} (hT : Real.log q ≤ T) : w225675 (w851296 W fun ω => f (X ω)) ≤ √T := by
  have hL : Loc X := hX.1
  have w189426 : Loc fun ω => f (X ω) := by
    obtain ⟨I, hI⟩ := hL
    refine ⟨I, ?_⟩
    intro x y h
    exact congrArg f (hI h)
  have w990265 : w704569 (fun ω => f (X ω)) X := fun ω ω' h => by simp only [h]
  have h1 := w761826 (W := W) w189426
  have h2 := w040912 (W := W) hL w990265
  have h3 := w761826 (W := W) hL
  have h4 : H X = Real.log q := by rw [hX.H, ZMod.card]
  have hcs := w248048 (w851296 W X) (w851296 W fun ω => f (X ω))
  have w249481 : w225675 (w851296 W fun ω => f (X ω)) ≤ w225675 (w851296 W X) := by
    rcases (w603083 (w851296 W fun ω => f (X ω))).eq_or_lt with h | h
    · rw [← h]; exact w603083 _
    · nlinarith [le_abs_self (w530770 (w851296 W X) (w851296 W fun ω => f (X ω))), w603083 (w851296 W X)]
  calc w225675 (w851296 W fun ω => f (X ω)) ≤ w225675 (w851296 W X) := w249481
    _ = √(H X) := by rw [← h3, Real.sqrt_sq (w603083 _)]
    _ ≤ √T := Real.sqrt_le_sqrt (by rw [h4]; exact hT)

theorem w448912 {p a n' : ℕ} [NeZero p] (hn : n' ≤ a) (x : ZMod (p ^ a)) : x.val / p ^ n' < p ^ (a - n') :=
  Nat.div_lt_of_lt_mul (by rw [← pow_add, Nat.add_sub_cancel' hn]; exact ZMod.val_lt x)

theorem w817073 {K : Type} [Field K] (W : w058570 K) {p a n' : ℕ} [NeZero p] (hn : n' ≤ a)
    (X : w131897 → ZMod (p ^ a)) : w851296 W (fun ω => (X ω).val / p ^ n') =
      w851296 W (fun ω => (((X ω).val / p ^ n' : ℕ) : ZMod (p ^ (a - n')))) := by
  refine w715882 (fun ω ω' h => ?_) (fun ω ω' h => by simp only [h])
  have h' := congrArg ZMod.val h
  simp only [ZMod.val_natCast_of_lt (w448912 hn _)] at h'
  exact h'

theorem w178017.w514595.w285512 (w : w178017) {sc : w816080} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0} (h : a = b)
    (J : w.w514595 sc q a) : (h ▸ J).Y = J.Y := by
  subst h; rfl

theorem v169393 (hH : w416668) (hR : w327258) : ∃ c : ℕ, ∀ (w : w178017) (sc : w816080) (g : w566519), w111917 c sc g →
    ∀ (q₀ : Nat.Primes), ((q₀ : ℕ) : ℝ) ≤ sc.T → ∀ (Lp : ℕ) (t : v298554 g Lp), t.n ≤ sc.n →
    Real.exp (Lp * g.η) ≤ ((q₀ : ℕ) : ℝ) * (1 - 1 / sc.T) →
    ∀ (k n' : ℕ), t.n ≤ n' → n' ≤ k →
      sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ ((q₀ : ℕ) : ℝ) ^ k →
      ((q₀ : ℕ) : ℝ) ^ k ≤ Real.exp sc.T →
    ∀ (J : w.w514595 sc ((q₀ : ℕ) ^ k) (t.trunc t.n).w321324) (X : w131897 → ZMod ((q₀ : ℕ) ^ k)), w369767 X →
      w530770 (J.Y X) (w851296 w.A.tow058570 fun ω => (X ω).val / (q₀ : ℕ) ^ n') ≤ 1 / sc.T := by
  obtain ⟨w229224, w748681⟩ := w169977.w651903 hR
  obtain ⟨cS, hS⟩ := w421122 hH w229224
  refine ⟨max cS 6, ?_⟩
  intro w sc g w080981 q₀ hq₀ Lp t w147913 w054873 k n' hn' w542030 w800715 w974735 J X hX
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w735590 : 0 < sc.T := by linarith
  have w214323 : w111917 6 sc g := w111917.mono (le_max_right _ _) w080981
  have w142431 : Real.log (((q₀ : ℕ) ^ k : ℕ) : ℝ) ≤ sc.T := by
    rw [Nat.cast_pow, Real.log_le_iff_le_exp (pow_pos (by exact_mod_cast q₀.2.pos) k)]; exact w974735
  have w484146 : w225675 (w851296 w.A.tow058570 fun ω => (X ω).val / (q₀ : ℕ) ^ n') ≤ √sc.T :=
    w850479 _ hX (fun x => x.val / (q₀ : ℕ) ^ n') w142431
  rcases Nat.eq_zero_or_pos t.n with h0 | hpos
  · have he : sc.e ≤ (sc.T ^ 6)⁻¹ := w214323.1.1
    have he0 : 0 ≤ sc.e := sc.w126749.le
    have hz : (t.trunc t.n).w321324 = 0 := by
      funext m μ
      simp [v088177.w321324, v298554.trunc, h0]
    have hg := w178017.w514595.w099495 w J hX
    have w783849 : w081091 sc.n (t.trunc t.n).w321324 (t.trunc t.n).w321324 = 0 := by
      rw [hz]; simp [w081091]
    rw [w783849, sub_zero] at hg
    have hn2 : w225675 (J.Y X) ^ 2 ≤ 100 * sc.e * sc.T := le_trans (le_abs_self _) hg
    have w251178 : sc.e * sc.T ^ 6 ≤ 1 := by
      have := mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ sc.T ^ 6)
      rwa [inv_mul_cancel₀ (by positivity)] at this
    have w273250 : w225675 (J.Y X) ≤ √(100 * sc.e * sc.T) := by
      rw [← Real.sqrt_sq (w603083 (J.Y X))]; exact Real.sqrt_le_sqrt hn2
    have w944431 : (100 : ℝ) ≤ sc.T ^ 2 := by nlinarith
    have key : 100 * sc.e * sc.T * sc.T * sc.T ^ 2 ≤ 1 := by
      calc 100 * sc.e * sc.T * sc.T * sc.T ^ 2 = 100 * (sc.e * sc.T ^ 4) := by ring
        _ ≤ sc.T ^ 2 * (sc.e * sc.T ^ 4) := mul_le_mul_of_nonneg_right w944431 (by positivity)
        _ = sc.e * sc.T ^ 6 := by ring
        _ ≤ 1 := w251178
    calc w530770 (J.Y X) (w851296 w.A.tow058570 fun ω => (X ω).val / (q₀ : ℕ) ^ n')
        ≤ |w530770 (J.Y X) (w851296 w.A.tow058570 fun ω => (X ω).val / (q₀ : ℕ) ^ n')| := le_abs_self _
      _ ≤ w225675 (J.Y X) * w225675 (w851296 w.A.tow058570 fun ω => (X ω).val / (q₀ : ℕ) ^ n') := w248048 _ _
      _ ≤ √(100 * sc.e * sc.T) * √sc.T := mul_le_mul w273250 w484146 (w603083 _) (Real.sqrt_nonneg _)
      _ = √(100 * sc.e * sc.T * sc.T) := (Real.sqrt_mul (mul_nonneg (mul_nonneg (by norm_num) he0) w735590.le) _).symm
      _ ≤ √((1 / sc.T) ^ 2) := Real.sqrt_le_sqrt (by
          rw [div_pow, one_pow, le_div_iff₀ (by positivity)]; exact key)
      _ = 1 / sc.T := Real.sqrt_sq (by positivity)
  · have w449593 : w111917 cS sc g := w111917.mono (le_max_left _ _) w080981
    have w991805 : sc.T ^ 6 ≤ g.β := w214323.2.2.2.1
    have w813904 : 1 ≤ g.β * sc.T := by
      have h1 : (1 : ℝ) ≤ sc.T ^ 6 := one_le_pow₀ (by linarith)
      nlinarith
    have w597482 : 0 ≤ sc.Y := by linarith [sc.w581903]
    have w000687 : sc.Y ^ sc.n * (g.β * sc.T) ^ (cS * (sc.n + 1)) ≤ ((q₀ : ℕ) : ℝ) ^ k :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w813904
        (Nat.mul_le_mul_right _ (le_max_left _ _))) (pow_nonneg w597482 _)) w800715
    obtain ⟨sc', L, G₀, e₀, ε₀, κ, w611616, w473444, w318535, hq, w452441, hk, hT', hN1, hN2, hβ, w681963, w336326, hκ, w497119, hω, hn, hlo,
      hY, w414016, hee, w633919, w632879, w046396, hnorm, w530222, J', hJ'⟩ :=
      hS w sc g w449593 q₀ hq₀ Lp t w147913 hpos w054873 k w000687 w974735
    subst hk
    subst hq
    have w458187 : 0 < L.n := w452441 ▸ hpos
    have w607361 : L.n ≤ n' := w452441 ▸ hn'
    have w406896 : Real.log (((L.q₀ : ℕ) : ℝ) ^ (2 * L.b * L.n + L.b₀)) ≤ sc.T := by
      simpa [Nat.cast_pow] using w142431
    have w966046 : w369767 (w398963 (L.M 0) (L.w641148 0)) := L.w792467 (Nat.zero_le _)
    have w190203 : 0 < (L.q₀ : ℕ) := L.q₀.2.pos
    have w363119 : Real.log (Fintype.card (ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) ≤ sc.T := by
      rw [ZMod.card]
      refine le_trans (Real.log_le_log (by positivity) ?_) w406896
      exact_mod_cast Nat.pow_le_pow_right w190203 (Nat.sub_le _ _)
    have w455506 : Loc fun ω =>
        (((w398963 (L.M 0) (L.w641148 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))) := by
      obtain ⟨I, hI⟩ := w966046.1
      refine ⟨I, ?_⟩
      intro x y h
      simp only [hI h]
    have w674590 := le_trans (w340130 w455506) w363119
    have w552858 := w748681 w sc sc' g Lp t L G₀ e₀ ε₀ w318535 hT' hN1 hN2 hβ w681963 w458187 w406896 w611616 w473444 hnorm n' w607361 w542030 κ w336326
      hκ (fun k _ w999132 => w530222 _ _ w455506 w674590 _ _ _ (L.w792467 w999132.le))
    obtain ⟨J₁, hJ₁⟩ := w178017.w514595.v746314 w J hω hn hlo hY w414016 hee w633919 w632879 w046396
    have hst : (t.trunc t.n).w321324 = (t.trunc L.n).w321324 := by rw [w452441]
    have w592256 := w818076 w (hst ▸ J₁) J' hX w966046
      (fun x => ((x.val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
      (le_trans w363119 w414016)
    rw [w178017.w514595.w285512, hJ₁, hJ'] at w592256
    rw [w817073 _ w542030 X]
    calc _ ≤ _ := w592256
      _ ≤ 1 / (2 * sc.T) + 1 / (2 * sc.T) := add_le_add (by rw [w044525]; exact w552858) w497119
      _ = 1 / sc.T := by field_simp; ring

end w883580
