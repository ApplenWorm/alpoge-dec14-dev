module

public import P.M91504
public import P.M45505

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w184827
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w037822 (E : w541013 L) : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
  have h5 : (2 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by
    have := E.w982104
    exact_mod_cast (by omega : 2 ≤ (E.p.1.P : ℕ))
  have h1 : (Fintype.card E.w.D : ℝ) < 2 ^ Fintype.card E.w.D := by exact_mod_cast Nat.lt_two_pow_self
  have h2 := pow_le_pow_left₀ (by norm_num) h5 (Fintype.card E.w.D)
  linarith [E.pow_le]

theorem w588705 (E : w541013 L) : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ E.Z := by
  have h1 : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card E.w.D := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, ← NumberField.RingOfIntegers.rank,
      Module.finrank_eq_card_basis (E.w.v072991 1)]
  rw [h1]
  exact w037822 E

theorem w850578 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m : ℕ) (a : w354910 L), w354910.w662836 E.g m a → (m : ℝ) ≤ E.Z → w979548 m a a ≤ E.Z ^ 3 := by
  refine ⟨0, fun E _ m a ha hm => ?_⟩
  have w491383 : (E.g.K : ℝ) * E.g.η ≤ E.Z := by
    have := Real.add_one_le_exp ((E.g.K : ℝ) * E.g.η)
    linarith [E.w419725]
  have w804651 : 0 ≤ (E.g.K : ℝ) * E.g.η := mul_nonneg (Nat.cast_nonneg _) E.g.w890138.le
  have w512847 : 0 ≤ E.Z := by linarith [E.w472339]
  calc w979548 m a a = ∑ τ, w081091 m (a τ) (a τ) := rfl
    _ ≤ ∑ w354584 : L ≃ₐ[ℚ] L, (m : ℝ) * (E.g.K * E.g.η) :=
        Finset.sum_le_sum fun τ _ => w796912 (ha τ).2.1 (ha τ).2.2 (ha τ).1.1
    _ = Fintype.card (L ≃ₐ[ℚ] L) * ((m : ℝ) * (E.g.K * E.g.η)) := by simp
    _ ≤ E.Z * (E.Z * E.Z) :=
        mul_le_mul (w588705 E) (mul_le_mul hm w491383 w804651 w512847) (mul_nonneg (Nat.cast_nonneg _) w804651) w512847
    _ = E.Z ^ 3 := by ring

theorem w062153 {x Z : ℝ} (h : Real.log x ≤ Real.sqrt Z) : |x| ≤ Real.exp (Real.sqrt Z) := by
  rcases eq_or_ne x 0 with hx | hx
  · rw [hx, abs_zero]
    exact (Real.exp_pos _).le
  · rw [← Real.exp_log (abs_pos.2 hx), Real.log_abs]
    exact Real.exp_le_exp.2 h

theorem w988617 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m : ℕ) (a : w354910 L), 1 ≤ m → m ≤ E.sc.n → (m : ℝ) ≤ E.Z → w354910.w662836 E.g m a → E.w323743 m a E.top := by
  refine ⟨8, fun E hE m a h1 h2 h3 ha => ⟨h1, h2, h3, ha, ?_, ?_⟩⟩
  · have w512847 : 100 ≤ E.Z := E.w472339
    have hY := w062153 E.w003863
    have hlo := w062153 E.w717163
    have hs : Real.sqrt E.Z ≤ E.Z := by
      calc Real.sqrt E.Z ≤ Real.sqrt (E.Z ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = E.Z := Real.sqrt_sq (by linarith)
    have hle : E.sc.Y ^ m * E.sc.lo ≤ Real.exp ((m + 1) * Real.sqrt E.Z) := by
      calc E.sc.Y ^ m * E.sc.lo ≤ |E.sc.Y ^ m * E.sc.lo| := le_abs_self _
        _ = |E.sc.Y| ^ m * |E.sc.lo| := by rw [abs_mul, abs_pow]
        _ ≤ Real.exp (Real.sqrt E.Z) ^ m * Real.exp (Real.sqrt E.Z) :=
            mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hY m) hlo (abs_nonneg _) (by positivity)
        _ = Real.exp ((m + 1) * Real.sqrt E.Z) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]
            ring_nf
    have w354342 : (m + 1) * Real.sqrt E.Z ≤ ⌈2 * E.Z ^ 2⌉₊ := by
      have := Real.sqrt_nonneg E.Z
      calc (m + 1) * Real.sqrt E.Z ≤ (E.Z + E.Z) * E.Z := mul_le_mul (by linarith) hs this (by linarith)
        _ = 2 * E.Z ^ 2 := by ring
        _ ≤ ⌈2 * E.Z ^ 2⌉₊ := Nat.le_ceil _
    have hN : ⌈2 * E.Z ^ 2⌉₊ ≤ ⌈E.Z ^ 5⌉₊ := by
      apply Nat.ceil_mono
      have w977972 : E.Z ^ 2 * 2 ≤ E.Z ^ 2 * E.Z ^ 3 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      nlinarith
    have hP : (3 : ℝ) ≤ (E.P : ℝ) := by
      have h5 : 5 ≤ E.P := E.w982104
      exact_mod_cast (by omega : 3 ≤ E.P)
    calc E.sc.Y ^ m * E.sc.lo ≤ Real.exp ((m + 1) * Real.sqrt E.Z) := hle
      _ ≤ Real.exp (⌈2 * E.Z ^ 2⌉₊ : ℕ) := Real.exp_le_exp.2 w354342
      _ = Real.exp 1 ^ ⌈2 * E.Z ^ 2⌉₊ := (Real.exp_one_pow _).symm
      _ ≤ 3 ^ ⌈2 * E.Z ^ 2⌉₊ := pow_le_pow_left₀ (Real.exp_pos _).le
          (Real.exp_one_lt_d9.le.trans (by norm_num)) _
      _ ≤ (E.P : ℝ) ^ ⌈2 * E.Z ^ 2⌉₊ := pow_le_pow_left₀ (by norm_num) hP _
      _ ≤ (E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊ := pow_le_pow_right₀ (by linarith) hN
      _ = (E.top : ℝ) := by rw [w541013.top, Nat.cast_pow]
  · have w512847 : 100 ≤ E.Z := E.w472339
    have hT : E.Z ^ 8 ≤ E.sc.T := hE.2.1
    have h5 : 5 ≤ E.P := E.w982104
    have hP0 : (0 : ℝ) < E.P := by exact_mod_cast (by omega : 0 < E.P)
    have hP1 : (1 : ℝ) ≤ E.P := by exact_mod_cast (by omega : 1 ≤ E.P)
    have w985095 : Real.log E.Z ≤ E.Z := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < E.Z)
      linarith
    have w612988 : 0 ≤ Real.log E.Z := Real.log_nonneg (by linarith)
    have hD : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos hP0 _) E.pow_le
    have hc : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have htop : Real.log (E.top : ℝ) = ⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ) := by
      rw [w541013.top, Nat.cast_pow, Real.log_pow]
    rw [htop]
    calc (Fintype.card E.w.D : ℝ) * (⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ))
        = ⌈E.Z ^ 5⌉₊ * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
      _ ≤ (E.Z ^ 5 + 1) * E.Z :=
          mul_le_mul hc (hD.trans w985095) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hP1))
            (by positivity)
      _ ≤ E.Z ^ 8 := by
          have e1 : E.Z ≤ E.Z ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
          have e0 : (2 : ℝ) ≤ E.Z ^ 2 := by nlinarith
          have e2 : E.Z ^ 2 * E.Z ^ 6 = E.Z ^ 8 := by ring
          have w033666 := mul_le_mul_of_nonneg_right e0 (by positivity : (0 : ℝ) ≤ E.Z ^ 6)
          have w694113 : (E.Z ^ 5 + 1) * E.Z = E.Z ^ 6 + E.Z := by ring
          linarith
      _ ≤ E.sc.T := hT

end w920300.w541013.w184827

end
