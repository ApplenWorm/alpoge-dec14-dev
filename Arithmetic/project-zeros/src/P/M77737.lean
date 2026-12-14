module

public import P.M57269
public import P.M22597
public import P.M03445
public import P.M76719

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w920300

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w535383.w133020

theorem w530014 (C : ℝ) (hC : 0 ≤ C) :
    ∃ x₂ : ℝ, 4 ≤ x₂ ∧ ∀ x : ℝ, x₂ ≤ x → (x + 2) * (C * Real.log x) ≤ x ^ 2 := by
  refine ⟨max 4 ((4 * C) ^ 2), le_max_left _ _, fun x hx => ?_⟩
  have w501123 : 4 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 ≤ x := by linarith
  have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hss : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
  have w463900 : Real.log x ≤ 2 * Real.sqrt x := by
    have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by linarith))
    rw [Real.log_sqrt hx0] at h1
    linarith
  have hsC : 4 * C ≤ Real.sqrt x := by
    calc 4 * C = Real.sqrt ((4 * C) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt ((le_max_right _ _).trans hx)
  calc (x + 2) * (C * Real.log x) ≤ (2 * x) * (C * (2 * Real.sqrt x)) :=
        mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left w463900 hC)
          (mul_nonneg hC (Real.log_nonneg (by linarith))) (by linarith)
    _ = 4 * C * Real.sqrt x * x := by ring
    _ ≤ Real.sqrt x * Real.sqrt x * x :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsC hs0) hx0
    _ = x ^ 2 := by rw [hss]; ring

theorem w755554 (hH : w883580.Field.v690086.w416668 L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ w402844 : ℕ, c₀ ≤ w402844 → ∀ (w908345 w066321 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
    ∀ (bi : Fin w231743.I × Fin R.v958648) (τ : L ≃ₐ[ℚ] L),
      Nonempty (haveI := w231743.w107780; w231743.w.w223076 R.sc'.ω τ w231743.q w231743.sc.n (w342988 w231743.a₀ (R.S (.inr bi)) τ)
        (w231743.x ^ ((a + 12) * cH)) (w231743.h * w231743.x ^ (-(10 * a + 79))) (w231743.x ^ (-(20 * (a + 12)))) R.sc'.τ
        (w231743.x ^ (-(20 * (a + 12))))) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hc₀⟩ := w535383.w600025.w286001 (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun w402844 w380836 w908345 w066321 c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hc₀ w402844 w380836 w908345 w066321 c B
  obtain ⟨x₂, w770746, hx₂⟩ := w530014 (max B 0) (le_max_right _ _)
  refine ⟨max x₁ x₂, fun w231743 R hx bi τ => ?_⟩
  haveI := w231743.w107780
  obtain ⟨g, w448576, w213127, w333139, hgexp, w141400⟩ := hx₁ w231743 R ((le_max_left _ _).trans hx) bi
  have ha₀ : w231743.a₀ = w231743.h * w231743.x := rfl
  rw [ha₀] at w448576 w213127
  have hxx : x₂ ≤ w231743.x := (le_max_right _ _).trans hx
  have w501123 : 4 ≤ w231743.x := w770746.trans hxx
  have hx0 : 0 < w231743.x := by linarith
  have hx1 : 1 ≤ w231743.x := by linarith
  have ha := R.w128842
  have hS := w231743.w370779
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = w231743.x ^ (a + 12) := ⟨_, rfl⟩
  have w254762 : w231743.x ≤ T := by
    rw [hT]
    calc w231743.x = w231743.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ w231743.x ^ (a + 12) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hx12 : w231743.x ^ (12 : ℕ) ≤ T := by
    rw [hT, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have w857782 : 1 ≤ T := hx1.trans w254762
  have w879478 : 100 ≤ T := by
    have : (100 : ℝ) ≤ w231743.x ^ (12 : ℕ) :=
      calc (100 : ℝ) ≤ 4 ^ 12 := by norm_num
        _ ≤ w231743.x ^ 12 := pow_le_pow_left₀ (by norm_num) w501123 12
    linarith
  have w951793 : 2 * w231743.x ^ 2 ≤ T := by
    have h : (2 : ℝ) ≤ w231743.x ^ 10 :=
      calc (2 : ℝ) ≤ 4 ^ 10 := by norm_num
        _ ≤ w231743.x ^ 10 := pow_le_pow_left₀ (by norm_num) w501123 10
    have : 2 * w231743.x ^ 2 ≤ w231743.x ^ (12 : ℕ) :=
      calc 2 * w231743.x ^ 2 ≤ w231743.x ^ 10 * w231743.x ^ 2 := mul_le_mul_of_nonneg_right h (by positivity)
        _ = w231743.x ^ 12 := by ring
    linarith
  have w313674 : ∀ k : ℕ, w231743.x ^ ((a + 12) * (k : ℝ)) = T ^ k := fun k => by
    rw [hT, Real.rpow_mul hx0.le, Real.rpow_natCast]
  have w787238 : w231743.x ^ (-(20 * (a + 12))) = (T ^ 20)⁻¹ := by
    have e : (-(20 * (a + 12)) : ℝ) = -((a + 12) * ((20 : ℕ) : ℝ)) := by push_cast; ring
    rw [e, Real.rpow_neg hx0.le, w313674]
  have w565925 : (0 : ℝ) < R.q₀ := by exact_mod_cast R.w639599.pos
  have w533376 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.w639599.one_lt.le
  have w211798 : T ^ cH * w231743.x ^ (10 * (a + 8)) ≤ R.q₀ := by
    rw [← w313674 cH, ← Real.rpow_add hx0]
    exact R.w313123
  have w418287 : 1 ≤ w231743.x ^ (10 * (a + 8)) := Real.one_le_rpow hx1 (by linarith)
  have w577226 : 1 ≤ T ^ cH := one_le_pow₀ w857782
  have w097701 : T ^ cH ≤ R.q₀ := le_trans (le_mul_of_one_le_right (le_trans zero_le_one w577226) w418287) w211798
  have w438916 : T ≤ T ^ cH := le_self_pow₀ w857782 (Nat.one_le_iff_ne_zero.mp R.w146648)
  have hxq : w231743.x ≤ R.q₀ := w254762.trans (w438916.trans w097701)
  have w444516 : T ≤ w231743.sc.T := by
    have hp : T ^ (cH + 1) ≤ w231743.sc.T := by rw [hT]; exact R.w867972
    exact (le_self_pow₀ w857782 (Nat.succ_ne_zero cH)).trans hp
  have w964053 := w231743.sc.w487912
  have hc : cH ≤ c := R.w931760
  have w420040 : 1 ≤ w231743.h := le_trans (one_le_pow₀ (by linarith)) hS.w712866
  have w081952 : 1 ≤ R.Z := by linarith [R.w472339]
  have w088749 : R.Z ≤ w231743.h := le_trans (le_self_pow₀ w081952 (by omega)) R.w723118
  have hcard : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have w921384 : (R.q₀ : ℝ) ^ 10 ≤ R.Z :=
    calc (R.q₀ : ℝ) ^ 10 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := pow_le_pow_right₀ w533376 (by omega)
      _ ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * w231743.x ^ (4 * (a + 30)) :=
          le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hx1 (by linarith))
      _ ≤ R.Z := R.w357577
  have w874779 : T ^ cH ≤ g.β := by
    refine le_trans ?_ w448576
    rw [le_div_iff₀ (by positivity)]
    calc T ^ cH * (R.q₀ : ℝ) ^ 3 ≤ R.q₀ * (R.q₀ : ℝ) ^ 3 := mul_le_mul_of_nonneg_right w097701 (by positivity)
      _ = (R.q₀ : ℝ) ^ 4 := by ring
      _ ≤ (R.q₀ : ℝ) ^ 10 := pow_le_pow_right₀ w533376 (by norm_num)
      _ ≤ R.Z := w921384
      _ ≤ w231743.h := w088749
      _ ≤ w231743.h * w231743.x := le_mul_of_one_le_right (by linarith) hx1
  have w909999 : g.β ≤ w231743.h := w213127.trans (by
    rw [div_le_iff₀ w565925]
    exact mul_le_mul_of_nonneg_left hxq (by linarith))
  have w813904 : g.β * T ≤ w231743.h * w231743.sc.T := mul_le_mul w909999 w444516 (by linarith) (by linarith)
  have w462571 : (g.β * T) ^ cH ≤ (w231743.h * w231743.sc.T) ^ c :=
    (pow_le_pow_left₀ (mul_nonneg g.w751549.le (by linarith)) w813904 cH).trans
      (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le w420040 (by linarith)) hc)
  have w519648 : T ^ cH ≤ w231743.sc.T ^ c :=
    (pow_le_pow_left₀ (by linarith) w444516 cH).trans (pow_le_pow_right₀ (by linarith) hc)
  have hinv : (w231743.sc.T ^ c)⁻¹ ≤ (T ^ cH)⁻¹ := inv_anti₀ (lt_of_lt_of_le zero_lt_one w577226) w519648
  have w916902 : w231743.w.w809109 ^ 10 ≤ T := by
    have := Real.log_le_sub_one_of_pos hx0
    linarith [hS.w490487]
  have hY := w883580.w020183.w177348 w231743.sc
  have hn : (w231743.sc.n : ℝ) < w231743.x + 1 := by rw [hS.n_eq]; exact Nat.ceil_lt_add_one hx0.le
  have w692140 : 0 ≤ Real.log w231743.sc.Y := Real.log_nonneg (by linarith [hY.2])
  have w792959 : 0 ≤ Real.log w231743.x := Real.log_nonneg hx1
  have w406254 : Real.log w231743.sc.Y ≤ max B 0 * Real.log w231743.x :=
    hS.w771002.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) w792959)
  have hn1 : ((w231743.sc.n : ℝ) + 1) * Real.log w231743.sc.Y ≤ w231743.x ^ 2 :=
    (mul_le_mul (by linarith) w406254 w692140 (by linarith)).trans (hx₂ _ hxx)
  have w998374 : (w231743.sc.n : ℝ) * Real.log w231743.sc.Y ≤ T := by
    have e : ((w231743.sc.n : ℝ) + 1) * Real.log w231743.sc.Y = w231743.sc.n * Real.log w231743.sc.Y + Real.log w231743.sc.Y := by ring
    nlinarith [sq_nonneg w231743.x]
  have w190203 : (0 : ℝ) < w231743.q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne w231743.q)
  have w515559 : w231743.sc.Y ^ (w231743.sc.n + 1) ≤ w231743.q := by
    rw [← Real.log_le_log_iff (pow_pos (by linarith [hY.2]) _) w190203, Real.log_pow]
    push_cast
    linarith [w231743.w455381]
  have w861970 : (g.β * T) ^ cH ≤ w231743.sc.Y := (w462571.trans hS.w406919).trans hY.1
  have w166180 : w231743.sc.Y ^ w231743.sc.n * (g.β * T) ^ cH ≤ w231743.q :=
    calc w231743.sc.Y ^ w231743.sc.n * (g.β * T) ^ cH ≤ w231743.sc.Y ^ w231743.sc.n * w231743.sc.Y :=
          mul_le_mul_of_nonneg_left w861970 (pow_nonneg (by linarith [hY.2]) _)
      _ = w231743.sc.Y ^ (w231743.sc.n + 1) := (pow_succ _ _).symm
      _ ≤ w231743.q := w515559
  have w775833 : (w231743.q : ℝ) ≤ Real.exp T :=
    calc (w231743.q : ℝ) = Real.exp (Real.log w231743.q) := (Real.exp_log w190203).symm
      _ ≤ Real.exp T := Real.exp_le_exp.2 (w231743.w141350.trans w951793)
  let sc₁ := w231743.sc.w488279 T w998374 w879478 w444516
  have hW : w231743.w.w819806 cH sc₁ g sc₁.T := by
    refine ⟨⟨?_, hgexp.trans (show (2 : ℝ) ≤ T by linarith), w874779, w462571.trans hS.w406919, w462571.trans hS.w659948, hS.w537392,
      fun P hP => ⟨(hS.thin P hP).1, (hS.thin P hP).2.trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hinv) (Nat.cast_nonneg _))⟩, hS.w272391⟩,
      w883580.Field.v690086.w178017.w183439.mono w231743.w hinv hS.w294370, w916902⟩
    show (g.K : ℝ) ≤ T
    rw [hT]
    exact w333139
  obtain ⟨ζ⟩ := R.w059889 τ sc₁ g hW (w342988 w231743.a₀ (R.S (.inr bi)) τ) w231743.q (w141400 τ).1 (w141400 τ).2.1 (w141400 τ).2.2
    w166180 w775833
  have w783926 : 100 ≤ R.sc'.T := R.sc'.w487912
  have w388132 : 0 < R.sc'.T := by linarith
  have w251034 : 1 ≤ w908345 := by
    rcases Nat.eq_zero_or_pos w908345 with h0 | h0
    · have h1 : R.Z ^ w908345 = 1 := by
        rw [show R.Z ^ w908345 = R.Z ^ 0 from congrArg (R.Z ^ ·) h0, pow_zero]
      linarith [R.w120267]
    · exact h0
  have w650637 : R.Z ≤ R.sc'.T := by
    rw [R.w120267]
    exact le_self_pow₀ w081952 (by omega)
  have w681963 : R.sc'.e ≤ (R.sc'.T ^ 4)⁻¹ := by
    rw [R.e'_eq]
    exact inv_anti₀ (pow_pos w388132 4) (pow_le_pow_right₀ (by linarith) R.w351637)
  have hτ' : R.sc'.τ ≤ (R.sc'.T ^ 20)⁻¹ := by
    have w713276 : R.sc'.T ≠ 0 := w388132.ne'
    calc R.sc'.τ ≤ (R.sc'.e / R.sc'.T) ^ 4 := R.sc'.w840497
      _ ≤ ((R.sc'.T ^ 4)⁻¹ / R.sc'.T) ^ 4 :=
          pow_le_pow_left₀ (div_nonneg R.sc'.w126749.le w388132.le) (div_le_div_of_nonneg_right w681963 w388132.le) 4
      _ = (R.sc'.T ^ 20)⁻¹ := by field_simp
  have w957931 : T ^ 10 ≤ R.sc'.T :=
    (pow_le_pow_left₀ (by linarith) (w438916.trans w097701) 10).trans (w921384.trans w650637)
  have w619423 : T ^ (4 * 20 + 4) ≤ R.sc'.T ^ 20 :=
    calc T ^ (4 * 20 + 4) ≤ T ^ (10 * 20) := pow_le_pow_right₀ w857782 (by norm_num)
      _ = (T ^ 10) ^ 20 := pow_mul _ _ _
      _ ≤ R.sc'.T ^ 20 := pow_le_pow_left₀ (pow_nonneg (by linarith) _) w957931 20
  have hτ : R.sc'.τ ≤ (T ^ (4 * 20 + 4))⁻¹ :=
    hτ'.trans (inv_anti₀ (pow_pos (by linarith) _) w619423)
  have hxe : w231743.x ^ (-(10 * a + 79)) * w231743.x ^ (10 * (a + 8)) = w231743.x := by
    rw [← Real.rpow_add hx0, show -(10 * a + 79) + 10 * (a + 8) = (1 : ℝ) by ring, Real.rpow_one]
  have hB : g.β * T ^ cH ≤ w231743.h * w231743.x ^ (-(10 * a + 79)) :=
    calc g.β * T ^ cH ≤ (w231743.h * w231743.x / R.q₀) * T ^ cH :=
          mul_le_mul_of_nonneg_right w213127 (pow_nonneg (by linarith) _)
      _ ≤ w231743.h * w231743.x ^ (-(10 * a + 79)) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ w565925]
          calc w231743.h * w231743.x * T ^ cH
              = w231743.h * (w231743.x ^ (-(10 * a + 79)) * (T ^ cH * w231743.x ^ (10 * (a + 8)))) := by
                rw [show w231743.x ^ (-(10 * a + 79)) * (T ^ cH * w231743.x ^ (10 * (a + 8))) =
                  T ^ cH * (w231743.x ^ (-(10 * a + 79)) * w231743.x ^ (10 * (a + 8))) by ring, hxe]
                ring
            _ ≤ w231743.h * (w231743.x ^ (-(10 * a + 79)) * R.q₀) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left w211798 (Real.rpow_nonneg hx0.le _)) (by linarith)
            _ = w231743.h * w231743.x ^ (-(10 * a + 79)) * R.q₀ := by ring
  rw [R.w447921]
  obtain ⟨ζ', -⟩ := w883580.Field.v690086.w178017.w223076.mono w231743.w ζ (w313674 cH).ge hB w787238.ge hτ w787238.ge
  exact ⟨ζ'⟩

end w535383.w133020

end w920300
