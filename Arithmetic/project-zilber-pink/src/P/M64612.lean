module

public import P.M83297
public import P.M32419

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086.w515561
open w357961 w903466 w357961.w080701 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : w178017 L} {sc : w816080} {g : w566519} {w501155 : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → v088177 g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.w514595 sc w501155 (q α) (S α).w321324}
  {p : v921748 L} {s : σ → ℝ} {cS : ℕ}

theorem w205525 (ST : w621322 w sc g w501155 S hi q J p s cS) {π : 𝓞 L}
    (w651083 : NumberField.house (π : L) ≤ sc.T) (hW : w.w809109 ^ 10 ≤ sc.T) (α : σ) :
    ∃ B : ℕ, (∀ x : w778835 w.D (ST.D α * ST.h ^ 2), w154501 (w.v072991 w501155) (π * w136914 (w.v072991 w501155) x) ≤ B) ∧
      (Fintype.card w.D : ℝ) * (2 * (B : ℝ) / ST.w166199 α + (ST.w166199 α : ℝ) / q α) ≤ 4 * (sc.T ^ 40)⁻¹ := by
  set Q : ℝ := ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) with hQ
  set d : ℝ := (Fintype.card w.D : ℝ) with hd
  set T : ℝ := sc.T with hT
  set U : ℝ := (ST.w166199 α : ℝ) with w119769
  set qq : ℝ := (q α : ℝ) with w985840
  set c : ℝ := w.w809109 with hc
  set X : ℝ := c * T * c * d * Q with hX
  have w877290 : 100 ≤ c := w.w949725.hundred
  have hc1 : 1 ≤ c := by linarith
  have hc0 : 0 ≤ c := by linarith
  have hdc : d ≤ c := w.w949725.w242273
  have w579870 : 0 ≤ d := Nat.cast_nonneg _
  have w450995 : c ≤ c ^ 10 := le_self_pow₀ hc1 (by norm_num)
  have w148024 : c ^ 4 ≤ c ^ 10 := pow_le_pow_right₀ hc1 (by norm_num)
  have w251034 : c ≤ T := w450995.trans hW
  have w857782 : 1 ≤ T := hc1.trans w251034
  have w404670 : 0 < T := by linarith
  have w146387 : 1 ≤ Q := by
    rw [hQ]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have w416294 : 0 ≤ U := Nat.cast_nonneg _
  have w582475 : 0 < qq := by rw [w985840]; exact_mod_cast NeZero.pos (q α)
  have w462345 : 0 < T ^ 40 := pow_pos w404670 40
  have w899007 : 4 * T ^ 43 * Q ≤ U := by
    have h1 : 4 * T ^ 3 * Q ≤ (T ^ 40)⁻¹ * U :=
      (ST.w161847 α).trans (mul_le_mul_of_nonneg_right ST.τ''.2.2.2 w416294)
    have h2 := mul_le_mul_of_nonneg_right h1 w462345.le
    have h3 : (T ^ 40)⁻¹ * U * T ^ 40 = U := by field_simp
    calc 4 * T ^ 43 * Q = 4 * T ^ 3 * Q * T ^ 40 := by ring
      _ ≤ U := by rw [← h3]; exact h2
  have w730937 : U * T ^ 41 ≤ qq := ST.w961481 α
  have w966046 : 0 ≤ X := by positivity
  refine ⟨⌈X⌉₊, fun x => ?_, ?_⟩
  ·
    have w880501 := w.w155936 w501155 x
    have w115161 : NumberField.house (((π * w136914 (w.v072991 w501155) x : 𝓞 L)) : L) ≤ T * (c * d * Q) := by
      have hm : (((π * w136914 (w.v072991 w501155) x : 𝓞 L)) : L) = (π : L) * ((w136914 (w.v072991 w501155) x : 𝓞 L) : L) := rfl
      rw [hm]
      refine (NumberField.house_mul_le _ _).trans ?_
      exact mul_le_mul w651083 w880501 (NumberField.house_nonneg _) w404670.le
    unfold w154501
    refine Finset.sup_le fun j _ => ?_
    have hj := (w.w949725.house w501155 (π * w136914 (w.v072991 w501155) x)).1 j
    have hle : ((((w.v072991 w501155).repr (π * w136914 (w.v072991 w501155) x) j).natAbs : ℕ) : ℝ) ≤ X := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      calc (|(((w.v072991 w501155).repr (π * w136914 (w.v072991 w501155) x) j : ℤ) : ℝ)|)
          ≤ c * NumberField.house (((π * w136914 (w.v072991 w501155) x : 𝓞 L)) : L) := by exact_mod_cast hj
        _ ≤ c * (T * (c * d * Q)) := mul_le_mul_of_nonneg_left w115161 hc0
        _ = X := by rw [hX]; ring
    exact_mod_cast (hle.trans (Nat.le_ceil X))
  · have hB : ((⌈X⌉₊ : ℕ) : ℝ) ≤ X + 1 := (Nat.ceil_lt_add_one w966046).le
    have w313145 : 0 < U := by nlinarith [pow_pos w404670 43]
    have hA : d * (2 * ((⌈X⌉₊ : ℕ) : ℝ)) * T ^ 40 ≤ U := by
      have w948457 : X ≤ c ^ 3 * T * Q := by
        rw [hX]
        have : c * T * c * d * Q = (c * c * d) * (T * Q) := by ring
        rw [this]
        have : c ^ 3 * T * Q = (c * c * c) * (T * Q) := by ring
        rw [this]
        have w082438 : 0 ≤ T * Q := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdc (by positivity)) w082438
      have w803154 : c ^ 4 ≤ T := w148024.trans hW
      have e1 : d * (2 * ((⌈X⌉₊ : ℕ) : ℝ)) * T ^ 40 ≤ c * (2 * (X + 1)) * T ^ 40 := by
        have := mul_le_mul hdc (mul_le_mul_of_nonneg_left hB (by norm_num : (0:ℝ) ≤ 2)) (by positivity) hc0
        exact mul_le_mul_of_nonneg_right this w462345.le
      have e2 : c * (2 * (X + 1)) * T ^ 40 ≤ 2 * c ^ 4 * T ^ 41 * Q + 2 * c * T ^ 40 := by
        have : c * (2 * (X + 1)) * T ^ 40 = 2 * c * X * T ^ 40 + 2 * c * T ^ 40 := by ring
        rw [this]
        have h' : 2 * c * X * T ^ 40 ≤ 2 * c * (c ^ 3 * T * Q) * T ^ 40 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w948457 (by positivity)) w462345.le
        have : 2 * c * (c ^ 3 * T * Q) * T ^ 40 = 2 * c ^ 4 * T ^ 41 * Q := by ring
        linarith
      have w694113 : 2 * c ^ 4 * T ^ 41 * Q ≤ 2 * T ^ 43 * Q := by
        have w511649 : T ^ 42 ≤ T ^ 43 := pow_le_pow_right₀ w857782 (by norm_num)
        have h1 : 2 * c ^ 4 * T ^ 41 * Q ≤ 2 * T * T ^ 41 * Q := by
          have := mul_le_mul_of_nonneg_right w803154 (by positivity : (0:ℝ) ≤ T ^ 41 * Q)
          nlinarith
        have h2 : 2 * T * T ^ 41 * Q = 2 * T ^ 42 * Q := by ring
        nlinarith [mul_le_mul_of_nonneg_right w511649 (by positivity : (0:ℝ) ≤ Q)]
      have w033666 : 2 * c * T ^ 40 ≤ 2 * T ^ 43 * Q := by
        have w751159 : T ^ 41 ≤ T ^ 43 := pow_le_pow_right₀ w857782 (by norm_num)
        have h1 : 2 * c * T ^ 40 ≤ 2 * T * T ^ 40 := by nlinarith
        have h2 : 2 * T * T ^ 40 = 2 * T ^ 41 := by ring
        have h3 : T ^ 43 ≤ T ^ 43 * Q := le_mul_of_one_le_right (by positivity) w146387
        linarith
      linarith
    have hC : d * U * T ^ 40 ≤ qq := by
      have h1 : d * U * T ^ 40 ≤ T * U * T ^ 40 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hdc.trans w251034) w416294) w462345.le
      have h2 : T * U * T ^ 40 = U * T ^ 41 := by ring
      linarith
    have hA' : d * (2 * ((⌈X⌉₊ : ℕ) : ℝ) / U) ≤ (T ^ 40)⁻¹ := by
      rw [mul_div_assoc', div_le_iff₀ w313145, ← div_eq_inv_mul, le_div_iff₀ w462345]
      exact hA
    have hC' : d * (U / qq) ≤ (T ^ 40)⁻¹ := by
      rw [mul_div_assoc', div_le_iff₀ w582475, ← div_eq_inv_mul, le_div_iff₀ w462345]
      exact hC
    have hinv : 0 ≤ (T ^ 40)⁻¹ := inv_nonneg.mpr w462345.le
    rw [mul_add]
    linarith

end w883580.Field.v690086.w515561
