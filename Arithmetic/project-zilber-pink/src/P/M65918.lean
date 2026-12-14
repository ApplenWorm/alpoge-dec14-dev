module
public import P.M33057

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w032542

theorem w883494 (a b : L) : NumberField.house (a - b) ≤ NumberField.house a + NumberField.house b := by
  rw [sub_eq_add_neg]
  refine (NumberField.house_add_le _ _).trans ?_
  have h2 := NumberField.house_mul_le ((-1 : ℤ) : L) b
  rw [NumberField.house_intCast] at h2
  norm_num at h2
  linarith

theorem w916540 {g g' : Matrix (Fin 2) (Fin 2) (𝓞 L)} {H : ℝ}
    (hg : ∀ i j, NumberField.house ((g i j : 𝓞 L) : L) ≤ H) (hg' : ∀ i j, NumberField.house ((g' i j : 𝓞 L) : L) ≤ H) :
    NumberField.house (((g 0 0 * g' 0 1 - g 0 1 * g' 0 0 : 𝓞 L)) : L) ≤ 2 * H ^ 2 := by
  have e : (((g 0 0 * g' 0 1 - g 0 1 * g' 0 0 : 𝓞 L)) : L) =
      ((g 0 0 : 𝓞 L) : L) * ((g' 0 1 : 𝓞 L) : L) - ((g 0 1 : 𝓞 L) : L) * ((g' 0 0 : 𝓞 L) : L) := by
    push_cast; ring
  rw [e]
  refine (w883494 _ _).trans ?_
  have m1 := NumberField.house_mul_le ((g 0 0 : 𝓞 L) : L) ((g' 0 1 : 𝓞 L) : L)
  have w066881 := NumberField.house_mul_le ((g 0 1 : 𝓞 L) : L) ((g' 0 0 : 𝓞 L) : L)
  have n1 := NumberField.house_nonneg ((g 0 0 : 𝓞 L) : L)
  have w570428 := NumberField.house_nonneg ((g 0 1 : 𝓞 L) : L)
  have p1 : NumberField.house ((g 0 0 : 𝓞 L) : L) * NumberField.house ((g' 0 1 : 𝓞 L) : L) ≤ H * H :=
    mul_le_mul (hg 0 0) (hg' 0 1) (NumberField.house_nonneg _) (n1.trans (hg 0 0))
  have p2 : NumberField.house ((g 0 1 : 𝓞 L) : L) * NumberField.house ((g' 0 0 : 𝓞 L) : L) ≤ H * H :=
    mul_le_mul (hg 0 1) (hg' 0 0) (NumberField.house_nonneg _) (w570428.trans (hg 0 1))
  nlinarith

theorem w968244 {c k t ρ₀ w281968 Hn : ℝ} {w595871 : ℕ} (hc : 0 ≤ c) (hk : 1 ≤ k) (ht : 1 ≤ t) (w150613 : 1 ≤ ρ₀)
    (w286941 : 0 ≤ w281968) (w691000 : 1 ≤ Hn) (hlo : t * ρ₀ + 2 ≤ w595871) (hhi : (w595871 : ℝ) ≤ 2 * t * (ρ₀ + 1)) :
    c * (k * w595871) ^ 2 * Real.log (2 * Hn) + c * k * (t * w281968 + 4 * w595871) * Real.log (24 * k * w595871) ≤
      4 * c * (k * t * (ρ₀ + 1)) ^ 2 * Real.log (2 * Hn) +
        c * (k * t) * (w281968 + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1)) := by
  have w532320 : (0 : ℝ) < k := by linarith
  have w537519 : 1 ≤ t * ρ₀ := one_le_mul_of_one_le_of_one_le ht w150613
  have w148851 : (1 : ℝ) ≤ w595871 := by linarith
  have w615223 : k * (w595871 : ℝ) ≤ 2 * (k * t * (ρ₀ + 1)) := by
    have := mul_le_mul_of_nonneg_left hhi w532320.le
    linarith
  have hL : 0 ≤ Real.log (2 * Hn) := Real.log_nonneg (by linarith)
  have hsq : (k * (w595871 : ℝ)) ^ 2 ≤ 4 * (k * t * (ρ₀ + 1)) ^ 2 := by
    have h0 : 0 ≤ k * (w595871 : ℝ) := by positivity
    calc (k * (w595871 : ℝ)) ^ 2 ≤ (2 * (k * t * (ρ₀ + 1))) ^ 2 := pow_le_pow_left₀ h0 w615223 2
      _ = 4 * (k * t * (ρ₀ + 1)) ^ 2 := by ring
  have h2 : c * (k * w595871) ^ 2 * Real.log (2 * Hn) ≤ 4 * c * (k * t * (ρ₀ + 1)) ^ 2 * Real.log (2 * Hn) := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hc) hL
    linarith
  have hpos : (0 : ℝ) < 24 * k * w595871 := by positivity
  have w502370 : Real.log (24 * k * w595871) ≤ Real.log (48 * (k * t) * (ρ₀ + 1)) :=
    Real.log_le_log hpos (by linarith)
  have w823810 : 0 ≤ Real.log (24 * k * w595871) := Real.log_nonneg (by nlinarith)
  have hb : k * (t * w281968 + 4 * w595871) ≤ k * t * (w281968 + 8 * (ρ₀ + 1)) := by linarith
  have h3 : c * k * (t * w281968 + 4 * w595871) * Real.log (24 * k * w595871) ≤
      c * (k * t) * (w281968 + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1)) := by
    have ha : 0 ≤ k * (t * w281968 + 4 * w595871) := by positivity
    calc c * k * (t * w281968 + 4 * w595871) * Real.log (24 * k * w595871)
        = c * ((k * (t * w281968 + 4 * w595871)) * Real.log (24 * k * w595871)) := by ring
      _ ≤ c * ((k * t * (w281968 + 8 * (ρ₀ + 1))) * Real.log (48 * (k * t) * (ρ₀ + 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hb w502370 w823810 (by positivity)) hc
      _ = _ := by ring
  linarith

theorem w287696 {S δ Λ a X d : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hΛ : S ^ 20 ≤ Λ)
    (ha0 : 0 < a) (ha : a ≤ S) (w579870 : 0 ≤ d) (hd : d ≤ S) (hX : X ≤ 5 * S ^ 4) :
    d * (2 * a * X) / (δ ^ 2 / (4 * a) * Λ) ≤ δ / 3 := by
  have hS0 : 0 < S := by linarith
  have w522544 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have w437587 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have w386953 : 1 ≤ δ * S := by
    rw [div_le_iff₀ hS0] at hδ
    linarith
  have h1 : d * (2 * a * X) * (12 * a) ≤ 120 * S ^ 7 := by
    have e : d * (2 * a * X) * (12 * a) = 24 * (d * a ^ 2) * X := by ring
    rw [e]
    have hda : d * a ^ 2 ≤ S * S ^ 2 := mul_le_mul hd (pow_le_pow_left₀ ha0.le ha 2) (by positivity) hS0.le
    have w143689 : 0 ≤ d * a ^ 2 := by positivity
    calc 24 * (d * a ^ 2) * X ≤ 24 * (d * a ^ 2) * (5 * S ^ 4) :=
          mul_le_mul_of_nonneg_left hX (by positivity)
      _ ≤ 24 * (S * S ^ 2) * (5 * S ^ 4) := by gcongr
      _ = 120 * S ^ 7 := by ring
  have h2 : 120 * S ^ 7 ≤ δ ^ 3 * Λ := by
    have h3 : 1 ≤ (δ * S) ^ 3 := one_le_pow₀ w386953
    have w754179 : S ^ 2 ≤ S ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h4 : 120 * S ^ 7 ≤ S ^ 17 := by
      have e : S ^ 17 = S ^ 10 * S ^ 7 := by ring
      have h7 : 0 < S ^ 7 := pow_pos hS0 7
      have : 120 ≤ S ^ 10 := by nlinarith
      rw [e]
      nlinarith
    calc 120 * S ^ 7 ≤ S ^ 17 := h4
      _ ≤ (δ * S) ^ 3 * S ^ 17 := le_mul_of_one_le_left (by positivity) h3
      _ = δ ^ 3 * S ^ 20 := by ring
      _ ≤ δ ^ 3 * Λ := by gcongr
  have key : d * (2 * a * X) / (δ ^ 2 / (4 * a) * Λ) = d * (2 * a * X) * (12 * a) / (3 * (δ ^ 2 * Λ)) := by
    field_simp
    ring
  rw [key, div_le_div_iff₀ (by positivity) (by norm_num)]
  have e : δ * (3 * (δ ^ 2 * Λ)) = 3 * (δ ^ 3 * Λ) := by ring
  rw [e]
  linarith

end w032542

end w883580.Field.v690086
