module
public import P.M26888
public import P.M16074
public import P.M48304

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086.w993584.w888826
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : w178017 L} {c cF : ℕ} {sc : w816080} {g : w566519} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

theorem w174603 (K : w446630 w c cF sc g w465045 σ p κ) :
    ∃ (C : Type) (_ : Fintype C) (_ : DecidableEq C) (c₀ : C) (ul : C → 𝓞 L), ul c₀ = 0 ∧
      Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Fintype.card C ∧ 2 ≤ Fintype.card C ∧
      (Fintype.card C : ℝ) ≤ sc.T ∧ Function.Injective (fun v => p.1.ι (σ • ul v)) ∧
      (∀ v (n : ℤ), n < 0 → σ • ul v ≠ (n : 𝓞 L)) ∧ ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62 := by
  have hb := v602443.w451471 w.w949725 1
  obtain ⟨C, hC, c₀, ul, h0, hinj, -, hcard, h2, w115161, hneg⟩ := w993584.w174603 _ hb p
  obtain ⟨hnorm, hf1, hfd⟩ := w219854 p
  have hd : Module.finrank ℚ L = Fintype.card w.D := Module.finrank_eq_card_basis w.b
  have w992857 : (1 : ℝ) ≤ w465045 := le_trans (by norm_num) K.w509209
  have hP1 : (1 : ℝ) ≤ (p.1.P : ℕ) := by exact_mod_cast p.1.P.2.one_lt.le
  have w513159 : ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D ≤ w465045 := K.w534064
  have w559366 : (Fintype.card C : ℝ) ≤ w465045 := by
    have e : (Fintype.card C : ℝ) = ((p.1.P : ℕ) : ℝ) ^ w008867 L p.1.P p.1.v113605 := by
      rw [hcard, hnorm]; push_cast; rfl
    rw [e]
    calc ((p.1.P : ℕ) : ℝ) ^ w008867 L p.1.P p.1.v113605 ≤ ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D :=
          pow_le_pow_right₀ hP1 (hd ▸ hfd)
      _ ≤ w465045 := w513159
  have w438916 : w465045 ≤ sc.T := by
    rw [K.T_eq]
    calc w465045 = w465045 ^ 1 := (pow_one _).symm
      _ ≤ w465045 ^ 30 := pow_le_pow_right₀ w992857 (by norm_num)
  have w372449 : 1 ≤ Fintype.card w.D := by
    rw [← hd]; exact Module.finrank_pos
  have w704251 : ((p.1.P : ℕ) : ℝ) ≤ w465045 := by
    calc ((p.1.P : ℕ) : ℝ) = ((p.1.P : ℕ) : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D := pow_le_pow_right₀ hP1 w372449
      _ ≤ w465045 := w513159
  have hc1 : 1 ≤ w.w809109 := hb.one_le
  have w377287 : w.w809109 ^ 5 ≤ w465045 :=
    le_trans (pow_le_pow_right₀ hc1 (by norm_num)) K.w490487
  refine ⟨C, hC, Classical.decEq C, c₀, ul, h0, ?_, h2, le_trans w559366 w438916, w345054 p K.frob hinj,
    ?_, ?_⟩
  · rw [hcard, Ideal.absNorm_apply, Submodule.cardQuot_apply]; rfl
  · intro v n hn h
    have w203449 : σ • ((n : ℤ) : 𝓞 L) = (n : 𝓞 L) := map_intCast (MulSemiringAction.toRingHom _ _ σ) n
    have w573381 : ul v = (n : 𝓞 L) := by
      rw [← w203449] at h
      exact MulAction.injective σ h
    have := hneg v n w573381
    omega
  · intro v
    have w404670 : (0 : ℝ) ≤ w465045 := le_trans zero_le_one w992857
    calc NumberField.house (ul v : L) ≤ w.w809109 ^ 5 * ((p.1.P : ℕ) : ℝ) := w115161 v
      _ ≤ w465045 * w465045 := mul_le_mul w377287 w704251 (by positivity) w404670
      _ = w465045 ^ 2 := by ring
      _ ≤ w465045 ^ (30 * 62) := pow_le_pow_right₀ w992857 (by norm_num)
      _ = sc.T ^ 62 := by rw [K.T_eq, pow_mul]

end w883580.Field.v690086.w993584.w888826
