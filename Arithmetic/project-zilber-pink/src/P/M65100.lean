module
public import P.M91243
public import P.M35586
public import P.M53292
public import P.M63318
public import P.M18341
public import P.M26888
public import P.M71675

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w077875 (hH : w416668 L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : w178017 L) (sc : w816080) (g : w566519) (w465045 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : v921748 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : w446630 w c cF sc g w465045 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (w340002 : ν → ℕ) [∀ γ, NeZero (w340002 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (w257478 : ℝ) (Λ : w.w889322 sc ν w340002 a w257478), w257478 ≤ (sc.T ^ 5)⁻¹ →
      K.w702867 w340002 a → (Fintype.card ν : ℝ) ≤ w465045 ^ 4 →
    ∀ X : ∀ γ, w131897 → w778835 w.D (w340002 γ), w369767 (fun o γ => X γ o) → w225675 (Λ.v749107 X) ^ 2 ≤ w465045 ^ 6 →
    ∀ (pos w785716 : κ → ν), Function.Injective pos → Function.Injective w785716 → (∀ α β, pos α ≠ w785716 β) →
      (∀ α, Λ.part (w785716 α) = 0) →
    ∀ s : ℕ, w147085 p ∣ s → (∀ α, s ∣ w340002 (pos α) ∧ s ∣ w340002 (w785716 α)) →
    ∀ (hpos : ∀ α, K.w677233 (w340002 (pos α))) (hft : ∀ α, K.w677233 (w340002 (w785716 α))),
      (∀ α, K.w677233 (w340002 (pos α) / s)) → (∀ α, ((w340002 (pos α) / s : ℕ) : ℝ) * K.Γ ≤ 2 * w340002 (w785716 α)) →
      (∀ α, (w340002 (w785716 α) : ℝ) * K.Γ ≤ w340002 (pos α)) →
    ∀ (ω : ℕ) [NeZero ω] (W : κ → w131897 → w778835 w.D ω),
      w369767 (fun o => ((fun γ => X γ o), (fun α => W α o))) → s ∣ ω →
      (∀ α, (Fintype.card w.D : ℝ) * ω ≤ sc.τ * w340002 (pos α) / 4) →
      w530770 (w.w420401 p (Λ.v749107 X)) (w.w420401 p (K.U.w978769 (fun α => w340002 (w785716 α)) (K.w858108 hft) fun α => X (w785716 α))) ≤
        w530770 (w.w420401 p (K.U.w978769 (fun α => w340002 (pos α)) (K.w858108 hpos) fun α => X (pos α)))
                 (w.w420401 p (Λ.v749107 (w367733 w X pos W))) +
          2 * Fintype.card κ * (4 * sc.T ^ (-9 : ℤ)) * w225675 (w.w420401 p (Λ.v749107 X)) := by
  obtain ⟨c₂, hc₂⟩ := w696642.w385132 hH
  refine ⟨max c₂ 1000, le_max_right _ _, ?_⟩
  intro c hc cF hcF w sc g w465045 σ p κ _ _ K ν _ _ w340002 _ a w257478 Λ _ _ _ X hX _ pos w785716 w605780 w415816 hdisj w579418 s hPs
    hs hpos hft w990699 w160174 w429873 ω _ W w300802 w827117 _
  haveI : ∀ α, NeZero (w340002 (pos α) / s) := fun α => ⟨(w990699 α).1⟩
  obtain ⟨X₀, Z, w640087, w401013, w257099, hpr⟩ := w696642.w560447 w w340002 X pos w785716 w605780 w415816 hdisj s hs ω W w300802 w827117
  have hconj := w696642.w563005 K Λ X hX w785716 w415816 w579418 hft X₀ w640087
  have hshift := w696642.w346984 K Λ X pos w605780 hpos ω W w300802
  have hc' : c₂ ≤ c := le_trans (le_max_left _ _) hc
  have w779826 : ∀ α, w340002 (pos α) / s * K.Γ ≤ 2 * w340002 (w785716 α) := fun α => by exact_mod_cast w160174 α
  have hT : sc.T = w465045 ^ 30 := K.T_eq
  have w533739 : (100 : ℝ) ≤ w465045 := K.w509209
  have w665466 : g.β⁻¹ ≤ sc.τ := K.w654594.1.1.2
  have w874779 : sc.T ^ c ≤ g.β := K.w654594.1.2.2.2.1
  have w857782 : (1 : ℝ) ≤ sc.T := by rw [hT]; exact one_le_pow₀ (by linarith)
  have w195375 : (1 : ℝ) ≤ g.β := (one_le_pow₀ w857782).trans w874779
  have hP2 : 2 ≤ w147085 p := p.1.P.2.two_le
  have hd : (Fintype.card w.D : ℝ) ≤ w465045 := by
    have h2 : (Fintype.card w.D : ℝ) < 2 ^ Fintype.card w.D := by exact_mod_cast Nat.lt_two_pow_self
    have h3 : (2 : ℝ) ^ Fintype.card w.D ≤ (w147085 p : ℝ) ^ Fintype.card w.D :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hP2) _
    linarith [K.w534064]
  have hΓ : (g.β * w465045) ^ 3 ≤ (K.Γ : ℝ) := K.w950682
  have hτ : ∀ α, Fintype.card w.D * (w340002 (w785716 α) : ℝ) / w340002 (pos α) ≤ sc.τ / 4 := by
    intro α
    have hq : (0 : ℝ) < w340002 (pos α) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have w703557 : (0 : ℝ) ≤ w340002 (w785716 α) := by positivity
    rw [div_le_iff₀ hq]
    have w813904 : g.β * w465045 ≥ 100 := by nlinarith
    have w570746 : (g.β * w465045) ^ 3 ≥ 4 * g.β * w465045 := by
      have : (g.β * w465045) ^ 3 = (g.β * w465045) * (g.β * w465045) ^ 2 := by ring
      nlinarith [mul_pos (by linarith : (0:ℝ) < g.β) (by linarith : (0:ℝ) < w465045)]
    have hτ' : 4 * w465045 ≤ sc.τ * K.Γ := by
      have h1 : (g.β : ℝ)⁻¹ * (4 * g.β * w465045) = 4 * w465045 := by field_simp
      have h2 : (g.β : ℝ)⁻¹ * (4 * g.β * w465045) ≤ sc.τ * K.Γ :=
        mul_le_mul w665466 (w570746.le.trans hΓ) (by positivity) (by linarith [inv_pos.mpr (by linarith : (0:ℝ) < g.β)])
      linarith
    have w036682 := w429873 α
    have w551961 : 0 ≤ sc.τ := le_trans (by positivity) w665466
    nlinarith [mul_le_mul_of_nonneg_left w036682 w551961, mul_le_mul_of_nonneg_right hd w703557]
  have w713911 : ∀ α, v780494 (fun o => w.w623945 1 (w696642.w993869 w X pos W α) o ≠
      w.w623945 1 (X₀ α) o + (s : 𝓞 L) * w.w623945 1 (Z α) o) ≤ sc.τ / 4 := fun α => (hpr α).trans (hτ α)
  have hchain : dist (w.w420401 p (K.U.w978769 (fun α => w340002 (pos α)) (K.w858108 hpos) (w696642.w993869 w X pos W)))
      (w.w420401 p (K.U.w978769 (fun α => w340002 (w785716 α)) (K.w858108 hft) X₀)) ≤
      Fintype.card κ * (2 * (4 * sc.T ^ (-9 : ℤ))) := by
    rcases isEmpty_or_nonempty κ with hκ | ⟨⟨α₁⟩⟩
    · refine hc₂ c hc' cF w sc g w465045 σ p κ K (fun α => w340002 (w785716 α)) (fun α => w340002 (pos α)) hft hpos X₀
        (w696642.w993869 w X pos W) (fun α => w340002 (pos α) / s) Z w990699 w779826 w401013 w257099 0 ?_ ?_ ?_
      · rw [K.frob, map_zero, zero_pow (NeZero.ne _)]
      · have : NumberField.house ((0 : 𝓞 L) : L) = 0 := by simp [NumberField.house]
        rw [this]; simp; positivity
      · intro α; exact (hκ.false α).elim
    · refine hc₂ c hc' cF w sc g w465045 σ p κ K (fun α => w340002 (w785716 α)) (fun α => w340002 (pos α)) hft hpos X₀
        (w696642.w993869 w X pos W) (fun α => w340002 (pos α) / s) Z w990699 w779826 w401013 w257099 (s : 𝓞 L) ?_ ?_ w713911
      · rw [K.frob, map_natCast, (CharP.cast_eq_zero_iff (w637941 p.1.P) (p.1.P : ℕ) s).mpr hPs]
        exact zero_pow (by omega)
      · have h1 : NumberField.house (((s : 𝓞 L) : L)) ≤ s := by
          have e1 : ((s : 𝓞 L) : L) = (s : L) * 1 := by simp
          have e2 : NumberField.house (1 : L) = 1 := by simpa using NumberField.house_pow (1 : L) 0
          rw [e1, NumberField.house_nat_mul, e2, mul_one]
        have hsq : s ≤ w340002 (pos α₁) := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) (hs α₁).1
        have w094685 : (1 : ℝ) ≤ w340002 (pos α₁) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
        have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by
          have : Nonempty w.D := (w.v072991 1).index_nonempty
          exact_mod_cast Fintype.card_pos
        have w142431 : Real.log (w340002 (pos α₁)) ≤ w465045 := by
          have h0 : 0 ≤ Real.log (w340002 (pos α₁)) := Real.log_nonneg w094685
          nlinarith [(hpos α₁).2.2]
        have hle : 1 + NumberField.house (((s : 𝓞 L) : L)) ≤ 2 * w340002 (pos α₁) := by
          have : (s : ℝ) ≤ w340002 (pos α₁) := by exact_mod_cast hsq
          linarith
        have w986481 : 0 < 1 + NumberField.house (((s : 𝓞 L) : L)) := by
          linarith [NumberField.house_nonneg (((s : 𝓞 L) : L))]
        calc Real.log (1 + NumberField.house (((s : 𝓞 L) : L))) ≤ Real.log (2 * w340002 (pos α₁)) :=
              Real.log_le_log w986481 hle
          _ = Real.log 2 + Real.log (w340002 (pos α₁)) := Real.log_mul (by norm_num) (by linarith)
          _ ≤ 1 + w465045 := by linarith [Real.log_two_lt_d9]
          _ ≤ sc.T ^ 2 := by
              have w474264 : (w465045 ^ 30) ^ 2 = w465045 ^ 60 := by ring
              rw [hT, w474264]
              have : w465045 ≤ w465045 ^ 60 := le_self_pow₀ (by linarith) (by norm_num)
              have : 1 + w465045 ≤ w465045 ^ 2 := by nlinarith
              have : w465045 ^ 2 ≤ w465045 ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
              linarith
  rw [hconj, hshift, w044525 _ (w.w420401 p (Λ.v749107 X))]
  have hab := w366186 (w.w420401 p (Λ.v749107 X)) (w.w420401 p (K.U.w978769 (fun α => w340002 (w785716 α)) (K.w858108 hft) X₀))
    (w.w420401 p (K.U.w978769 (fun α => w340002 (pos α)) (K.w858108 hpos) (w696642.w993869 w X pos W)))
  rw [dist_comm] at hab
  have hn : 0 ≤ w225675 (w.w420401 p (Λ.v749107 X)) := dist_nonneg
  have h3 := mul_le_mul_of_nonneg_left hchain hn
  have h4 := (abs_le.mp hab).2
  nlinarith

end w883580.Field.v690086.w993584
