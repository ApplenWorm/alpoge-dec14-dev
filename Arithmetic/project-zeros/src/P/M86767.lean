module

public import P.M91504
public import P.M99929
public import P.M01237
public import P.M13864
public import P.M49432
public import P.M66125
public import P.M90079
public import P.M87764
public import P.M02249
public import P.M45855
public import P.M09036

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w146914 {R : Type*} [MetricSpace R] [w903466 R] [v767560 R] (a b c yb ub w530138 : R) (θ w417379 e : ℝ)
    (hip : w530770 a b = w530770 yb ub) (hdy : dist a yb ≤ θ) (hdu : dist b c ≤ θ) (hst : w530770 yb c ≤ w530770 yb w530138 + θ)
    (hnb : w225675 b ≤ w417379) (hny : w225675 yb ≤ w417379) (he : θ + w417379 * θ + w417379 * θ ≤ e) : w530770 yb ub ≤ w530770 yb w530138 + e := by
  have f1 := w903466.w366186 b a yb
  have f2 := w903466.w366186 yb b c
  rw [w903466.w044525 a b] at hip
  rw [w903466.w044525 b yb] at f1
  have g1 : w225675 b * dist a yb ≤ w417379 * θ := mul_le_mul hnb hdy dist_nonneg (le_trans (w903466.w603083 b) hnb)
  have g2 : w225675 yb * dist b c ≤ w417379 * θ := mul_le_mul hny hdu dist_nonneg (le_trans (w903466.w603083 yb) hny)
  have h1 := (abs_le.1 f1).2
  have h2 := (abs_le.1 f2).2
  linarith

theorem w377162 {Z : ℝ} (w512847 : 2 ≤ Z) (k κ : ℕ) :
    (Z ^ (k + κ + 6))⁻¹ + Z ^ (κ + 4) * (Z ^ (k + κ + 6))⁻¹ + Z ^ (κ + 4) * (Z ^ (k + κ + 6))⁻¹ ≤ (Z ^ k)⁻¹ := by
  have w019127 : 0 < Z := by linarith
  have hb : 1 ≤ Z ^ (κ + 4) := one_le_pow₀ (by linarith)
  have w745839 : 4 ≤ Z ^ 2 := by nlinarith
  have w462571 : Z ^ (k + κ + 6) = Z ^ k * (Z ^ (κ + 4) * Z ^ 2) := by ring
  have hk : 0 < Z ^ k := pow_pos w019127 k
  have hD : 0 < Z ^ k * (Z ^ (κ + 4) * Z ^ 2) := by positivity
  calc (Z ^ (k + κ + 6))⁻¹ + Z ^ (κ + 4) * (Z ^ (k + κ + 6))⁻¹ + Z ^ (κ + 4) * (Z ^ (k + κ + 6))⁻¹
        = (1 + 2 * Z ^ (κ + 4)) / (Z ^ k * (Z ^ (κ + 4) * Z ^ 2)) := by rw [w462571]; ring
    _ ≤ (Z ^ (κ + 4) * Z ^ 2) / (Z ^ k * (Z ^ (κ + 4) * Z ^ 2)) := by
        gcongr
        nlinarith [mul_le_mul_of_nonneg_left w745839 (le_trans zero_le_one hb)]
    _ = (Z ^ k)⁻¹ := by
        have : Z ^ (κ + 4) * Z ^ 2 ≠ 0 := by positivity
        field_simp

open Classical in
theorem w590636 (hH : v690086.w416668 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → w263970 L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, w131897 → w778835 E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.v524605 m r₁ F → E.v524605 m r₂ F' → E.w431501 (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.v886155 m (r₁ + r₂) Q →
      E.v886155 m (r₁ + r₂) (Q * E.Υ ^ 2) → E.v886155 m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, w668408 E.w E.sc m (q z)) → E.w295295 X → j₁ < E.w646443 → j₂ < E.w646443 →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      ¬ RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
      E.w039934 F F' t q X ≤
        E.w039934 F F' (Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) q X + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨w591178, hC⟩ := w474261 (L := L)
  obtain ⟨w335936, hM⟩ := w155638.w727026 hH κ
  obtain ⟨cN, hN⟩ := w155638.w305471 hH κ (k + κ + 6)
  obtain ⟨w010438, hB⟩ := w155638.w297015 hH κ
  obtain ⟨cS, hS⟩ := w155638.v815277 hH κ (k + κ + 6)
  refine ⟨w591178 + w335936 + cN + w010438 + cS, fun E hE => ?_⟩
  intro ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hcard hm1 w677183 hmn hr hF hF' w146135 hxy htx w722735 hle hQ hS1
    hS2 w224482 w255491 hqz w223311 w513829 hj₁ hj₂ hFi w504469 w441061
  have w034648 : ∀ c' : ℕ, c' ≤ w591178 + w335936 + cN + w010438 + cS → E.v364617 c' := fun _ h => hE.mono h
  have hZ2 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  obtain ⟨v, w961853, hv1, w735866⟩ := hC E (w034648 w591178 (by omega)) τ τ' w441061
  obtain ⟨-, w495259⟩ := hM E (w034648 w335936 (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 w677183 hmn hr hF hF'
    w146135 hxy htx w722735 hle hQ hS1 hS2 w224482 w255491 hqz w223311 w513829 hj₁ hj₂ hFi w504469 w441061
  obtain ⟨hdy, hdu⟩ := hN E (w034648 cN (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 w677183 hmn hr hF hF'
    w146135 hxy htx w722735 hle hQ hS1 hS2 w224482 w255491 hqz w223311 w513829 hj₁ hj₂ hFi w504469 w441061 v w961853 hv1 w735866
  obtain ⟨hny, w247376⟩ := hB E (w034648 w010438 (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 w677183 hmn hr hF hF'
    w146135 hxy htx w722735 hle hQ hS1 hS2 w224482 w255491 hqz w223311 w513829 hj₁ hj₂ hFi w504469 w441061
  have hst := hS E (w034648 cS (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 w677183 hmn hr hF hF'
    w146135 hxy htx w722735 hle hQ hS1 hS2 w224482 w255491 hqz w223311 w513829 hj₁ hj₂ hFi w504469 w441061
  obtain ⟨-, hn2, hip⟩ := w495259 v
  have w253622 : (0 : ℝ) ≤ E.Z ^ (κ + 4) := by positivity
  have hsq : E.Z ^ (2 * κ + 8) = (E.Z ^ (κ + 4)) ^ 2 := by ring
  rw [hsq] at hny w247376
  have w166715 := (pow_le_pow_iff_left₀ (w903466.w603083 _) w253622 two_ne_zero).1 hny
  have w483761 := (pow_le_pow_iff_left₀ (w903466.w603083 _) w253622 two_ne_zero).1 w247376
  have h1 : (fun z => E.v500975 (F ((Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) z).1)) =
      fun z => E.v500975 (F (t z).1) := by
    funext z
    by_cases hzy : z = y
    · subst hzy; simp [w722735]
    · rw [Function.update_of_ne hzy]
      by_cases hzx : z = x
      · subst hzx; simp [htx]
      · rw [Function.update_of_ne hzx]
  have h2 : (fun z => E.v500975 (F' ((Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) z).2)) =
      v776592 (fun z => E.v500975 (F' (t z).2)) x y := by
    funext z
    simp only [v776592]
    by_cases hzx : z = x
    · subst hzx; simp [Function.update_apply, hxy, w722735]
    · by_cases hzy : z = y
      · subst hzy; simp [Function.update_apply, hzx, htx]
      · simp [Function.update_apply, hzx, hzy]
  have hR : E.w039934 F F' (Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) q X =
      w530770 (E.S.v040221 (E.w158919 (fun z => E.v500975 (F (t z).1)) q X))
        (E.S.v040221 (E.w158919 (v776592 (fun z => E.v500975 (F' (t z).2)) x y) q X)) := by
    unfold w039934
    rw [h1, h2]
  rw [hR]
  exact w146914 _ _ _ _ _ _ _ _ _ hip hdy hdu hst (hn2.trans_le w483761) w166715 (w377162 hZ2 k κ)

end w920300.w541013

end
