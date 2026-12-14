module
public import P.M37242

@[expose] public section

noncomputable section

namespace w920300.w196431.w806347

open w357961 w357961.w903466 w357961.w080701 w883580.Field w920300.w196431 w920300.w196431.v556251
open scoped NNReal NumberField

namespace w472287

theorem w269459 {w : ℝ} (hw : 0 ≤ w) : Real.log (1 + w) ≤ 2 * Real.sqrt w := by
  have h1 : 0 < Real.sqrt (1 + w) := Real.sqrt_pos.mpr (by linarith)
  have h2 : Real.log (1 + w) = 2 * Real.log (Real.sqrt (1 + w)) := by
    rw [Real.log_sqrt (by linarith)]
    ring
  have h3 := Real.log_le_sub_one_of_pos h1
  have h4 : Real.sqrt (1 + w) ≤ 1 + Real.sqrt w := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt hw, Real.sqrt_nonneg w]
  rw [h2]
  linarith

theorem w882965 {w : ℝ} (hw : 0 ≤ w) : Real.log (1 + w) ^ 2 ≤ 4 * w := by
  have h1 := w269459 hw
  have h0 : 0 ≤ Real.log (1 + w) := Real.log_nonneg (by linarith)
  have h2 : Real.log (1 + w) ^ 2 ≤ (2 * Real.sqrt w) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have h3 : (2 * Real.sqrt w) ^ 2 = 4 * w := by
    rw [mul_pow, Real.sq_sqrt hw]
    ring
  linarith

theorem w785592 {C₀ w809109 R w912200 Λ b : ℝ} (hC₀ : 0 < C₀) (w336675 : 1 ≤ w809109) (hR : 1 ≤ R) (w235826 : 0 ≤ w912200)
    (w437587 : 0 ≤ Λ) (w350689 : 1 ≤ w912200 + 1 + Λ)
    (hb : b ≤ 2 * w809109 * (w912200 + R * Λ + 1 + 2 * C₀ * w809109 * R * Λ ^ 2) + (R + 8 * C₀ * w809109 * R)) :
    b ≤ (12 * C₀ + 7) * w809109 ^ 2 * R * (w912200 + 1 + Λ) ^ 2 := by
  set a := w912200 + 1 + Λ with ha
  have w674354 : w912200 ≤ a := by linarith only [ha, w437587]
  have w350875 : Λ ≤ a := by linarith only [ha, w235826]
  have w221876 : 0 ≤ R := by linarith only [hR]
  have w628739 : 0 ≤ w809109 := by linarith only [w336675]
  have ha0 : 0 ≤ a := by linarith only [w350689]
  set q := w809109 ^ 2 * R * a ^ 2 with hq
  have hA : a ≤ a ^ 2 := by nlinarith only [w350689]
  have hcc : w809109 ≤ w809109 ^ 2 := by nlinarith only [w336675]
  have hm : w809109 * a ≤ w809109 ^ 2 * a ^ 2 := mul_le_mul hcc hA ha0 (sq_nonneg w809109)
  have w255358 : w809109 ^ 2 * a ^ 2 ≤ q := by
    have e : q = (w809109 ^ 2 * a ^ 2) * R := by rw [hq]; ring
    rw [e]
    exact le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hR
  have hca : w809109 * a ≤ q := hm.trans w255358
  have w898830 : w809109 * R * a ≤ q := by
    have e1 : w809109 * R * a = R * (w809109 * a) := by ring
    have e2 : q = R * (w809109 ^ 2 * a ^ 2) := by rw [hq]; ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hm w221876
  have t1 : w809109 * w912200 ≤ q := (mul_le_mul_of_nonneg_left w674354 w628739).trans hca
  have t2 : w809109 * R * Λ ≤ q := (mul_le_mul_of_nonneg_left w350875 (mul_nonneg w628739 w221876)).trans w898830
  have w823203 : w809109 ≤ q := (le_mul_of_one_le_right w628739 w350689).trans hca
  have w748634 : w809109 ^ 2 * R * Λ ^ 2 ≤ q :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w437587 w350875 2) (mul_nonneg (sq_nonneg _) w221876)
  have w673434 : w809109 * R ≤ q := (le_mul_of_one_le_right (mul_nonneg w628739 w221876) w350689).trans w898830
  have w874698 : R ≤ q := (le_mul_of_one_le_left w221876 w336675).trans w673434
  have w128042 := mul_le_mul_of_nonneg_left w748634 hC₀.le
  have w794124 := mul_le_mul_of_nonneg_left w673434 hC₀.le
  have e : 2 * w809109 * (w912200 + R * Λ + 1 + 2 * C₀ * w809109 * R * Λ ^ 2) + (R + 8 * C₀ * w809109 * R) =
      2 * (w809109 * w912200) + 2 * (w809109 * R * Λ) + 2 * w809109 + 4 * (C₀ * (w809109 ^ 2 * R * Λ ^ 2)) + R +
        8 * (C₀ * (w809109 * R)) := by ring
  have e' : (12 * C₀ + 7) * w809109 ^ 2 * R * a ^ 2 = 12 * (C₀ * q) + 7 * q := by rw [hq]; ring
  rw [e']
  rw [e] at hb
  linarith only [hb, t1, t2, w823203, w128042, w874698, w794124]

end w472287

open w472287 in
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] in
theorem w993851 : ∃ C : ℝ, 1 ≤ C ∧ ∀ (h : v166225 L) (w809109 : ℝ) (m0 : ℕ), v602443 h w809109 m0 →
    ∀ (p : v921748 L) (s : v750023 h p) (x : h.W.M.F) (R B w779333 δ : ℝ), 1 ≤ R → 0 < δ → δ ≤ 1 →
      s.v725453 ≤ w779333 → h.IsRat x R (B + R * Real.log (2 * R * (1 + h.w866283 p * w779333) / δ)) →
      w225675 (w962033 x) * (1 + h.w866283 p * w779333) ≤ δ →
      (h.v485645 p).b ((w590413 h.toExt).φ x) s.v749107 ≤
        C * w809109 ^ 2 * R * (max B 0 + 1 + Real.log (2 * R * (1 + w779333) / δ)) ^ 2 := by
  obtain ⟨C₀, hC₀, H⟩ := w973297 (L := L)
  refine ⟨12 * C₀ + 7, by linarith only [hC₀], ?_⟩
  intro h w809109 m0 hL p s x R B w779333 δ hR hδ hδ1 hlen hx w254702
  set w := h.w866283 p with w032782
  have w916902 : 100 ≤ w809109 := hL.hundred
  have w628739 : 0 ≤ w809109 := by linarith only [w916902]
  have w221876 : 0 ≤ R := by linarith only [hR]
  have w110546 : (1 : ℝ) ≤ Fintype.card h.D :=
    Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr h.b.index_nonempty)
  have hdc : (Fintype.card h.D : ℝ) ≤ w809109 := hL.w242273
  have hP2 : (2 : ℝ) ≤ (p.1.P : ℕ) := by exact_mod_cast p.1.P.2.two_le
  have w011886 : Real.log 2 ≤ Real.log (p.1.P : ℕ) := Real.log_le_log (by norm_num) hP2
  have w203211 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith only [this]
  have w721472 : w = Real.log (p.1.P : ℕ) / Fintype.card h.D := rfl
  have w579870 : (0 : ℝ) < Fintype.card h.D := by linarith only [w110546]
  have hw0 : 0 < w := by
    rw [w721472]
    exact div_pos (by linarith only [w203211, w011886]) w579870
  have hwc : 1 ≤ 2 * w809109 * w := by
    rw [w721472, mul_div_assoc', le_div_iff₀ w579870]
    have := mul_le_mul_of_nonneg_left (le_of_lt (w203211.trans_le w011886)) w628739
    linarith only [this, hdc]
  have hlen0 : 0 ≤ s.v725453 := s.w017880
  have w144534 : 0 ≤ w779333 := le_trans hlen0 hlen
  have w089985 : 0 ≤ w * w779333 := mul_nonneg hw0.le w144534
  have w342679 : 0 ≤ w * s.v725453 := mul_nonneg hw0.le hlen0
  have hwl : w * s.v725453 ≤ w * w779333 := mul_le_mul_of_nonneg_left hlen hw0.le
  have w929615 : w225675 (w962033 x) * (1 + w * s.v725453) ≤ 1 := by
    have w143865 : 0 ≤ w225675 (w962033 x) := w603083 _
    have h2 : w225675 (w962033 x) * (1 + w * s.v725453) ≤ w225675 (w962033 x) * (1 + w * w779333) :=
      mul_le_mul_of_nonneg_left (by linarith only [hwl]) w143865
    linarith only [h2, w254702, hδ1]
  have key := H h w809109 m0 hL p s x R _ hx hR w929615
  set Λ := Real.log (2 * R * (1 + w779333) / δ) with w610340
  set ℓ := Real.log (1 + w) with w784317
  set l1 := Real.log (2 * R * (1 + w * w779333) / δ) with w215891
  set w079641 := Real.log (2 * R * (1 + w * s.v725453)) with w395339
  have w530440 : R ≤ R * (1 + w779333) := le_mul_of_one_le_right w221876 (by linarith only [w144534])
  have w583568 : 2 ≤ 2 * R * (1 + w779333) / δ := by
    rw [le_div_iff₀ hδ]
    nlinarith only [w530440, hδ1, hR]
  have w437587 : 0 ≤ Λ := Real.log_nonneg (by linarith only [w583568])
  have w122429 : 0 ≤ ℓ := Real.log_nonneg (by linarith only [hw0])
  have w305967 : ℓ ≤ w := by
    have := Real.log_le_sub_one_of_pos (by linarith only [hw0] : (0 : ℝ) < 1 + w)
    linarith only [this]
  have w788689 : ℓ ^ 2 ≤ 4 * w := w882965 hw0.le
  have w986481 : 0 < 2 * R * (1 + w * w779333) := by nlinarith only [w089985, hR]
  have w239942 : l1 ≤ Λ + ℓ := by
    rw [w215891, w610340, w784317, ← Real.log_mul (by linarith only [w583568]) (by linarith only [hw0])]
    apply Real.log_le_log (div_pos w986481 hδ)
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hδ]
    have : 0 ≤ 2 * R * (w + w779333) := mul_nonneg (by linarith only [hR]) (by linarith only [hw0, w144534])
    nlinarith only [this]
  have w174047 : 1 ≤ 2 * R * (1 + w * s.v725453) := by
    have : 0 ≤ R * (w * s.v725453) := mul_nonneg w221876 w342679
    nlinarith only [this, hR]
  have w746835 : 0 ≤ w079641 := Real.log_nonneg w174047
  have w327265 : w079641 ≤ l1 := by
    apply Real.log_le_log (by linarith only [w174047])
    rw [le_div_iff₀ hδ]
    have h3 := mul_le_mul_of_nonneg_left hwl (by linarith only [hR] : (0 : ℝ) ≤ 2 * R)
    have h4 : 0 ≤ 2 * R * (1 + w * s.v725453) * (1 - δ) :=
      mul_nonneg (by linarith only [w174047]) (by linarith only [hδ1])
    nlinarith only [h3, h4]
  have w283366 : w079641 ^ 2 ≤ 2 * Λ ^ 2 + 8 * w := by
    have h1 : w079641 ^ 2 ≤ (Λ + ℓ) ^ 2 := pow_le_pow_left₀ w746835 (w327265.trans w239942) 2
    nlinarith only [h1, sq_nonneg (Λ - ℓ), w788689]
  have w790301 : B ≤ max B 0 := le_max_left _ _
  have w235826 : 0 ≤ max B 0 := le_max_right _ _
  set b := (h.v485645 p).b ((w590413 h.toExt).φ x) s.v749107 with w749989
  have w801512 : 0 ≤ C₀ * w809109 * R := mul_nonneg (mul_nonneg hC₀.le w628739) w221876
  have w597482 : 0 ≤ max B 0 + R * Λ + 1 + 2 * C₀ * w809109 * R * Λ ^ 2 := by
    have h1 : 0 ≤ R * Λ := mul_nonneg w221876 w437587
    have h2 : 0 ≤ C₀ * w809109 * R * Λ ^ 2 := mul_nonneg w801512 (sq_nonneg _)
    linarith only [h1, h2, w235826]
  have hwb : w * b ≤ (max B 0 + R * Λ + 1 + 2 * C₀ * w809109 * R * Λ ^ 2) + w * (R + 8 * C₀ * w809109 * R) := by
    have e1 : R * l1 ≤ R * Λ + R * w := by
      have h1 : l1 ≤ Λ + w := by linarith only [w239942, w305967]
      have h2 := mul_le_mul_of_nonneg_left h1 w221876
      linarith only [h2, mul_add R Λ w]
    have e2 : C₀ * w809109 * R * w079641 ^ 2 ≤ C₀ * w809109 * R * (2 * Λ ^ 2 + 8 * w) :=
      mul_le_mul_of_nonneg_left w283366 w801512
    nlinarith only [key, e1, e2, w790301]
  have w700477 : b ≤ 2 * w809109 * (max B 0 + R * Λ + 1 + 2 * C₀ * w809109 * R * Λ ^ 2) + (R + 8 * C₀ * w809109 * R) := by
    have h1 := le_mul_of_one_le_left w597482 hwc
    have h2 : w * b ≤ w * (2 * w809109 * (max B 0 + R * Λ + 1 + 2 * C₀ * w809109 * R * Λ ^ 2) +
        (R + 8 * C₀ * w809109 * R)) := by nlinarith only [hwb, h1]
    exact le_of_mul_le_mul_left h2 hw0
  have w336675 : 1 ≤ w809109 := by linarith only [w916902]
  have w350689 : 1 ≤ max B 0 + 1 + Λ := by linarith only [w235826, w437587]
  exact w785592 hC₀ w336675 hR w235826 w437587 w350689 w700477

end w920300.w196431.w806347
