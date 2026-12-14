module

public import P.M03310
import P.M36043

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w073310

def wt {M : ℕ} (j : Fin M) (a b : ℝ≥0) : Fin M → ℝ≥0 := fun i => if i = j then a else b

theorem w780883 {M : ℕ} (j : Fin M) {a b : ℝ≥0} (ha : a ≤ 1) (hb : b ≤ 1) : wt j a b ≤ 1 := by
  intro i
  unfold wt
  split_ifs
  · exact ha
  · exact hb

theorem w667225 {M : ℕ} (j : Fin M) : wt j 1 1 = 1 := by
  funext i
  simp [wt]

theorem w452299 {M : ℕ} (j : Fin M) : wt j 1 0 = Pi.single j 1 := by
  funext i
  by_cases h : i = j
  · subst h
    simp [wt]
  · simp [wt, h]

theorem w350369 {M : ℕ} (j : Fin M) (a b a' b' : ℝ≥0) :
    ∑ i, (wt j a b i : ℝ) * wt j a' b' i = M * ((b : ℝ) * b') + ((a : ℝ) * a' - (b : ℝ) * b') := by
  have h : ∀ i, (wt j a b i : ℝ) * wt j a' b' i =
      (b : ℝ) * b' + if i = j then (a : ℝ) * a' - (b : ℝ) * b' else 0 := by
    intro i
    unfold wt
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ _)]

theorem w309807 {M : ℕ} (j : Fin M) (a b : ℝ≥0) :
    ∑ i, (wt j a b i : ℝ) ^ 2 = M * (b : ℝ) ^ 2 + ((a : ℝ) ^ 2 - (b : ℝ) ^ 2) := by
  have h : ∀ i, (wt j a b i : ℝ) ^ 2 = (b : ℝ) ^ 2 + if i = j then (a : ℝ) ^ 2 - (b : ℝ) ^ 2 else 0 := by
    intro i
    unfold wt
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ _)]

theorem w986281 {d a : ℝ} (ha : 0 ≤ a) (h : d ^ 2 ≤ a ^ 2) : d ≤ a := by
  nlinarith

theorem w559023 {Z x : ℝ} (w512847 : 1 ≤ Z) {κ : ℕ} (hx : x ≤ Z ^ (κ + 2)) (k : ℕ) :
    x * (Z ^ (k + κ + 2))⁻¹ ≤ (Z ^ k)⁻¹ := by
  have w019127 : 0 < Z := lt_of_lt_of_le one_pos w512847
  have w311743 : Z ≠ 0 := w019127.ne'
  calc x * (Z ^ (k + κ + 2))⁻¹ ≤ Z ^ (κ + 2) * (Z ^ (k + κ + 2))⁻¹ :=
        mul_le_mul_of_nonneg_right hx (inv_nonneg.2 (pow_pos w019127 _).le)
    _ = (Z ^ k)⁻¹ := by
        rw [show Z ^ (k + κ + 2) = Z ^ k * Z ^ (κ + 2) by ring]
        field_simp

theorem w500968 {Z : ℝ} (w512847 : 100 ≤ Z) (κ : ℕ) : 6 * Z ^ κ ≤ Z ^ (κ + 2) := by
  have w019127 : 0 ≤ Z := by linarith
  have w518767 : 6 ≤ Z * Z := by nlinarith
  calc 6 * Z ^ κ ≤ (Z * Z) * Z ^ κ := mul_le_mul_of_nonneg_right w518767 (pow_nonneg w019127 κ)
    _ = Z ^ (κ + 2) := by ring

end w073310

theorem w069971 (hH : v690086.w416668 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w958371, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ j : Fin F.M, w530770 (E.S.v040221 F.C) (E.S.v040221 (F.w292559 j)) ≤ F.v990159 ^ 2 + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := w814698 hH κ ((k + κ + 2) * 2)
  obtain ⟨c₂, h₂⟩ := w463646 hH κ ((k + κ + 2) * 2)
  obtain ⟨c₃, h₃⟩ := w375888 hH κ ((k + κ + 2) * 2)
  obtain ⟨c₄, h₄⟩ := w669632 (L := L)
  obtain ⟨w319233, h₅⟩ := w222355 (L := L) κ
  refine ⟨c₁ + c₂ + c₃ + c₄ + w319233, fun E hE F hM j => ?_⟩
  have w400209 : E.v364617 c₁ := hE.mono (by omega)
  have w238992 : E.v364617 c₂ := hE.mono (by omega)
  have w303042 : E.v364617 c₃ := hE.mono (by omega)
  have w370334 : E.v364617 c₄ := hE.mono (by omega)
  have w565682 : E.v364617 w319233 := hE.mono (by omega)
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w019127 : (0 : ℝ) < E.Z := by linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (E.Z ^ (k + κ + 2))⁻¹ := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hr1 : r ≤ 1 := by rw [hr]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have he : (E.Z ^ ((k + κ + 2) * 2))⁻¹ = r ^ 2 := by rw [hr, pow_mul, inv_pow]
  have hC : F.C = F.w351293 (w073310.wt j 1 1) := by rw [w073310.w667225, F.w952264]
  have hx : F.w292559 j = F.w351293 (w073310.wt j 1 0) := by rw [w073310.w452299, F.w692985]
  have w386738 : w073310.wt j 1 1 ≤ 1 := w073310.w780883 j le_rfl le_rfl
  have w117195 : w073310.wt j 1 0 ≤ 1 := w073310.w780883 j le_rfl zero_le_one
  have hw01 : w073310.wt j 0 1 ≤ 1 := w073310.w780883 j zero_le_one le_rfl
  have hnx : w225675 (F.w292559 j) = F.v990159 := h₄ E w370334 F j
  have w834021 : 0 ≤ F.v990159 := by rw [← hnx]; exact dist_nonneg
  have w621878 : F.v990159 ≤ E.Z ^ (κ + 1) := by
    have := (h₅ E w565682 F hM _ w117195).2.2
    rwa [← hx, hnx] at this
  have w929843 : w225675 F.C ^ 2 ≤ F.M * F.v990159 ^ 2 + r ^ 2 := by
    have := h₃ E w303042 F hM _ w386738
    rw [w073310.w309807, he, ← hC] at this
    push_cast at this
    linarith
  have hny : w225675 (F.w351293 (w073310.wt j 0 1)) ^ 2 ≤ (F.M - 1) * F.v990159 ^ 2 + r ^ 2 := by
    have := h₃ E w303042 F hM _ hw01
    rw [w073310.w309807, he] at this
    push_cast at this
    linarith
  have w417284 : F.v990159 ^ 2 - r ^ 2 ≤ w530770 F.C (F.w292559 j) := by
    have := h₂ E w238992 F hM _ _ w386738 w117195
    rw [w073310.w350369, he, ← hC, ← hx] at this
    push_cast at this
    linarith
  have w688451 : (F.M - 1) * F.v990159 ^ 2 - r ^ 2 ≤ w530770 F.C (F.w351293 (w073310.wt j 0 1)) := by
    have := h₂ E w238992 F hM _ _ w386738 hw01
    rw [w073310.w350369, he, ← hC] at this
    push_cast at this
    linarith
  have hO := h₁ E w400209 F hM (w073310.wt j 0 1) j hw01 (by simp [w073310.wt])
  rw [he] at hO
  have hxy : w530770 (F.w292559 j) (F.w351293 (w073310.wt j 0 1)) ≤ r ^ 2 :=
    (w964170.w917336 E.S _ _).trans hO.1
  have w110546 : dist F.C (F.w292559 j ⊞₂ F.w351293 (w073310.wt j 0 1)) ≤ 3 * r := by
    apply w073310.w986281 (by linarith)
    have hsq := v758105 F.C (F.w292559 j ⊞₂ F.w351293 (w073310.wt j 0 1))
    have w046396 := w909958 (F.w292559 j) (F.w351293 (w073310.wt j 0 1))
    have w635787 := w828581 F.C (F.w292559 j) (F.w351293 (w073310.wt j 0 1))
    rw [hsq, w046396, hnx]
    linarith
  have w469865 : dist (E.S.v040221 (F.w292559 j ⊞₂ F.w351293 (w073310.wt j 0 1)))
      (E.S.v040221 (F.w292559 j) ⊞₂ E.S.v040221 (F.w351293 (w073310.wt j 0 1))) ≤ 2 * r := by
    apply w073310.w986281 (by linarith)
    have hsq := w379801.w704844.w224839 E.S (F.w292559 j) (F.w351293 (w073310.wt j 0 1))
    linarith [hO.1, hO.2]
  have hD : dist (E.S.v040221 F.C) (E.S.v040221 (F.w292559 j) ⊞₂ E.S.v040221 (F.w351293 (w073310.wt j 0 1))) ≤ 5 * r := by
    have h1 := w379801.w704844.w167573 E.S F.C (F.w292559 j ⊞₂ F.w351293 (w073310.wt j 0 1))
    have h2 := dist_triangle (E.S.v040221 F.C) (E.S.v040221 (F.w292559 j ⊞₂ F.w351293 (w073310.wt j 0 1)))
      (E.S.v040221 (F.w292559 j) ⊞₂ E.S.v040221 (F.w351293 (w073310.wt j 0 1)))
    linarith
  have hL := w357961.w903466.w000746 (E.S.v040221 (F.w292559 j)) (E.S.v040221 F.C)
    (E.S.v040221 (F.w292559 j) ⊞₂ E.S.v040221 (F.w351293 (w073310.wt j 0 1)))
  rw [w357961.w903466.w539883.w319931, w379801.w704844.w659298, hnx] at hL
  have w643909 := mul_le_mul_of_nonneg_left hD w834021
  have hnum : (5 * F.v990159 + 1) * r ≤ (E.Z ^ k)⁻¹ := by
    rw [hr]
    apply w073310.w559023 (by linarith)
    have hp1 : (1 : ℝ) ≤ E.Z ^ (κ + 1) := one_le_pow₀ (by linarith)
    have w694113 : E.Z ^ (κ + 2) = E.Z ^ (κ + 1) * E.Z := by ring
    rw [w694113]
    nlinarith
  have w227885 : r ^ 2 ≤ r := by nlinarith
  rw [w044525]
  linarith [hO.1]

theorem w976389 (hH : v690086.w416668 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w958371, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ (j : Fin F.M) (t : ℝ≥0), 1 ≤ t → (t : ℝ) ≤ E.Z ^ κ →
      dist (E.S.v040221 F.C ⊞₂ t • E.S.v040221 (F.w292559 j))
          ((1 + t) • E.S.v040221 (F.w351293 fun i => if i = j then 1 else (1 + t)⁻¹)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₀, h₀⟩ := w069971 hH κ ((k + κ + 2) * 2)
  obtain ⟨c₂, h₂⟩ := w463646 hH κ ((k + κ + 2) * 2)
  obtain ⟨c₃, h₃⟩ := w375888 hH κ ((k + κ + 2) * 2)
  obtain ⟨c₄, h₄⟩ := w669632 (L := L)
  refine ⟨c₀ + c₂ + c₃ + c₄, fun E hE F hM j t w038255 w400802 => ?_⟩
  have w076856 : E.v364617 c₀ := hE.mono (by omega)
  have w238992 : E.v364617 c₂ := hE.mono (by omega)
  have w303042 : E.v364617 c₃ := hE.mono (by omega)
  have w370334 : E.v364617 c₄ := hE.mono (by omega)
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w019127 : (0 : ℝ) < E.Z := by linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (E.Z ^ (k + κ + 2))⁻¹ := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have he : (E.Z ^ ((k + κ + 2) * 2))⁻¹ = r ^ 2 := by rw [hr, pow_mul, inv_pow]
  have w833424 : (1 : ℝ) ≤ t := by exact_mod_cast w038255
  have w846707 : (0 : ℝ) ≤ t := t.2
  have hsle : ((1 + t)⁻¹ : ℝ≥0) ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
  have hs1 : (1 + (t : ℝ)) * (((1 + t)⁻¹ : ℝ≥0) : ℝ) = 1 := by
    have h1t : (0 : ℝ) < 1 + t := by positivity
    push_cast
    field_simp
  have hs0 : (0 : ℝ) ≤ (((1 + t)⁻¹ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  change dist _ ((1 + t) • E.S.v040221 (F.w351293 (w073310.wt j 1 (1 + t)⁻¹))) ≤ _
  have hC : F.C = F.w351293 (w073310.wt j 1 1) := by rw [w073310.w667225, F.w952264]
  have hx : F.w292559 j = F.w351293 (w073310.wt j 1 0) := by rw [w073310.w452299, F.w692985]
  have w386738 : w073310.wt j 1 1 ≤ 1 := w073310.w780883 j le_rfl le_rfl
  have w117195 : w073310.wt j 1 0 ≤ 1 := w073310.w780883 j le_rfl zero_le_one
  have w613916 : w073310.wt j 1 (1 + t)⁻¹ ≤ 1 := w073310.w780883 j le_rfl hsle
  have hnx : w225675 (F.w292559 j) = F.v990159 := h₄ E w370334 F j
  have w754444 : w530770 (E.S.v040221 F.C) (E.S.v040221 (F.w292559 j)) ≤ F.v990159 ^ 2 + r ^ 2 := by
    have := h₀ E w076856 F hM j
    rwa [he] at this
  have w930499 : w530770 F.C (F.w292559 j) ≤ F.v990159 ^ 2 + r ^ 2 := (w964170.w917336 E.S _ _).trans w754444
  have w929843 : w225675 F.C ^ 2 ≤ F.M * F.v990159 ^ 2 + r ^ 2 := by
    have := h₃ E w303042 F hM _ w386738
    rw [w073310.w309807, he, ← hC] at this
    push_cast at this
    linarith
  have w417284 : F.v990159 ^ 2 - r ^ 2 ≤ w530770 F.C (F.w292559 j) := by
    have := h₂ E w238992 F hM _ _ w386738 w117195
    rw [w073310.w350369, he, ← hC, ← hx] at this
    push_cast at this
    linarith
  generalize hY : F.w351293 (w073310.wt j 1 (1 + t)⁻¹) = Y
  have w981415 : w225675 Y ^ 2 ≤ (F.M * (((1 + t)⁻¹ : ℝ≥0) : ℝ) ^ 2 + (1 - (((1 + t)⁻¹ : ℝ≥0) : ℝ) ^ 2)) * F.v990159 ^ 2 + r ^ 2 := by
    have := h₃ E w303042 F hM _ w613916
    rw [w073310.w309807, he, hY] at this
    simpa using this
  have w076671 : (F.M * (((1 + t)⁻¹ : ℝ≥0) : ℝ) + (1 - (((1 + t)⁻¹ : ℝ≥0) : ℝ))) * F.v990159 ^ 2 - r ^ 2 ≤ w530770 Y F.C := by
    have := h₂ E w238992 F hM _ _ w613916 w386738
    rw [w073310.w350369, he, ← hC, hY] at this
    simpa using this
  have w974646 : F.v990159 ^ 2 - r ^ 2 ≤ w530770 Y (F.w292559 j) := by
    have := h₂ E w238992 F hM _ _ w613916 w117195
    rw [w073310.w350369, he, ← hx, hY] at this
    simpa using this
  generalize hs : (((1 + t)⁻¹ : ℝ≥0) : ℝ) = s at hs1 hs0 w981415 w076671
  have w110546 : dist (E.S.v040221 F.C ⊞₂ t • E.S.v040221 (F.w292559 j)) (E.S.v040221 (F.C ⊞₂ t • F.w292559 j)) ≤ 2 * t * r := by
    rw [dist_comm]
    apply w073310.w986281 (mul_nonneg (by positivity) hr0)
    have hsq := w379801.w704844.w224839 E.S F.C (t • F.w292559 j)
    rw [w379801.w704844.w048352, w659468, w659468] at hsq
    have h2 : (t : ℝ) * w530770 (E.S.v040221 F.C) (E.S.v040221 (F.w292559 j)) - t * w530770 F.C (F.w292559 j) ≤ t * (2 * r ^ 2) := by
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (by linarith) w846707
    have h3 : (t : ℝ) * (2 * r ^ 2) ≤ t * t * (2 * r ^ 2) := by
      have : (t : ℝ) ≤ t * t := by nlinarith
      exact mul_le_mul_of_nonneg_right this (by positivity)
    linarith
  have w469865 : dist (F.C ⊞₂ t • F.w292559 j) ((1 + t) • Y) ≤ 2 * (1 + t) * r := by
    apply w073310.w986281 (mul_nonneg (by positivity) hr0)
    have hsq := v758105 (F.C ⊞₂ t • F.w292559 j) ((1 + t) • Y)
    have w046396 := w909958 F.C (t • F.w292559 j)
    rw [w889675, w659468, w044525 (F.C ⊞₂ t • F.w292559 j) Y] at hsq
    rw [w889675, w659468, hnx] at w046396
    have w635787 := w828581 Y F.C (t • F.w292559 j)
    rw [w659468] at w635787
    rw [hsq, w046396]
    push_cast at w635787 ⊢
    have hA : (1 + (t : ℝ)) ^ 2 * w225675 Y ^ 2 ≤
        (1 + (t : ℝ)) ^ 2 * ((F.M * s ^ 2 + (1 - s ^ 2)) * F.v990159 ^ 2 + r ^ 2) :=
      mul_le_mul_of_nonneg_left w981415 (by positivity)
    have hB0 : (F.M * s + (1 - s)) * F.v990159 ^ 2 - r ^ 2 + t * (F.v990159 ^ 2 - r ^ 2) ≤ w530770 Y (F.C ⊞₂ t • F.w292559 j) := by
      have := mul_le_mul_of_nonneg_left w974646 w846707
      linarith
    have hB : (1 + (t : ℝ)) * ((F.M * s + (1 - s)) * F.v990159 ^ 2 - r ^ 2 + t * (F.v990159 ^ 2 - r ^ 2)) ≤
        (1 + t) * w530770 Y (F.C ⊞₂ t • F.w292559 j) :=
      mul_le_mul_of_nonneg_left hB0 (by positivity)
    have w660189 : (t : ℝ) * w530770 F.C (F.w292559 j) ≤ t * (F.v990159 ^ 2 + r ^ 2) := mul_le_mul_of_nonneg_left w930499 w846707
    have w774279 : (1 + (t : ℝ)) ^ 2 * ((F.M * s ^ 2 + (1 - s ^ 2)) * F.v990159 ^ 2 + r ^ 2) =
        (F.M + (1 + t) ^ 2 - 1) * F.v990159 ^ 2 + (1 + t) ^ 2 * r ^ 2 := by
      linear_combination (F.M - 1) * ((1 + t) * s + 1) * F.v990159 ^ 2 * hs1
    have w932084 : (1 + (t : ℝ)) * ((F.M * s + (1 - s)) * F.v990159 ^ 2 - r ^ 2 + t * (F.v990159 ^ 2 - r ^ 2)) =
        (F.M + t) * F.v990159 ^ 2 + t * (1 + t) * F.v990159 ^ 2 - (1 + t) ^ 2 * r ^ 2 := by
      linear_combination (F.M - 1) * F.v990159 ^ 2 * hs1
    have w592256 : 0 ≤ (t : ℝ) ^ 2 * r ^ 2 := by positivity
    linarith only [hA, hB, w660189, w774279, w932084, w929843, w592256]
  have w999239 : dist (E.S.v040221 (F.C ⊞₂ t • F.w292559 j)) ((1 + t) • E.S.v040221 Y) ≤ 2 * (1 + t) * r := by
    rw [← w379801.w704844.w048352]
    exact (w379801.w704844.w167573 E.S _ _).trans w469865
  have hnum : (2 + 4 * (t : ℝ)) * r ≤ (E.Z ^ k)⁻¹ := by
    rw [hr]
    apply w073310.w559023 (by linarith)
    have w911673 := w073310.w500968 w512847 κ
    linarith
  have w631905 := dist_triangle (E.S.v040221 F.C ⊞₂ t • E.S.v040221 (F.w292559 j)) (E.S.v040221 (F.C ⊞₂ t • F.w292559 j))
    ((1 + t) • E.S.v040221 Y)
  linarith


end w920300.w541013

end
