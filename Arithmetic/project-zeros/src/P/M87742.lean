module

public import P.M85473
public import P.M75290
public import P.M14356
public import P.M42866
public import P.M12002
public import P.M03310
public import P.M58109

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w620111

theorem w290242 {Z x : ℝ} (w512847 : 1 ≤ Z) {κ : ℕ} (hx : x ≤ Z ^ κ) (j : ℕ) :
    x * (Z ^ (j + κ))⁻¹ ≤ (Z ^ j)⁻¹ := by
  have w019127 : 0 < Z := lt_of_lt_of_le one_pos w512847
  calc x * (Z ^ (j + κ))⁻¹ ≤ Z ^ κ * (Z ^ (j + κ))⁻¹ :=
        mul_le_mul_of_nonneg_right hx (inv_nonneg.2 (pow_pos w019127 _).le)
    _ = (Z ^ j)⁻¹ := by rw [pow_add]; field_simp

theorem w598026 {Z : ℝ} (w512847 : 2 ≤ Z) (j : ℕ) : 2 * (Z ^ (j + 1))⁻¹ ≤ (Z ^ j)⁻¹ := by
  have w019127 : 0 < Z := by linarith
  have hq : 0 < Z ^ j := pow_pos w019127 j
  rw [pow_succ, mul_inv, ← mul_assoc, mul_comm 2, mul_assoc]
  have : 2 * Z⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one w019127]; exact w512847
  calc (Z ^ j)⁻¹ * (2 * Z⁻¹) ≤ (Z ^ j)⁻¹ * 1 := mul_le_mul_of_nonneg_left this (inv_nonneg.2 hq.le)
    _ = (Z ^ j)⁻¹ := mul_one _

def v777704 {M : ℕ} (A : Finset (Fin M)) : Fin M → ℝ≥0 := fun j => if j ∈ A then 1 else 0

theorem w657864 {M : ℕ} (A : Finset (Fin M)) : v777704 A ≤ 1 := by
  intro j
  unfold v777704
  split_ifs
  · exact le_rfl
  · exact zero_le_one

theorem w162761 {M : ℕ} (i : Fin M) : (Pi.single i 1 : Fin M → ℝ≥0) ≤ 1 := by
  intro j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem inv_le_one' {M : ℕ} : (fun _ : Fin M => (M : ℝ≥0)⁻¹) ≤ 1 := by
  intro j
  exact inv_le_one_of_one_le₀ (by exact_mod_cast j.pos)

theorem w919473 {E : w541013 L} (F : E.w958371) (A : Finset (Fin F.M)) :
    v024065.v804236 Finset.univ F.w292559 A = F.w351293 (v777704 A) := by
  unfold v024065.v804236 w958371.w351293 v777704
  congr 1
  funext j
  split_ifs <;> simp

theorem w468435 {M : ℕ} (x : ℝ) : (∑ _j : Fin M, (((M : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ^ 2) * x = x / M := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_inv,
    NNReal.coe_natCast]
  rcases Nat.eq_zero_or_pos M with h0 | h0
  · simp [h0]
  · have : (M : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
    field_simp

theorem w452715 {M : ℕ} (j : Fin M) :
    (∑ i : Fin M, ((Pi.single j 1 : Fin M → ℝ≥0) i : ℝ) * (((M : ℝ≥0)⁻¹ : ℝ≥0) : ℝ)) = (M : ℝ)⁻¹ := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · intro h
    exact absurd (Finset.mem_univ j) h

end w620111

theorem w598261 (hH : v690086.w416668 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w958371, (F.M : ℝ) ≤ E.Z ^ κ →
      ∀ n : E.S.X, E.S.w907786 n = 0 → dist n v887503.o ≤ E.A * E.Z ^ κ →
        ∑ j, E.S.b (F.w292559 j) n ≤ E.S.b F.C n + E.g.β * (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, h₁⟩ := w765239 (L := L) (κ + 1) (k + κ)
  obtain ⟨c₂, h₂⟩ := w814698 hH κ (k' + 1)
  obtain ⟨c₃, h₃⟩ := w222355 (L := L) κ
  refine ⟨max c₁ (max c₂ c₃), fun E hE F hM n w143865 hnd => ?_⟩
  have w400209 : E.v364617 c₁ := hE.mono (le_max_left _ _)
  have w238992 : E.v364617 c₂ := hE.mono ((le_max_left _ _).trans (le_max_right _ _))
  have w303042 : E.v364617 c₃ := hE.mono ((le_max_right _ _).trans (le_max_right _ _))
  have w512847 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w081952 : (1 : ℝ) ≤ E.Z := by linarith
  have w646646 : (0 : ℝ) ≤ F.M := Nat.cast_nonneg _
  have hβ : 0 ≤ E.g.β := E.g.w751549.le
  set δ : ℝ := E.g.β * (E.Z ^ (k + κ))⁻¹ with hδ
  have w005494 : dist n v887503.o ≤ E.A * E.Z ^ (κ + 1) :=
    hnd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w081952 (Nat.le_succ κ)) (E.A).2)
  have w055743 : E.S.b 0 n = 0 := by
    have e := E.S.v485645.w110835 0 0 (0 : E.w.W.M.F) n
    rw [w903466.v171606, w560912.w352774, NNReal.coe_zero, zero_mul] at e
    exact e
  have key : ∑ j ∈ Finset.univ, E.S.b (F.w292559 j) n ≤
      E.S.b (v024065.v804236 Finset.univ F.w292559 Finset.univ) n + ((Finset.univ : Finset (Fin F.M)).card : ℝ) * δ := by
    refine v024065.w931099 Finset.univ (fun A => ∑ j ∈ A, E.S.b (F.w292559 j) n ≤
      E.S.b (v024065.v804236 Finset.univ F.w292559 A) n + (A.card : ℝ) * δ) ?_ ?_
    · simp [v024065.w814935, w055743]
    · intro A k₀ _ _ w976842 w759487 hQ
      show ∑ j ∈ insert k₀ A, E.S.b (F.w292559 j) n ≤
        E.S.b (v024065.v804236 Finset.univ F.w292559 (insert k₀ A)) n + ((insert k₀ A).card : ℝ) * δ
      rw [w759487 _ F.w292559, Finset.sum_insert w976842, Finset.card_insert_of_notMem w976842, w620111.w919473]
      rw [w620111.w919473] at hQ
      obtain ⟨-, w895458, w286368⟩ := h₃ E w303042 F hM (Pi.single k₀ 1) (w620111.w162761 k₀)
      rw [F.w692985] at w895458 w286368
      obtain ⟨-, w172296, w815141⟩ := h₃ E w303042 F hM (w620111.v777704 A) (w620111.w657864 A)
      have ho := h₂ E w238992 F hM (w620111.v777704 A) k₀ (w620111.w657864 A) (by simp [w620111.v777704, w976842])
      have w418967 : w530770 (E.S.v040221 (F.w292559 k₀)) (E.S.v040221 (F.w351293 (w620111.v777704 A))) - w530770 (F.w292559 k₀) (F.w351293 (w620111.v777704 A)) ≤
          (E.Z ^ k')⁻¹ := by
        have := w620111.w598026 w512847 k'
        linarith [ho.1, ho.2]
      have hs := h₁ E w400209 (F.w292559 k₀) (F.w351293 (w620111.v777704 A)) n w895458 w172296 w286368 w815141 w418967 w143865 w005494
      push_cast
      linarith
  rw [v024065.w098959, Finset.card_univ, Fintype.card_fin] at key
  have hC : w381257 Finset.univ F.w292559 = F.C := rfl
  rw [hC] at key
  have hnum : (F.M : ℝ) * δ ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    rw [hδ, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (w620111.w290242 w081952 hM k) hβ
  linarith

theorem w012767 (hH : v690086.w416668 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w958371, (F.M : ℝ) ≤ E.Z ^ κ →
      ∀ j : Fin F.M, dist (F.w292559 j) F.w145145 ^ 2 ≤ F.w136254 + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := w375888 hH κ (k + 2)
  obtain ⟨c₂, h₂⟩ := w463646 hH κ (k + 2)
  obtain ⟨c₃, h₃⟩ := w669632 (L := L)
  refine ⟨max c₁ (max c₂ c₃), fun E hE F hM j => ?_⟩
  have w400209 : E.v364617 c₁ := hE.mono (le_max_left _ _)
  have w238992 : E.v364617 c₂ := hE.mono ((le_max_left _ _).trans (le_max_right _ _))
  have w303042 : E.v364617 c₃ := hE.mono ((le_max_right _ _).trans (le_max_right _ _))
  have w512847 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have hn := h₁ E w400209 F hM _ w620111.inv_le_one'
  rw [F.w299713, w620111.w468435] at hn
  have hi := h₂ E w238992 F hM (Pi.single j 1) _ (w620111.w162761 j) w620111.inv_le_one'
  rw [F.w692985, F.w299713, w620111.w452715] at hi
  have hd := v758105 (F.w292559 j) F.w145145
  rw [h₃ E w303042 F j] at hd
  have he : 3 * (E.Z ^ (k + 2))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have a := w620111.w598026 w512847 (k + 1)
    have b := w620111.w598026 w512847 k
    have c0 : 0 ≤ (E.Z ^ (k + 2))⁻¹ := inv_nonneg.2 (pow_nonneg (by linarith) _)
    linarith
  have hρ : F.w136254 = F.v990159 ^ 2 * (1 - (F.M : ℝ)⁻¹) := rfl
  rw [hρ]
  have w157548 : F.v990159 ^ 2 / F.M = (F.M : ℝ)⁻¹ * F.v990159 ^ 2 := by rw [div_eq_inv_mul]
  rw [w157548] at hn
  nlinarith

theorem w383319 (hH : v690086.w416668 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w958371, (F.M : ℝ) ≤ E.Z ^ κ →
      w225675 F.w145145 ^ 2 ≤ F.v990159 ^ 2 / F.M + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := w375888 hH κ k
  refine ⟨c₁, fun E hE F hM => ?_⟩
  have hn := h₁ E hE F hM _ w620111.inv_le_one'
  rwa [F.w299713, w620111.w468435] at hn

end w920300.w541013

end
