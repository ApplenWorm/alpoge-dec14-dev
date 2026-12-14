module

public import P.M12002
public import P.M75290
public import P.M36043

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w500132

theorem w290242 {Z x : ℝ} (w512847 : 1 ≤ Z) {κ : ℕ} (hx : x ≤ Z ^ κ) (j : ℕ) :
    x * (Z ^ (j + κ))⁻¹ ≤ (Z ^ j)⁻¹ := by
  have w019127 : 0 < Z := lt_of_lt_of_le one_pos w512847
  have hp : 0 < Z ^ κ := pow_pos w019127 κ
  have hq : 0 < Z ^ j := pow_pos w019127 j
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

def v036057 {M : ℕ} (w : Fin M → ℝ≥0) (A : Finset (Fin M)) : Fin M → ℝ≥0 := fun j => if j ∈ A then w j else 0

theorem w459730 {M : ℕ} {w : Fin M → ℝ≥0} (hw : w ≤ 1) (A : Finset (Fin M)) : v036057 w A ≤ 1 := by
  intro j
  unfold v036057
  split_ifs
  · exact hw j
  · exact zero_le_one

theorem w162761 {M : ℕ} (i : Fin M) : (Pi.single i 1 : Fin M → ℝ≥0) ≤ 1 := by
  intro j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem w375676 {M : ℕ} (w : Fin M → ℝ≥0) {A : Finset (Fin M)} {k : Fin M} (hk : k ∉ A) : v036057 w A k = 0 := by
  simp [v036057, hk]

theorem w919473 {E : w541013 L} (F : E.w958371) (w : Fin F.M → ℝ≥0) (A : Finset (Fin F.M)) :
    v024065.v804236 Finset.univ (fun j => w j • F.w292559 j) A = F.w351293 (v036057 w A) := by
  unfold v024065.v804236 w958371.w351293 v036057
  congr 1
  funext j
  split_ifs <;> simp

end w500132

theorem w463646 (hH : v690086.w416668 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w958371, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ w w' : Fin F.M → ℝ≥0, w ≤ 1 → w' ≤ 1 →
      (∑ j, (w j : ℝ) * w' j) * F.v990159 ^ 2 - (E.Z ^ k)⁻¹ ≤ w530770 (F.w351293 w) (F.w351293 w') := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := w814698 hH κ (k + κ + κ)
  obtain ⟨c₂, h₂⟩ := w669632 (L := L)
  refine ⟨max c₁ c₂, fun E hE F hM w w' hw hw' => ?_⟩
  have w400209 : E.v364617 c₁ := hE.mono (le_max_left _ _)
  have w238992 : E.v364617 c₂ := hE.mono (le_max_right _ _)
  have w512847 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  set e : ℝ := (E.Z ^ (k + κ + κ))⁻¹ with he
  have he0 : 0 ≤ e := inv_nonneg.2 (pow_nonneg (by linarith) _)
  have w646646 : (0 : ℝ) ≤ F.M := Nat.cast_nonneg _
  have hoff : ∀ i j : Fin F.M, i ≠ j → -e ≤ w530770 (F.w292559 j) (F.w292559 i) := by
    intro i j hij
    have h := (h₁ E w400209 F hM (Pi.single i 1) j (w500132.w162761 i)
      (by simp [hij.symm])).2
    rwa [F.w692985] at h
  have w908846 : ∀ j : Fin F.M, (w j : ℝ) * F.v990159 ^ 2 - F.M * e ≤ w530770 (F.w292559 j) (F.w351293 w) := by
    intro j
    have hsum := v024065.w178441 Finset.univ (fun i => w i • F.w292559 i) (F.w292559 j)
    have w220495 : ∀ i : Fin F.M, (if i = j then (w j : ℝ) * F.v990159 ^ 2 else 0) - e ≤ w530770 (F.w292559 j) (w i • F.w292559 i) := by
      intro i
      rw [w659468]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, w206583, h₂ E w238992 F i]
        linarith
      · rw [if_neg hij]
        have h1 := hoff i j hij
        have hwi : (w i : ℝ) ≤ 1 := by exact_mod_cast hw i
        have w447208 : (0 : ℝ) ≤ w i := (w i).2
        nlinarith
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => w220495 i
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ _),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    exact hs.trans hsum
  have hcol := v024065.w178441 Finset.univ (fun j => w' j • F.w292559 j) (F.w351293 w)
  have w404854 : ∀ j : Fin F.M, (w j : ℝ) * w' j * F.v990159 ^ 2 - F.M * e ≤ w530770 (F.w351293 w) (w' j • F.w292559 j) := by
    intro j
    rw [w659468, w044525]
    have w192477 : (w' j : ℝ) ≤ 1 := by exact_mod_cast hw' j
    have w451025 : (0 : ℝ) ≤ w' j := (w' j).2
    have := w908846 j
    have w262441 : 0 ≤ (F.M : ℝ) * e := mul_nonneg w646646 he0
    nlinarith
  have w344415 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => w404854 j
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_mul] at w344415
  have hnum : (F.M : ℝ) * (F.M * e) ≤ (E.Z ^ k)⁻¹ :=
    (mul_le_mul_of_nonneg_left (w500132.w290242 (by linarith) hM (k + κ)) w646646).trans
      (w500132.w290242 (by linarith) hM k)
  calc (∑ j, (w j : ℝ) * w' j) * F.v990159 ^ 2 - (E.Z ^ k)⁻¹
      ≤ (∑ j, (w j : ℝ) * w' j) * F.v990159 ^ 2 - F.M * (F.M * e) := by linarith
    _ ≤ w530770 (F.w351293 w) (F.w351293 w') := w344415.trans hcol

theorem w375888 (hH : v690086.w416668 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w958371, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ w : Fin F.M → ℝ≥0, w ≤ 1 → w225675 (F.w351293 w) ^ 2 ≤ (∑ j, (w j : ℝ) ^ 2) * F.v990159 ^ 2 + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := w814698 hH κ (k + 1 + κ)
  obtain ⟨c₂, h₂⟩ := w669632 (L := L)
  refine ⟨max c₁ c₂, fun E hE F hM w hw => ?_⟩
  have w400209 : E.v364617 c₁ := hE.mono (le_max_left _ _)
  have w238992 : E.v364617 c₂ := hE.mono (le_max_right _ _)
  have w512847 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  set e : ℝ := (E.Z ^ (k + 1 + κ))⁻¹ with he
  have he0 : 0 ≤ e := inv_nonneg.2 (pow_nonneg (by linarith) _)
  have w646646 : (0 : ℝ) ≤ F.M := Nat.cast_nonneg _
  have key : w225675 (v024065.v804236 Finset.univ (fun j => w j • F.w292559 j) Finset.univ) ^ 2 ≤
      (∑ j ∈ Finset.univ, (w j : ℝ) ^ 2 * F.v990159 ^ 2) + ((Finset.univ : Finset (Fin F.M)).card : ℝ) * (2 * e) := by
    refine v024065.w931099 Finset.univ (fun A => w225675 (v024065.v804236 Finset.univ (fun j => w j • F.w292559 j) A) ^ 2 ≤
      (∑ j ∈ A, (w j : ℝ) ^ 2 * F.v990159 ^ 2) + (A.card : ℝ) * (2 * e)) ?_ ?_
    · simp [v024065.w814935]
    · intro A k' _ _ w976842 w759487 hQ
      show w225675 (v024065.v804236 Finset.univ (fun j => w j • F.w292559 j) (insert k' A)) ^ 2 ≤
        (∑ j ∈ insert k' A, (w j : ℝ) ^ 2 * F.v990159 ^ 2) + ((insert k' A).card : ℝ) * (2 * e)
      rw [w759487 _ (fun j => w j • F.w292559 j), w909958, Finset.sum_insert w976842, Finset.card_insert_of_notMem w976842,
        w889675, h₂ E w238992 F k', w126598, w500132.w919473]
      have ho := (h₁ E w400209 F hM (w500132.v036057 w A) k' (w500132.w459730 hw A)
        (w500132.w375676 w w976842)).1
      have hr := w964170.w917336 E.S (F.w292559 k') (F.w351293 (w500132.v036057 w A))
      rw [w500132.w919473] at hQ
      have hwk : (w k' : ℝ) ≤ 1 := by exact_mod_cast hw k'
      have w374853 : (0 : ℝ) ≤ w k' := (w k').2
      have hip : (w k' : ℝ) * w530770 (F.w292559 k') (F.w351293 (w500132.v036057 w A)) ≤ e := by
        have := hr.trans ho
        nlinarith
      push_cast
      nlinarith
  rw [v024065.w098959] at key
  have hnum : (F.M : ℝ) * (2 * e) ≤ (E.Z ^ k)⁻¹ := by
    have h1 := w500132.w290242 (by linarith) hM (k + 1)
    have h2 := w500132.w598026 w512847 k
    nlinarith
  rw [Finset.card_univ, Fintype.card_fin, ← Finset.sum_mul] at key
  exact key.trans (by linarith)

theorem w921954 (hH : v690086.w416668 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w958371, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ w : Fin F.M → ℝ≥0, w ≤ 1 →
      dist (E.S.v040221 (F.w351293 w)) (w381257 Finset.univ fun j => w j • E.S.v040221 (F.w292559 j)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := w814698 hH κ (2 * (k + 1 + κ))
  refine ⟨c₁, fun E hE F hM w hw => ?_⟩
  have w512847 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  set t : ℝ := (E.Z ^ (k + 1 + κ))⁻¹ with ht
  have w846707 : 0 ≤ t := inv_nonneg.2 (pow_nonneg (by linarith) _)
  have he : (E.Z ^ (2 * (k + 1 + κ)))⁻¹ = t ^ 2 := by rw [ht, pow_mul', inv_pow]
  have w646646 : (0 : ℝ) ≤ F.M := Nat.cast_nonneg _
  have key : dist (E.S.v040221 (v024065.v804236 Finset.univ (fun j => w j • F.w292559 j) Finset.univ))
      (v024065.v804236 Finset.univ (fun j => w j • E.S.v040221 (F.w292559 j)) Finset.univ) ≤
      ((Finset.univ : Finset (Fin F.M)).card : ℝ) * (2 * t) := by
    refine v024065.w931099 Finset.univ (fun A => dist (E.S.v040221 (v024065.v804236 Finset.univ (fun j => w j • F.w292559 j) A))
      (v024065.v804236 Finset.univ (fun j => w j • E.S.v040221 (F.w292559 j)) A) ≤ (A.card : ℝ) * (2 * t)) ?_ ?_
    · have hr0 : E.S.v040221 0 = 0 := by
        have h0 := w379801.w704844.w048352 E.S 0 0
        simpa using h0
      simp [v024065.w814935, hr0]
    · intro A k' _ _ w976842 w759487 hQ
      show dist (E.S.v040221 (v024065.v804236 Finset.univ (fun j => w j • F.w292559 j) (insert k' A)))
        (v024065.v804236 Finset.univ (fun j => w j • E.S.v040221 (F.w292559 j)) (insert k' A)) ≤ ((insert k' A).card : ℝ) * (2 * t)
      rw [w759487 _ (fun j => w j • F.w292559 j), w759487 _ (fun j => w j • E.S.v040221 (F.w292559 j)), Finset.card_insert_of_notMem w976842]
      rw [w500132.w919473] at hQ ⊢
      set P := F.w351293 (w500132.v036057 w A)
      set Q := v024065.v804236 Finset.univ (fun j => w j • E.S.v040221 (F.w292559 j)) A
      have ho := (h₁ E hE F hM (w500132.v036057 w A) k' (w500132.w459730 hw A)
        (w500132.w375676 w w976842))
      rw [he] at ho
      have hwk : (w k' : ℝ) ≤ 1 := by exact_mod_cast hw k'
      have w374853 : (0 : ℝ) ≤ w k' := (w k').2
      have hsq := w379801.w704844.w224839 E.S (w k' • F.w292559 k') P
      rw [w379801.w704844.w048352, w126598, w126598] at hsq
      have w110546 : dist (E.S.v040221 (w k' • F.w292559 k' ⊞₂ P)) (w k' • E.S.v040221 (F.w292559 k') ⊞₂ E.S.v040221 P) ≤ 2 * t := by
        have w579870 := dist_nonneg (x := E.S.v040221 (w k' • F.w292559 k' ⊞₂ P)) (y := w k' • E.S.v040221 (F.w292559 k') ⊞₂ E.S.v040221 P)
        have hb : dist (E.S.v040221 (w k' • F.w292559 k' ⊞₂ P)) (w k' • E.S.v040221 (F.w292559 k') ⊞₂ E.S.v040221 P) ^ 2 ≤ (2 * t) ^ 2 := by
          have h3 : (w k' : ℝ) * w530770 (E.S.v040221 (F.w292559 k')) (E.S.v040221 P) - (w k') * w530770 (F.w292559 k') P ≤ 2 * t ^ 2 := by
            nlinarith [ho.1, ho.2]
          nlinarith
        nlinarith
      have w469865 := w933315 (w k' • E.S.v040221 (F.w292559 k')) (E.S.v040221 P) (w k' • E.S.v040221 (F.w292559 k')) Q
      rw [dist_self, zero_add] at w469865
      have := dist_triangle (E.S.v040221 (w k' • F.w292559 k' ⊞₂ P)) (w k' • E.S.v040221 (F.w292559 k') ⊞₂ E.S.v040221 P)
        (w k' • E.S.v040221 (F.w292559 k') ⊞₂ Q)
      push_cast
      linarith
  rw [v024065.w098959, v024065.w098959, Finset.card_univ, Fintype.card_fin] at key
  have hnum : (F.M : ℝ) * (2 * t) ≤ (E.Z ^ k)⁻¹ := by
    have h1 := w500132.w290242 (by linarith) hM (k + 1)
    have h2 := w500132.w598026 w512847 k
    nlinarith
  exact key.trans hnum

end w920300.w541013

end
