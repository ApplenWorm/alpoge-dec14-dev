module
public import P.M23811
public import P.M58930
public import P.M13905

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w920300.w054518
open w357961 w357961.w904492 w357961.w080701 w920300.w209100

variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w696724 (g : GL (Fin 2) K) (a : w889322 M) (e : ℕ) :
    (a.w002886 e).map (w741098 (g : Matrix (Fin 2) (Fin 2) K) e) ≤
      w889322.w002886 (fun e => (a e).map (w741098 (g : Matrix (Fin 2) (Fin 2) K) e)) e := by
  rw [w151658.w540107, w322504.v818941]
  refine iSup_le fun x => ?_
  obtain ⟨⟨q, m⟩, hq⟩ := x
  simp only [w151658.w688782]
  have w841431 : w165934 q e (e + m) * w741098 ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) e =
      w741098 ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) (e + m) *
        w165934 (w311579 m (w881701 (g : Matrix (Fin 2) (Fin 2) K) 0) (w881701 (g : Matrix (Fin 2) (Fin 2) K) 1) q) e
          (e + m) := by
    have w795580 := w751764 (D := m) (w911648 (g : Matrix (Fin 2) (Fin 2) K) 0)
      (w911648 (g : Matrix (Fin 2) (Fin 2) K) 1) q
    rw [w161769 _ (by omega), show e + m - e = m by omega]
    have := w732267 g⁻¹ (D := m) (u := q) hq.v951357
    rw [inv_inv] at this
    rw [this]
  rw [w151658.w833791, v747052.Sub.v915491, w841431, ← v747052.Sub.v915491,
    ← w151658.w833791]
  exact w151658.w750876 (a := fun e => (a e).map (w741098 (g : Matrix (Fin 2) (Fin 2) K) e))
    (w536208 g hq) rfl

theorem w197896 (g : GL (Fin 2) K) (a : w889322 M) (e : ℕ) :
    (a.w002886 e).map (w741098 (g : Matrix (Fin 2) (Fin 2) K) e) =
      w889322.w002886 (fun e => (a e).map (w741098 (g : Matrix (Fin 2) (Fin 2) K) e)) e := by
  refine le_antisymm (w696724 g a e) ?_
  have h1 := w696724 g⁻¹ (fun e => (a e).map (w741098 (g : Matrix (Fin 2) (Fin 2) K) e)) e
  have h2 : (fun e => ((a e).map (w741098 (g : Matrix (Fin 2) (Fin 2) K) e)).map
      (w741098 ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) e)) = a := by
    funext e
    rw [v747052.Sub.v708928, ← w582074, ← Units.val_mul, mul_inv_cancel, Units.val_one, w593872,
      v747052.Sub.v117787]
  simp only [h2] at h1
  calc w889322.w002886 (fun e => (a e).map (w741098 (g : Matrix (Fin 2) (Fin 2) K) e)) e
      = ((w889322.w002886 (fun e => (a e).map (w741098 (g : Matrix (Fin 2) (Fin 2) K) e)) e).map
          (w741098 ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) e)).map
          (w741098 (g : Matrix (Fin 2) (Fin 2) K) e) := by
        rw [v747052.Sub.v708928, ← w582074, ← Units.val_mul, inv_mul_cancel, Units.val_one, w593872,
          v747052.Sub.v117787]
    _ ≤ (a.w002886 e).map (w741098 (g : Matrix (Fin 2) (Fin 2) K) e) := v747052.Sub.v146988 _ h1

theorem w469194 (α β : GL (Fin 2) K) {F G F' G' : K[X]} {δ : ℕ} (hF : F.natDegree ≤ δ)
    (hG : G.natDegree ≤ δ)
    (hF' : F' = C ((α⁻¹ : GL (Fin 2) K) 1 0) * w311579 δ (w881701 (β : Matrix (Fin 2) (Fin 2) K) 0)
        (w881701 (β : Matrix (Fin 2) (Fin 2) K) 1) G +
      C ((α⁻¹ : GL (Fin 2) K) 1 1) * w311579 δ (w881701 (β : Matrix (Fin 2) (Fin 2) K) 0)
        (w881701 (β : Matrix (Fin 2) (Fin 2) K) 1) F)
    (hG' : G' = C ((α⁻¹ : GL (Fin 2) K) 0 0) * w311579 δ (w881701 (β : Matrix (Fin 2) (Fin 2) K) 0)
        (w881701 (β : Matrix (Fin 2) (Fin 2) K) 1) G +
      C ((α⁻¹ : GL (Fin 2) K) 0 1) * w311579 δ (w881701 (β : Matrix (Fin 2) (Fin 2) K) 0)
        (w881701 (β : Matrix (Fin 2) (Fin 2) K) 1) F)
    (a : w889322 M) (e : ℕ) :
    (w939071 F G δ a e).map (w741098 (β : Matrix (Fin 2) (Fin 2) K) e) =
      w939071 F' G' δ (fun n => (a n).map (w741098 (α : Matrix (Fin 2) (Fin 2) K) n)) e := by
  subst hF' hG'
  simp only [w939071, w322504.v818941, v747052.Sub.v708928]
  apply le_antisymm
  · refine iSup_le fun n => iSup_le fun u => iSup_le fun hu => ?_
    have hd := w751764 (D := e - (δ * (n - 1) + 1))
      (w911648 (β : Matrix (Fin 2) (Fin 2) K) 0) (w911648 (β : Matrix (Fin 2) (Fin 2) K) 1) u
    refine le_iSup_of_le n (le_iSup_of_le (w311579 (e - (δ * (n - 1) + 1)) (w881701 (β : Matrix (Fin 2) (Fin 2) K) 0)
      (w881701 (β : Matrix (Fin 2) (Fin 2) K) 1) u) (le_iSup_of_le (by omega) (le_of_eq ?_)))
    rw [w217198 α β hF hG hu]
  · refine iSup_le fun n => iSup_le fun u => iSup_le fun hu => ?_
    have hd := w751764 (D := e - (δ * (n - 1) + 1))
      (w911648 ((β⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0)
      (w911648 ((β⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1) u
    have hu2 : (w311579 (e - (δ * (n - 1) + 1)) (w881701 ((β⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0)
        (w881701 ((β⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1) u).natDegree + (δ * (n - 1) + 1) ≤ e := by
      omega
    refine le_iSup_of_le n (le_iSup_of_le _ (le_iSup_of_le hu2 (le_of_eq ?_)))
    rw [w217198 α β hF hG hu2, w732267 β (by omega)]


theorem w684669 [DecidableEq K] (t : OnePoint K) :
    ∃ g : GL (Fin 2) K, g • ((0 : K) : OnePoint K) = t := by
  cases t with
  | infty =>
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp [Matrix.det_fin_two]), ?_⟩
    rw [OnePoint.smul_some_eq_ite]
    simp [Matrix.GeneralLinearGroup.mkOfDetNeZero]
  | coe v =>
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, v; 0, 1] (by simp [Matrix.det_fin_two]), ?_⟩
    rw [OnePoint.smul_some_eq_ite]
    simp [Matrix.GeneralLinearGroup.mkOfDetNeZero]

theorem w405898 {ι : Type} (a : ι → ℕ) (b l : ι → OnePoint K) (f g : K[X]) :
    w057002 a ∅ b l f g = -(2 * (w555703 f g : ℤ)) := by
  simp [w057002]

theorem w655345 (a : Unit → ℕ) (b l : Unit → OnePoint K) (f g : K[X]) :
    w057002 a Finset.univ b l f g = w161648 (a ()) (b ()) (l ()) f g - 2 * (w555703 f g : ℤ) := by
  simp [w057002]

theorem w203416 {f g : K[X]} (h : IsCoprime f g) (hδ : 1 ≤ w555703 f g) (l : OnePoint K) :
    w465446 l f g ≠ 0 := by
  have key : ¬ (f.natDegree = 0 ∧ g.natDegree = 0) := by
    rintro ⟨h1, h2⟩
    simp [w555703, h1, h2] at hδ
  intro h0
  cases l with
  | infty =>
    have hf : f = 0 := h0
    subst hf
    exact key ⟨natDegree_zero, natDegree_eq_zero_of_isUnit (isCoprime_zero_left.1 h)⟩
  | coe v =>
    have hg : g = C v * f := sub_eq_zero.1 h0
    subst hg
    have h1 := natDegree_eq_zero_of_isUnit (isCoprime_self.1 h.of_mul_right_right)
    exact key ⟨h1, Nat.le_zero.1 ((natDegree_C_mul_le v f).trans h1.le)⟩

theorem w478665 {f g f' g' : K[X]} {b l b' l' : OnePoint K} (h : w465446 l f g ≠ 0)
    (h' : w465446 l' f' g' ≠ 0)
    (hc : w161648 (w698702 b (w555703 f g) (w465446 l f g) + w698702 b' (w555703 f' g') (w465446 l' f' g')) b l f g =
      w161648 (w698702 b (w555703 f g) (w465446 l f g) + w698702 b' (w555703 f' g') (w465446 l' f' g')) b' l' f' g') :
    w698702 b (w555703 f g) (w465446 l f g) = w698702 b' (w555703 f' g') (w465446 l' f' g') := by
  simp only [w161648, h, h', ite_false] at hc
  rw [min_eq_right (by push_cast; omega), min_eq_right (by push_cast; omega)] at hc
  omega

end w920300.w054518
