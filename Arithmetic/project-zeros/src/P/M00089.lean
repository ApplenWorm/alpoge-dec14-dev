module
public import P.M27275
public import P.M05742
public import P.M44948
public import P.M13273
public import P.M50049
public import P.M93186
public import P.M12329

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w508392
open w357961 w357961.w080701 w357961.w560388 w903466 Matrix w920300.w296662 w920300.w047857

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : w322504.{0} (w702044 p)} {X : w248723 m Ω (w025060 p (w868153 U) (w868153 U))}
  {φ : Ω.tov747052.Hom W.M.tov747052} (hφ : w322504.w289513 φ)

theorem w380768 (m r : ℕ) : w369767 (fun ω (α : Fin (r + 1)) => w357546 ι (v663444 (α : ℕ) : w617383 p m) ω) := by
  have h := w536483 (p := p) (ι := ι) (1 : w234091 p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => w357546 ι (w080701.v099498 (1 : w234091 p m) l) ω) =
      fun ω (α : Fin (r + 1)) => w357546 ι (v663444 (α : ℕ) : w617383 p m) ω := by
    funext ω l
    rw [w151609.w981806]
  rwa [e] at h

theorem w008069 {n : ℕ} {w : Matrix (Fin n) (Fin n) (v608917 p)} (h : IsUnit w.det) :
    w012146 w := by
  have e : (w.map (WittVector.constantCoeff : v608917 p →+* w702044 p)).det = WittVector.constantCoeff w.det :=
    (RingHom.map_det _ _).symm
  have hu : IsUnit (w.map (WittVector.constantCoeff : v608917 p →+* w702044 p)) := by
    rw [Matrix.isUnit_iff_isUnit_det, e]
    exact h.map _
  exact Matrix.linearIndependent_rows_iff_isUnit.2 hu

theorem w787495 (t : v608917 p) (j : ℕ) :
    w533174 r t j = w846005 r (1 : v608917 p) *
      Matrix.diagonal (fun l : Fin (r + 1) => if (l : ℕ) < j then t ^ (l : ℕ) else 1) := by
  ext i l
  simp only [w533174, Matrix.of_apply, Matrix.mul_diagonal]
  split_ifs <;> ring

theorem w568316 {t : v608917 p} (ht : IsUnit t) (j : ℕ) : w012146 (w533174 r t j) := by
  refine w008069 ?_
  rw [w787495, Matrix.det_mul, w507908, one_mul, Matrix.det_diagonal]
  refine Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one fun l _ => ?_
  split_ifs
  · exact ht.pow _
  · exact isUnit_one

theorem w297475 {ξ : w672285 W (m + 1)} (hξ : w092834 S U lam m ξ) {t : v608917 p} (ht : IsUnit t)
    (a : Fin (r + 1) × Fin (m + 1) → ℝ≥0) :
    ξ (fun l : Fin (r + 1) => w357546 ι (v663444 (l : ℕ) : w617383 p m)) (w533174 r t (r + 1)) a = ξ (fun l : Fin (r + 1) => w357546 ι (v663444 (l : ℕ) : w617383 p m)) (w846005 r t) a := by
  have hw : w533174 r t (r + 1) = Matrix.of fun (α l : Fin (r + 1)) => t ^ (α : ℕ) * w846005 r t α l := by
    ext i l
    simp only [w533174, Matrix.of_apply, w846005, if_pos l.2, one_pow, mul_one]
    by_cases w425870 : (i : ℕ) ≤ l
    · have e : t ^ (l : ℕ) = t ^ (i : ℕ) * t ^ ((l : ℕ) - i) := by rw [← pow_add, Nat.add_sub_cancel' w425870]
      rw [e]
      ring
    · simp [Nat.choose_eq_zero_of_lt (show (l : ℕ) < i by omega)]
  rw [hw]
  exact hξ.2.unit _ _ a (fun α => t ^ (α : ℕ)) (w380768 ι m r)
    (w008069 (by rw [w507908]; exact isUnit_one)) fun α => ht.pow _

end w920300.w047857.w508392
