module
public import P.M86677
public import P.M19127
import P.M13905
import P.M59348

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace w357961
open w903466
namespace w904492
namespace w942256
open v747052 v747052.Sub
variable {K : Type} [Field K] {M : w322504.{0} K} {g g' : Matrix (Fin 2) (Fin 2) K} {X X' : ℕ → M.Sub Unit}

def v762676 (g : Matrix (Fin 2) (Fin 2) K) (X : ℕ → M.Sub Unit) (e : ℕ) : M.Sub (Fin e) :=
  (w264436 fun j : Fin e => X j).map (w741098 g e)

theorem w098162 (hg : g.det ≠ 0) {e : ℕ} (A : M.Sub (Fin e)) :
    A.map (w741098 g e) = A.v663963 (w741098 g⁻¹ e) := by
  refine v747052.Sub.w922803 ?_ ?_ A <;> simp [← w582074, hg, w593872]

theorem w594276 (hg : g.det ≠ 0) (hX : ∀ j, X j = ⊤) (e : ℕ) : v762676 g X e = ⊤ := by
  simp only [v762676, hX, w800802, w098162 hg, v747052.Sub.v726718]

private theorem w710200 {u : Matrix (Fin 2) (Fin 2) K} (hu : u 0 1 = 0) {e : ℕ} {i j : Fin e} (h : i < j) :
    w741098 u e i j = 0 := by
  show (w881701 u 0 ^ (j : ℕ) * w881701 u 1 ^ (e - 1 - j)).coeff i = 0
  refine Polynomial.X_pow_dvd_iff.1 (dvd_mul_of_dvd_left ?_ _) i h
  simp [w881701, hu, mul_pow]

private theorem w699241 (hg : g.det ≠ 0) {c : K} (h : g' 0 = c • g 0) (hX : Monotone X) (e : ℕ) :
    v762676 g' X e ≤ v762676 g X e := by
  have hu := isUnit_iff_ne_zero.2 hg
  have w254759 : (g' * g⁻¹) 0 1 = 0 := by
    rw [Matrix.mul_apply]
    simp_rw [h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ← Matrix.mul_apply,
      Matrix.mul_nonsing_inv _ hu]
    simp
  rw [v762676, v762676, ← Matrix.nonsing_inv_mul_cancel_right g g' hu, w582074, ← v747052.Sub.v708928]
  exact v747052.Sub.v146988 _ (w859819 (fun a b hab => hX hab) fun i j hij => w710200 w254759 hij)

theorem w448456 (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) {c : K} (h : g' 0 = c • g 0) (hX : Monotone X) (e : ℕ) :
    v762676 g' X e = v762676 g X e := by
  have hc : c ≠ 0 := by
    rintro rfl
    exact hg' (Matrix.det_eq_zero_of_row_eq_zero 0 fun k => by simp [h])
  refine le_antisymm (w699241 hg h hX e) (w699241 hg' (c := c⁻¹) ?_ hX e)
  rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul]

private theorem w232538 {e : ℕ} (y : Fin e → M.W) : v089970 M.W (w271316 (1 : K) 0 e) y = Fin.cons 0 y := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k <;> simp [w830422, w271316, Fin.val_inj]
  exact Finset.sum_eq_zero fun i _ => by split_ifs <;> simp_all

private theorem w738924 {e : ℕ} (y : Fin e → M.W) : v089970 M.W (w271316 (0 : K) 1 e) y = Fin.snoc y 0 := by
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) k <;>
    simp [w830422, w271316, Fin.val_inj, fun i : Fin e => i.isLt.ne']

private theorem w895280 (h₀ : X' 0 = ⊥) (h : ∀ j, X' (j + 1) = X j) (e : ℕ) :
    (w264436 fun j : Fin (e + 1) => X' j) = (w264436 fun j : Fin e => X j).map (w271316 1 0 e) := by
  ext x
  rw [v747052.Sub.v501117, w380618]
  simp_rw [w232538]
  constructor
  · intro hx
    have h0 : x 0 = 0 := congrFun (by simpa [h₀] using hx 0) ()
    refine ⟨Fin.tail x, (w380618 _ _).2 fun j => by simpa [h, Fin.tail] using hx j.succ, ?_⟩
    rw [← h0, Fin.cons_self_tail]
  · rintro ⟨y, hy, rfl⟩ j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [h₀]
      rfl
    · simpa [h] using (w380618 _ _).1 hy j

private theorem w519198 (X : ℕ → M.Sub Unit) (e : ℕ) :
    (w264436 fun j : Fin (e + 1) => X j).v663963 (w271316 0 1 e) = w264436 fun j : Fin e => X j := by
  ext y
  rw [v747052.Sub.v205885, w738924, w380618, w380618, Fin.forall_fin_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, and_iff_left_iff_imp]
  exact fun _ => (X e).1.zero_mem

theorem w176562 (h₀ : X' 0 = ⊥) (h : ∀ j, X' (j + 1) = X j) (e : ℕ) :
    v762676 g X' (e + 1) = (v762676 g X e).map (w271316 (g 0 0) (g 0 1) e) := by
  simp [v762676, w895280 h₀ h, v747052.Sub.v708928, w151658.w972376]

private theorem w097712 (hg : g.det ≠ 0) (e : ℕ) :
    (v762676 g X (e + 1)).v663963 (w271316 (g 1 0) (g 1 1) e) = v762676 g X e := by
  have hu := isUnit_iff_ne_zero.2 hg
  have hm : w741098 g⁻¹ (e + 1) * w271316 (g 1 0) (g 1 1) e = w271316 (0 : K) 1 e * w741098 g⁻¹ e := by
    have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv g hu) 1)
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h1
    simp [w151658.w972376, h1]
  rw [v762676, v762676, w098162 hg, w098162 hg, v747052.Sub.v915491, hm, ← v747052.Sub.v915491, w519198]

theorem w498705 (hg : g.det ≠ 0) {α β : K} (h : g 0 0 * β ≠ g 0 1 * α) (hX : Monotone X) (e : ℕ) :
    (v762676 g X (e + 1)).v663963 (w271316 α β e) = v762676 g X e := by
  have hg₁ : (!![g 0 0, g 0 1; α, β]).det ≠ 0 := by rw [Matrix.det_fin_two_of]; exact sub_ne_zero.2 h
  have w908846 : (!![g 0 0, g 0 1; α, β]) 0 = (1 : K) • g 0 := by ext k; fin_cases k <;> simp
  simpa [w448456 hg hg₁ w908846 hX] using w097712 (X := X) hg₁ e

end w942256
end w904492
end w357961
