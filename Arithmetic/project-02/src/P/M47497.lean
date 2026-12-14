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
    A.map (w741098 g e) = A.v663963 (w741098 g⁻¹ e) :=
  w922803 (by rw [← w582074, Matrix.nonsing_inv_mul g hg.isUnit, w593872])
    (by rw [← w582074, Matrix.mul_nonsing_inv g hg.isUnit, w593872]) A

theorem w594276 (hg : g.det ≠ 0) (hX : ∀ j, X j = ⊤) (e : ℕ) : v762676 g X e = ⊤ := by
  simp only [v762676, hX, w800802, w098162 hg, v726718]

private theorem w710200 {u : Matrix (Fin 2) (Fin 2) K} (hu : u 0 1 = 0) {e : ℕ} {i j : Fin e} (h : i < j) :
    w741098 u e i j = 0 := by
  rw [w741098, w881701, hu, C_0, add_zero, mul_pow, ← C_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
    ite_eq_right (not_le.2 (show (i : ℕ) < j from h)), mul_zero]

private theorem w699241 (hg : g.det ≠ 0) {c : K} (h : g' 0 = c • g 0) (hX : Monotone X) (e : ℕ) :
    v762676 g' X e ≤ v762676 g X e := by
  have eq : g' = g' * g⁻¹ * g := (Matrix.nonsing_inv_mul_cancel_right _ _ hg.isUnit).symm
  have hu : (g' * g⁻¹) 0 1 = 0 := by
    have := congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 0) 1
    rw [Matrix.mul_apply] at this ⊢
    simp only [h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, this]
    simp
  rw [v762676, eq, w582074, ← Sub.v708928]
  exact Sub.v146988 _ (w859819 (fun _ _ hij => hX hij) fun _ _ => w710200 hu)

theorem w448456 (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) {c : K} (h : g' 0 = c • g 0) (hX : Monotone X) (e : ℕ) :
    v762676 g' X e = v762676 g X e := by
  have hc : c ≠ 0 := by
    rintro rfl
    exact hg' (Matrix.det_eq_zero_of_row_eq_zero 0 (congrFun (h.trans (zero_smul _ _))))
  exact le_antisymm (w699241 hg h hX e) (w699241 hg' (c := c⁻¹) (by rw [h, inv_smul_smul₀ hc]) hX e)

private theorem w232538 {e : ℕ} (y : Fin e → M.W) : v089970 M.W (w271316 (1 : K) 0 e) y = Fin.cons 0 y := by
  funext i
  simp only [w830422, w271316, ite_self, add_zero]
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [Fin.val_inj]

private theorem w738924 {e : ℕ} (y : Fin e → M.W) : v089970 M.W (w271316 (0 : K) 1 e) y = Fin.snoc y 0 := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [w830422, w271316, fun j : Fin e => j.2.ne']
  · simp [w830422, w271316, Fin.val_inj]

private theorem w895280 (h₀ : X' 0 = ⊥) (h : ∀ j, X' (j + 1) = X j) (e : ℕ) :
    (w264436 fun j : Fin (e + 1) => X' j) = (w264436 fun j : Fin e => X j).map (w271316 1 0 e) := by
  refine Sub.ext fun x => (w380618 _ x).trans (Fin.forall_fin_succ.trans ?_)
  simp only [Sub.v501117, w380618, w232538, Fin.val_zero, Fin.val_succ, h₀, h]
  constructor
  · rintro ⟨hx₀, hx⟩
    have : x 0 = 0 := congrFun hx₀ ()
    exact ⟨Fin.tail x, hx, this ▸ Fin.cons_self_tail x⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨rfl, hy⟩

private theorem w519198 (X : ℕ → M.Sub Unit) (e : ℕ) :
    (w264436 fun j : Fin (e + 1) => X j).v663963 (w271316 0 1 e) = w264436 fun j : Fin e => X j := by
  refine Sub.ext fun y => ?_
  simp only [Sub.v205885, w380618, w738924, Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last,
    Fin.val_castSucc]
  exact and_iff_left (Submodule.zero_mem _)

theorem w176562 (h₀ : X' 0 = ⊥) (h : ∀ j, X' (j + 1) = X j) (e : ℕ) :
    v762676 g X' (e + 1) = (v762676 g X e).map (w271316 (g 0 0) (g 0 1) e) := by
  rw [v762676, v762676, w895280 h₀ h, Sub.v708928, Sub.v708928, w151658.w972376]
  simp

private theorem w097712 (hg : g.det ≠ 0) (e : ℕ) :
    (v762676 g X (e + 1)).v663963 (w271316 (g 1 0) (g 1 1) e) = v762676 g X e := by
  have inv := fun j => congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 1) j
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at inv
  rw [v762676, v762676, w098162 hg, w098162 hg, v915491, w151658.w972376, inv, inv,
    ← v915491, ← w519198 X e]
  simp

theorem w498705 (hg : g.det ≠ 0) {α β : K} (h : g 0 0 * β ≠ g 0 1 * α) (hX : Monotone X) (e : ℕ) :
    (v762676 g X (e + 1)).v663963 (w271316 α β e) = v762676 g X e := by
  have det : (!![g 0 0, g 0 1; α, β] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by
    rwa [Matrix.det_fin_two_of, sub_ne_zero]
  have row : (!![g 0 0, g 0 1; α, β] : Matrix (Fin 2) (Fin 2) K) 0 = (1 : K) • g 0 := by
    funext i
    fin_cases i <;> simp
  rw [← w448456 hg det row hX, ← w448456 hg det row hX]
  exact w097712 det e

end w942256
end w904492
end w357961
