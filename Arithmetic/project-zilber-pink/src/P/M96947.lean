module
public import P.M91076
public import P.M23163
public import P.M68863
public import P.M25480

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone.w061780
open w357961 w357961.w080701 w903466

variable {p : ℕ} [Fact p.Prime]

def w500719 (n : ℕ) : OnePoint (ZMod p) → Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))
  | OnePoint.infty => !![0, 1; 1, 0]
  | (s : ZMod p) => !![1, (s.val : ZMod (p ^ n)); 0, 1]

theorem w143666 (n : ℕ) (v : OnePoint (ZMod p)) : IsUnit (w500719 n v) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  cases v with
  | infty => simp [w500719, Matrix.det_fin_two_of]
  | coe s => simp [w500719, Matrix.det_fin_two_of]

theorem w897501 {n : ℕ} (E₁ E₂ : w131897 → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    v957874 (w500719 n v 0) ![E₁, E₂] = w339665 E₁ E₂ v := by
  rw [w439512.w186611]
  cases v with
  | infty => funext ω; simp [w500719, w339665]
  | coe s => funext ω; simp [w500719, w339665]

theorem w310243 {n : ℕ} (E₁ E₂ : w131897 → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    v957874 (w500719 n v 1) ![E₁, E₂] = w734374 E₁ E₂ v := by
  rw [w439512.w186611]
  cases v with
  | infty => funext ω; simp [w500719, w734374]
  | coe s => funext ω; simp [w500719, w734374]

theorem w906325 {n : ℕ} (hn : 1 ≤ n) : w117678 p 0 (1 : ZMod (p ^ n)) = 1 := by
  haveI : Fact (1 < p ^ n) := ⟨Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt⟩
  simp [w117678, ZMod.val_one]

theorem w461603 {n : ℕ} (hn : 1 ≤ n) (s : ZMod p) : w117678 p 0 ((s.val : ℕ) : ZMod (p ^ n)) = s := by
  have hlt : s.val < p ^ n := lt_of_lt_of_le (ZMod.val_lt s) (Nat.le_self_pow (by omega) p)
  unfold w117678
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, pow_zero, Nat.div_one, ZMod.natCast_zmod_val]

theorem w548252 {n : ℕ} : w117678 p 0 (0 : ZMod (p ^ n)) = 0 := by
  simp [w117678]

theorem w169457 {n : ℕ} (hn : 1 ≤ n) (s : ZMod p) : w117678 p 0 (s.cast : ZMod (p ^ n)) = s := by
  rw [← ZMod.natCast_val]
  exact w461603 hn s

theorem w343065 {n : ℕ} (hn : 1 ≤ n) (E₁ E₂ : w131897 → ZMod (p ^ n)) (i : ℕ) (v : OnePoint (ZMod p)) :
    w020511 i (w500719 n v 0) ![E₁, E₂] = w339665 (w117678 p i ∘ E₁) (w117678 p i ∘ E₂) v := by
  funext ω
  cases v with
  | infty => simp [w020511, v957874, w500719, w339665, Fin.sum_univ_two, w906325 hn, w169457 hn, w548252]
  | coe s => simp [w020511, v957874, w500719, w339665, Fin.sum_univ_two, w906325 hn, w169457 hn, w548252]

theorem w496182 {n : ℕ} (hn : 1 ≤ n) (E₁ E₂ : w131897 → ZMod (p ^ n)) (i : ℕ) (v : OnePoint (ZMod p)) :
    w020511 i (w500719 n v 1) ![E₁, E₂] = w734374 (w117678 p i ∘ E₁) (w117678 p i ∘ E₂) v := by
  funext ω
  cases v with
  | infty => simp [w020511, v957874, w500719, w734374, Fin.sum_univ_two, w906325 hn, w169457 hn, w548252]
  | coe s => simp [w020511, v957874, w500719, w734374, Fin.sum_univ_two, w906325 hn, w169457 hn, w548252]

end w883580.Cone.w061780
