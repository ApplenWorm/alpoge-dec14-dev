module
public import P.M14013
public import P.M31702
public import P.M29110

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : w131897 → ZMod (p ^ n)}

theorem w463505 (hW : w356041) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : w369767 (v908891 E₁ E₂)) (s : OnePoint (ZMod p)) :
    v812354 p N (fun v => w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ v) s =
      (N.card : ℝ≥0) • w372404 S n (w287704 U m (N.card : ℝ≥0)⁻¹) (w352953 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s := by
  have h3 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have hε2 : (N.card : ℝ≥0)⁻¹ + (N.card : ℝ≥0)⁻¹ ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [← two_mul, mul_inv_le_iff₀ (by linarith)]
    linarith
  have hε : (N.card : ℝ≥0)⁻¹ ≤ 1 - (N.card : ℝ≥0)⁻¹ := le_tsub_of_add_le_left hε2
  have w316566 : (N.card : ℝ≥0)⁻¹ ≤ 1 := le_trans le_self_add hε2
  apply w265864.w636099
  · rw [w278054 S hW hU hUI hm hε hE]
    refine (w161665 S hW hU hUI hm hk hE s).trans (le_of_eq ?_)
    rw [NNReal.coe_sub w316566]
    push_cast
    field_simp
    ring
  · exact w402096 S hW hU hUI hm hk hE s

end w883580.Cone
