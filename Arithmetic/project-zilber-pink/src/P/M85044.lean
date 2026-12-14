module
public import P.M25131

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace w883580.Field.w696189.w098341
open w357961 w903466 v767560

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

def v095923 {k : ℕ} (E : h.w555175 k) (Hp : ℕ) : ℝ :=
  ∑ v, h.v319926 (E.z v) + ((E.w492462 : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.w492462 : ℝ) + 1)) +
    ((E.w492462 : ℝ) + 1) * Real.log Hp

def w877549 (c : ℝ) {k : ℕ} (E : h.w555175 k) (Hp : ℕ) : ℝ :=
  c * ((E.w492462 : ℝ) + 1) * (∑ v, h.v319926 (E.z v) +
    ((E.w492462 : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.w492462 : ℝ) + 1)) + ((E.w492462 : ℝ) + 1) * Real.log Hp)

def w102631 (c : ℝ) {k : ℕ} (E : h.w555175 k) : ℝ :=
  ∑ v, h.v319926 (E.z v) + c * ((E.w492462 : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.w492462 : ℝ) + 1))

theorem w293266 {k : ℕ} (E : h.w555175 k) : 0 ≤ ∑ v, h.v319926 (E.z v) :=
  Finset.sum_nonneg fun v _ => h.w488754 (E.fin v)

theorem w608687 {k : ℕ} (E : h.w555175 k) : 0 ≤ Real.log (2 * E.H * ((E.w492462 : ℝ) + 1)) := by
  apply Real.log_nonneg
  have h1 : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have h2 : (0 : ℝ) ≤ E.w492462 := Nat.cast_nonneg _
  nlinarith

theorem w581538 {k : ℕ} (E : h.w555175 k) {Hp : ℕ} (hHp : 1 ≤ Hp) : 0 ≤ v095923 h E Hp := by
  have h0 := w293266 h E
  have h1 := w608687 h E
  have h2 : 0 ≤ Real.log Hp := Real.log_nonneg (by exact_mod_cast hHp)
  have h3 : (0 : ℝ) ≤ E.w492462 := Nat.cast_nonneg _
  unfold v095923
  positivity

theorem w974301 (c : ℝ) {k : ℕ} (E : h.w555175 k) (Hp : ℕ) :
    w877549 h c E Hp = c * ((E.w492462 : ℝ) + 1) * v095923 h E Hp := rfl

theorem w258755 {c c' : ℝ} (hc : c ≤ c') {k : ℕ} (E : h.w555175 k) {Hp : ℕ} (hHp : 1 ≤ Hp) :
    w877549 h c E Hp ≤ w877549 h c' E Hp := by
  rw [w974301, w974301]
  have := w581538 h E hHp
  have h3 : (0 : ℝ) ≤ E.w492462 := Nat.cast_nonneg _
  have : 0 ≤ ((E.w492462 : ℝ) + 1) * v095923 h E Hp := by positivity
  nlinarith

theorem w065632 {c : ℝ} (hc : 0 ≤ c) {k : ℕ} (E : h.w555175 k) {Hp : ℕ} (hHp : 1 ≤ Hp) :
    w877549 h c E 1 ≤ w877549 h c E Hp := by
  rw [w974301, w974301]
  have h2 : 0 ≤ Real.log Hp := Real.log_nonneg (by exact_mod_cast hHp)
  have h3 : (0 : ℝ) ≤ E.w492462 := Nat.cast_nonneg _
  have : v095923 h E 1 ≤ v095923 h E Hp := by
    unfold v095923
    simp only [Nat.cast_one, Real.log_one, mul_zero, add_zero]
    nlinarith
  have : 0 ≤ c * ((E.w492462 : ℝ) + 1) := by positivity
  exact mul_le_mul_of_nonneg_left ‹_› this

theorem w468070 (c c' : ℝ) {k : ℕ} (E : h.w555175 k) (Hp : ℕ) :
    w877549 h c E Hp + w877549 h c' E Hp = w877549 h (c + c') E Hp := by
  rw [w974301, w974301, w974301]; ring

theorem w602961 {c : ℝ} {k : ℕ} (E : h.w555175 k) {Hp : ℕ} (hHp : 1 ≤ Hp) :
    (2 * (E.w492462 : ℝ) + 1) * w102631 h c E ≤ w877549 h (2 * max 1 c) E Hp := by
  rw [w974301]
  have h0 := w293266 h E
  have h1 := w608687 h E
  have h2 : 0 ≤ Real.log Hp := Real.log_nonneg (by exact_mod_cast hHp)
  have h3 : (0 : ℝ) ≤ E.w492462 := Nat.cast_nonneg _
  have hm1 : (1 : ℝ) ≤ max 1 c := le_max_left _ _
  have w171211 : c ≤ max 1 c := le_max_right _ _
  have hg : w102631 h c E ≤ max 1 c * v095923 h E Hp := by
    unfold w102631 v095923
    have a1 : ∑ v, h.v319926 (E.z v) ≤ max 1 c * ∑ v, h.v319926 (E.z v) := by nlinarith
    have a2 : c * ((E.w492462 : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.w492462 : ℝ) + 1)) ≤
        max 1 c * (((E.w492462 : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.w492462 : ℝ) + 1))) := by
      have : 0 ≤ ((E.w492462 : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.w492462 : ℝ) + 1)) := by positivity
      nlinarith
    have a3 : 0 ≤ max 1 c * (((E.w492462 : ℝ) + 1) * Real.log Hp) := by positivity
    nlinarith
  have hb := w581538 h E hHp
  have hg0 : 0 ≤ w102631 h c E ∨ w102631 h c E < 0 := le_or_gt _ _
  rcases hg0 with hg0 | hg0
  · calc (2 * (E.w492462 : ℝ) + 1) * w102631 h c E ≤ (2 * ((E.w492462 : ℝ) + 1)) * w102631 h c E := by nlinarith
      _ ≤ (2 * ((E.w492462 : ℝ) + 1)) * (max 1 c * v095923 h E Hp) := by
          apply mul_le_mul_of_nonneg_left hg; positivity
      _ = 2 * max 1 c * ((E.w492462 : ℝ) + 1) * v095923 h E Hp := by ring
  · have : 0 ≤ 2 * max 1 c * ((E.w492462 : ℝ) + 1) * v095923 h E Hp := by positivity
    nlinarith

end w883580.Field.w696189.w098341
