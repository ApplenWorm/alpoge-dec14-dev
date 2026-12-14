import P.M41348

noncomputable section

namespace w439130.w893729.Inter

open Module w902588 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

def w687055 {F : Type} [Field F] (g : F → ℝ) : Prop := ∀ a a', a ≠ 0 → a' ≠ 0 → g (a * a') = g a + g a'

namespace w687055

variable {F : Type} [Field F] {g : F → ℝ} (h : w687055 g)
include h

theorem v122109 : g 1 = 0 := by simpa using h 1 1 one_ne_zero one_ne_zero

theorem v308409 {a : F} (ha : a ≠ 0) : g a⁻¹ = -g a := by
  have := h a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, h.v122109] at this
  linarith

theorem v964276 {a a' : F} (ha : a ≠ 0) (ha' : a' ≠ 0) : g (a / a') = g a - g a' := by
  rw [div_eq_mul_inv, h _ _ ha (inv_ne_zero ha'), h.v308409 ha', sub_eq_add_neg]

theorem pow {a : F} (ha : a ≠ 0) (n : ℕ) : g (a ^ n) = n * g a := by
  induction n with
  | zero => simp [h.v122109]
  | succ n ih => rw [pow_succ, h _ _ (pow_ne_zero n ha) ha, ih]; push_cast; ring

theorem v802288 {a : F} (ha : a ≠ 0) (n : ℤ) : g (a ^ n) = n * g a := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · simp [h.pow ha]
  · simp [h.v308409 (pow_ne_zero n ha), h.pow ha]

theorem v227210 {J : Type} (s : Finset J) (a : J → F) (ha : ∀ j ∈ s, a j ≠ 0) : g (∏ j ∈ s, a j) = ∑ j ∈ s, g (a j) := by
  induction s using Finset.induction_on with
  | empty => simp [h.v122109]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, h _ _ (ha j (Finset.mem_insert_self _ _))
      (Finset.prod_ne_zero_iff.2 fun i hi => ha i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => ha i (Finset.mem_insert_of_mem hi)]

end w687055

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem w822511 (w : Valuation F ℝ≥0) : w687055 fun a => w553964 (w a) := fun a a' ha ha' => by
  simp only [map_mul]
  exact w309752 ((map_ne_zero w).2 ha) ((map_ne_zero w).2 ha')

def lead (b : Valuation Ω ℝ≥0) (x : w877358 Ω F) (a : F) : ℝ := w553964 (b (x.val (a / x.v901826 ^ x.v121985 a)))

theorem w418042 (b : Valuation Ω ℝ≥0) {x : w877358 Ω F} {a : F} (h : x.v121985 a = 0) :
    lead b x a = w553964 (b (x.val a)) := by simp [lead, h]

variable [w030724 Ω F]

theorem w376332 (hC : w325526) (x : w877358 Ω F) {a : F} (ha : a ≠ 0) :
    a / x.v901826 ^ x.v121985 a ≠ 0 ∧ x.v121985 (a / x.v901826 ^ x.v121985 a) = 0 ∧ x.val (a / x.v901826 ^ x.v121985 a) ≠ 0 := by
  have hp := x.w211839 hC.w477299
  have h1 : a / x.v901826 ^ x.v121985 a ≠ 0 := div_ne_zero ha (zpow_ne_zero _ hp)
  have h2 : x.v121985 (a / x.v901826 ^ x.v121985 a) = 0 := by
    rw [x.w620740 hC.w633397 ha (zpow_ne_zero _ hp), x.w674486 hC.w633397 hp, x.w768506 hC.w477299]
    ring
  exact ⟨h1, h2, (x.v385516 hC h1 (Or.inr h2.ge)).2 h2⟩

theorem w902728 (hC : w325526) (b : Valuation Ω ℝ≥0) (x : w877358 Ω F) : w687055 (lead b x) := fun a a' ha ha' => by
  obtain ⟨-, h2, h3⟩ := w376332 hC x ha
  obtain ⟨-, h2', w977972⟩ := w376332 hC x ha'
  have hp := x.w211839 hC.w477299
  unfold lead
  rw [hC.w633397 Ω F x a a' ha ha', zpow_add₀ hp, mul_div_mul_comm,
    x.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (Or.inr h2.ge) (Or.inr h2'.ge), map_mul]
  exact w309752 ((map_ne_zero b).2 h3) ((map_ne_zero b).2 w977972)

end w439130.w893729.Inter
