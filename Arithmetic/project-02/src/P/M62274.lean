import P.M74189

noncomputable section
namespace w439130.w618655.w872023
open w902588
open scoped NNReal Classical IntermediateField

section Ord
variable (w473844 : w325526) {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F] (P : w877358 k F)
include w473844

theorem v976526 : P.v121985 1 = 0 := by
  have := w473844.w041664 k F P 1 one_ne_zero
  rwa [map_one] at this

theorem v232594 {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : P.v121985 (a * b) = P.v121985 a + P.v121985 b :=
  w473844.w633397 k F P a b ha hb

theorem v182947 {a : F} (ha : a ≠ 0) (n : ℕ) : P.v121985 (a ^ n) = n * P.v121985 a := by
  induction n with
  | zero => rw [pow_zero, v976526 w473844 P]; simp
  | succ n ih =>
    rw [pow_succ, v232594 w473844 P (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem w926864 {a : F} (ha : a ≠ 0) : P.v121985 a⁻¹ = -P.v121985 a := by
  have := v232594 w473844 P ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, v976526 w473844 P] at this
  linarith

theorem w620740 {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : P.v121985 (a / b) = P.v121985 a - P.v121985 b := by
  rw [div_eq_mul_inv, v232594 w473844 P ha (inv_ne_zero hb), w926864 w473844 P hb]
  ring

end Ord

section Div
variable {k F : Type} [Field k] [Field F] [Algebra k F] {r : ℕ}

def nz (a : Fin r → F) : Finset (Fin r) :=
  @Finset.filter _ (fun i => a i ≠ 0) (fun _ => Classical.propDecidable _) Finset.univ

theorem w537966 {a : Fin r → F} {i : Fin r} : i ∈ nz a ↔ a i ≠ 0 := by
  simp only [nz, Finset.mem_filter, Finset.mem_univ, true_and]

def w262051 (a : Fin r → F) (h : ∃ i, a i ≠ 0) (P : w877358 k F) : ℤ :=
  (nz a).sup' (let ⟨i, hi⟩ := h; ⟨i, w537966.2 hi⟩) fun i => -P.v121985 (a i)

theorem w749327 (a : Fin r → F) (h) (P : w877358 k F) {i : Fin r} (hi : a i ≠ 0) :
    -P.v121985 (a i) ≤ w262051 a h P :=
  Finset.le_sup' (fun i => -P.v121985 (a i)) (w537966.2 hi)

theorem w066319 (a : Fin r → F) (h) (P : w877358 k F) {m : ℤ} (hm : ∀ i, a i ≠ 0 → -P.v121985 (a i) ≤ m) :
    w262051 a h P ≤ m :=
  Finset.sup'_le _ _ fun i hi => hm i (w537966.1 hi)

theorem w233878 (w473844 : w325526) [w030724 k F] (a : Fin r → F) (h) :
    (Function.support (w262051 (k := k) a h)).Finite := by
  have hfin : ∀ i : Fin r, {P : w877358 k F | a i ≠ 0 ∧ P.v121985 (a i) ≠ 0}.Finite := fun i => by
    by_cases hi : a i = 0
    · exact Set.finite_empty.subset fun P hP => absurd hi hP.1
    · exact (w473844.w907986 k F (a i) hi).subset fun P hP => hP.2
  refine (Set.finite_iUnion hfin).subset fun P hP => ?_
  rw [Set.mem_iUnion]
  by_contra hno
  have hz : ∀ i, a i ≠ 0 → P.v121985 (a i) = 0 := fun i hi => by
    by_contra h'
    exact hno ⟨i, show a i ≠ 0 ∧ P.v121985 (a i) ≠ 0 from ⟨hi, h'⟩⟩
  apply hP
  obtain ⟨i0, w069362⟩ := id h
  apply le_antisymm
  · exact w066319 a h P fun i hi => by rw [hz i hi]; simp
  · have := w749327 a h P w069362
    rw [hz i0 w069362] at this
    simpa using this

theorem w975539 {α : Type} (D : α →₀ ℤ) {S : Finset α} (h : D.support ⊆ S) :
    (D.sum fun _ n => n) = ∑ P ∈ S, D P :=
  Finsupp.sum_of_support_subset D h _ fun _ _ => rfl

theorem w116329 {α : Type} (D : α →₀ ℤ) :
    ∃ ψ : α →₀ ℝ, (∀ P, ψ P = (D P : ℝ)) ∧ ψ.sum (fun _ x => x) = ((D.sum fun _ n => n : ℤ) : ℝ) :=
  ⟨Finsupp.mapRange (Int.cast : ℤ → ℝ) Int.cast_zero D, fun P => Finsupp.mapRange_apply ..,
    by rw [Finsupp.sum_mapRange_index (fun _ => rfl)]; simp only [Finsupp.sum, Int.cast_sum]⟩

end Div

theorem w987527 {Ω : Type} [Field Ω] (b : Valuation Ω ℝ≥0) {a : Ω} (h : a ≠ 0) : 0 < (b a : ℝ) :=
  NNReal.coe_pos.2 (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff b).2 h))

section Height
variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

def w087351 : v752461 L t := ⟨⊥, inferInstance⟩

theorem w120716 (w878357 : w476863 L t) (N : v752461 L t) (π : w267866 L t → w877358 L N.1)
    (w472461 : ∀ b (a : N.1), w553964 (b.1 a) = (π b).v121985 a * b.v791575 N) {r : ℕ} (a : Fin r → N.1)
    (h : ∃ i, a i ≠ 0) (b : w267866 L t) :
    Real.log (⨆ i, (b.1 (a i : Ω) : ℝ)) = (w262051 a h (π b) : ℝ) * b.v791575 N := by
  obtain ⟨hu, -, -⟩ := w878357.w405995 N b
  obtain ⟨w271445, w853608⟩ := id h
  haveI : Nonempty (Fin r) := ⟨w271445⟩
  obtain ⟨i, hi⟩ : ∃ i, (b.1 (a i : Ω) : ℝ) = ⨆ i, (b.1 (a i : Ω) : ℝ) := exists_eq_ciSup_of_finite
  have w713276 : ∀ j, a j ≠ 0 → (a j : Ω) ≠ 0 := fun j hj h0 => hj (Subtype.ext h0)
  have hpos : ∀ j, a j ≠ 0 → 0 < (b.1 (a j : Ω) : ℝ) := fun j hj => w987527 b.1 (w713276 j hj)
  have hmax : ∀ j, (b.1 (a j : Ω) : ℝ) ≤ b.1 (a i : Ω) := fun j => by
    rw [hi]
    exact le_ciSup (f := fun j => (b.1 (a j : Ω) : ℝ)) (Set.finite_range _).bddAbove j
  have hai : a i ≠ 0 := by
    intro h0
    have := (hpos w271445 w853608).trans_le (hmax w271445)
    rw [h0] at this
    simp at this
  have w463900 : ∀ j, a j ≠ 0 → Real.log (b.1 (a j : Ω) : ℝ) = -((π b).v121985 (a j) : ℝ) * b.v791575 N :=
    fun j _ => by
      have := w472461 b (a j)
      unfold w553964 at this
      linarith
  rw [← hi, w463900 i hai]
  have hD : w262051 a h (π b) = -(π b).v121985 (a i) := by
    apply le_antisymm
    · apply w066319
      intro j hj
      have h1 := Real.log_le_log (hpos j hj) (hmax j)
      rw [w463900 j hj, w463900 i hai] at h1
      have h2 : -((π b).v121985 (a j) : ℝ) ≤ -((π b).v121985 (a i) : ℝ) := le_of_mul_le_mul_right h1 hu
      exact_mod_cast h2
    · exact w749327 a h (π b) hai
  rw [hD]
  push_cast
  ring

end Height

end w872023
end w439130.w618655
