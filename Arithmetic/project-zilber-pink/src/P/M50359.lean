import Mathlib
import P.M35830
set_option autoImplicit false

noncomputable section
namespace w581521.w926680
open Matrix Complex
open W hiding v782114 w356848 w076074 w926431 w158966 w024916 w925012 w867876 w644116 w873392 w999565 w303248 w366903 w727806 w200049 w250165 w822722 w025473
open w964983 (w488775 v930430 w379299 v376252 w595371)
open MeasureTheory Metric

section w361942
variable (D : w063846)

theorem w465510 {g : w427199 D.n ℝ} (hg : g ∈ w997872 D) : IsUnit g.det := by
  have h : g ∈ {g : w427199 D.n ℝ | w379299 D g} := connectedComponentIn_subset {g : w427199 D.n ℝ | w379299 D g} 1 hg
  obtain ⟨⟨hd, -⟩, -⟩ := h
  exact hd

theorem w736102 : (1 : w427199 D.n ℝ) ∈ w997872 D := by
  apply mem_connectedComponentIn
  show w379299 D 1
  refine And.intro (And.intro ?_ ?_) ?_
  · simp
  · intro x; simp
  · intro y hy; simpa using hy

abbrev w744754 : Type := {g : w427199 D.n ℝ // g ∈ w997872 D}

variable [hG : Fact v508713]
include hG

theorem w384014 : IsClosed (w997872 D) := (hG.out D).1

theorem w170353 {g : w427199 D.n ℝ} (hg : g ∈ w997872 D) : g⁻¹ ∈ w997872 D := ((hG.out D).2.2.1 g hg).2.1

theorem w399636 {g h : w427199 D.n ℝ} (hg : g ∈ w997872 D) (hh : h ∈ w997872 D) : g * h ∈ w997872 D :=
  ((hG.out D).2.2.1 g hg).2.2 h hh

instance w451410 : Group (w744754 D) where
  mul a b := ⟨a.1 * b.1, w399636 D a.2 b.2⟩
  one := ⟨1, w736102 D⟩
  inv a := ⟨a.1⁻¹, w170353 D a.2⟩
  mul_assoc a b c := Subtype.ext (Matrix.mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (Matrix.one_mul a.1)
  mul_one a := Subtype.ext (Matrix.mul_one a.1)
  inv_mul_cancel a := Subtype.ext (Matrix.nonsing_inv_mul a.1 (w465510 D a.2))

instance w573624 : IsTopologicalGroup (w744754 D) where
  continuous_mul := by
    show Continuous fun p : w744754 D × w744754 D => (⟨p.1.1 * p.2.1, w399636 D p.1.2 p.2.2⟩ : w744754 D)
    exact Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).matrix_mul
      (continuous_subtype_val.comp continuous_snd)) _
  continuous_inv := by
    show Continuous fun a : w744754 D => (⟨a.1⁻¹, w170353 D a.2⟩ : w744754 D)
    refine Continuous.subtype_mk ?_ _
    have hd : ∀ a : w744754 D, a.1.det ≠ 0 := fun a => (w465510 D a.2).ne_zero
    have he : (fun a : w744754 D => a.1⁻¹) = fun a => (a.1.det)⁻¹ • a.1.adjugate := by
      funext a; rw [Matrix.inv_def, Ring.inverse_eq_inv]
    rw [he]
    exact ((continuous_subtype_val.matrix_det).inv₀ hd).smul continuous_subtype_val.matrix_adjugate

instance w187730 : LocallyCompactSpace (w744754 D) := by
  haveI : LocallyCompactSpace (w427199 D.n ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin D.n → Fin D.n → ℝ))
  exact (w384014 D).locallyCompactSpace

theorem w614064 : ∃ ν, v880193 D ν := by
  letI : MeasurableSpace (w744754 D) := borel _
  haveI : BorelSpace (w744754 D) := ⟨rfl⟩
  let μ : Measure (w744754 D) := Measure.haar
  let f : w744754 D → w523590 D.n := fun a => a.1
  have hfc : Continuous f := continuous_subtype_val
  have hfm : Measurable f := hfc.measurable
  have hy₀ : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have w877104 : Continuous fun g : w523590 D.n => v974390 D D.y₀ (of g *ᵥ D.y₀) := by
    have w573381 : Continuous fun g : w523590 D.n => (of g *ᵥ D.y₀ - D.y₀) :=
      (continuous_id.matrix_mulVec continuous_const).sub continuous_const
    exact w573381.dotProduct (continuous_const.matrix_mulVec w573381)
  refine ⟨μ.map f, ?_, ?_, ?_⟩
  · have hc : MeasurableSet ((w997872 D)ᶜ : Set (w523590 D.n)) := (w384014 D).isOpen_compl.measurableSet
    refine (Measure.map_apply hfm hc).trans ?_
    exact measure_mono_null (fun a ha => (ha a.2).elim) measure_empty
  · intro h hh
    have hL : @Measurable (w523590 D.n) (w523590 D.n) _ _ fun g : w523590 D.n => (h * of g : w427199 D.n ℝ) :=
      (continuous_const.matrix_mul (continuous_id (X := w523590 D.n))).measurable
    refine (Measure.map_map hL hfm).trans ?_
    have hm : Measurable fun a : w744754 D => (⟨h, hh⟩ : w744754 D) * a :=
      (continuous_const.mul continuous_id).measurable
    show Measure.map (f ∘ fun a => (⟨h, hh⟩ : w744754 D) * a) μ = Measure.map f μ
    rw [← Measure.map_map hfm hm, map_mul_left_eq_self]
  · intro r hr
    have hS : MeasurableSet {g : w523590 D.n | v974390 D D.y₀ (of g *ᵥ D.y₀) ≤ r} :=
      (isClosed_le w877104 continuous_const).measurableSet
    rw [Measure.map_apply hfm hS]
    constructor
    · have hU : IsOpen {a : w744754 D | v974390 D D.y₀ (of (f a) *ᵥ D.y₀) < r} :=
        isOpen_lt (w877104.comp hfc) continuous_const
      have h1 : (1 : w744754 D) ∈ {a : w744754 D | v974390 D D.y₀ (of (f a) *ᵥ D.y₀) < r} := by
        show v974390 D D.y₀ ((1 : w427199 D.n ℝ) *ᵥ D.y₀) < r
        simpa [v974390, w770535] using hr
      exact lt_of_lt_of_le (hU.measure_pos μ ⟨1, h1⟩) (measure_mono fun a (ha : v974390 D D.y₀ (of (f a) *ᵥ D.y₀) < r) =>
        show v974390 D D.y₀ (of (f a) *ᵥ D.y₀) ≤ r from le_of_lt ha)
    · have hK := (w384014 D).isClosedEmbedding_subtypeVal.isCompact_preimage
        (((hG.out D).2.2.2.2 D.y₀ hy₀).1 r)
      have he : f ⁻¹' {g : w523590 D.n | v974390 D D.y₀ (of g *ᵥ D.y₀) ≤ r} =
          Subtype.val ⁻¹' {g ∈ w997872 D | v974390 D D.y₀ (g *ᵥ D.y₀) ≤ r} := by
        ext a
        exact Iff.intro (fun h => ⟨a.2, h⟩) (fun h => h.2)
      rw [he]
      exact hK.measure_lt_top

end w361942

theorem w084865 : w311168 := by
  intro hG D
  haveI : Fact v508713 := ⟨hG⟩
  exact w614064 D

end w581521.w926680
