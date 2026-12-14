module

public import P.M76592
import P.M65924
import P.M64606
import P.M72930

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784
open MeasureTheory
variable {r : w879198 (w142571 w656522) (w142571 w656522)} {σ κ : Type} [Fintype σ] [DecidableEq σ] [Fintype κ]

theorem w838749 (h : w333854 r) {ρ : w256928 r} (m : w899978 ρ) {I : Finset w656522} (A : w448677 r I)
    (s : w911996 w656522 σ κ) (hs : s.v225906 (w338030 I)) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun β => Real.exp (a * β) * w322504.w553964 (w104239 s.v fun i => (m.F (s.x i)).step (β - s.β i)))
      Set.univ ∧
    w072078 r s a = ∫ β, a * Real.exp (a * β) * w322504.w553964 (w104239 s.v fun i => (m.F (s.x i)).step (β - s.β i)) := by
  obtain ⟨ρ'⟩ := A.r.w273739
  obtain ⟨hi, e⟩ := w562864.w164313 ρ' (s.v.map (↑)) s.β h hs.1 ha
  simp only [w562864.w269418 m ρ' s.v hs.1]
  refine ⟨integrableOn_univ.2 ((hi.const_mul a⁻¹).congr (.of_forall fun β => ?_)), Eq.trans ?_ e⟩
  · simp only [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  · exact congrArg NNReal.toReal (A.agree _ (fun i => ⟨w745815 (s.x i) a, a * s.β i⟩) _ (fun _ => w356567 I)
      fun i => (hs.1 i).w745815 a).symm

theorem w517162 (h : w333854 r) {ρ : w256928 r} (m : w899978 ρ) {I : Finset w656522} (A : w448677 r I)
    (s : w911996 w656522 σ κ) (hs : s.v225906 (w338030 I)) :
    Tendsto (fun L : ℕ => (Fintype.card σ : ℝ) * (L * (Real.log (w072078 r s (1 / L)) - Real.log (Fintype.card σ))))
      atTop (𝓝 (w445076 m.F s)) := by
  set f := fun β => w322504.w553964 (w104239 s.v fun i => (m.F (s.x i)).step (β - s.β i)) with hf
  have deg : w445076 m.F s = ∫ β, (f β - if β < 0 then (Fintype.card σ : ℝ) else 0) := by
    rw [w445076, dite_eq_left (Finite.of_fintype σ), Subsingleton.elim (Fintype.ofFinite σ) ‹_›]
  have top : w322504.w553964 (⊤ : m.W.N.Sub σ) = Fintype.card σ := by rw [w322504.w038050, h.v296260 m, mul_one]
  have anti : Antitone f := fun β β' hβ =>
    w322504.w168669 (iSup_mono fun i => w562864.w766337 _ ((m.F (s.x i)).anti (sub_le_sub_right hβ _)))
  have le : ∀ β, f β ≤ Fintype.card σ := fun β => top ▸ w322504.w168669 le_top
  choose e he using hs.2
  rw [deg]
  refine w562864.w270382 anti.measurable (fun _ => w322504.w847496 _) le
    (fun a ha => (w838749 h m A s hs ha).imp_left integrableOn_univ.1) ?_
  have tail : ∀ j, IntegrableOn (fun β => m.W.N.v296260 - w322504.w553964 ((m.F (s.x (e j))).step (β - s.β (e j))))
      (Set.Iio 0) := fun j => by
    have := (w562864.w437863 (m.F (s.x (e j))) (-s.β (e j))).integrable_indicator measurableSet_Iio
    refine (integrable_indicator_iff measurableSet_Iio).1 ((this.comp_sub_right (s.β (e j))).congr
      (.of_forall fun β => ?_))
    simp only [Set.indicator, Set.mem_Iio, sub_lt_iff_lt_add, neg_add_cancel]
    rfl
  refine (integrable_finsetSum univ fun j _ => tail j).mono' (measurable_const.sub anti.measurable).aestronglyMeasurable
    (.of_forall fun β => ?_)
  rw [Real.norm_of_nonneg (sub_nonneg.2 (le β)), ← top]
  exact w562864.w745917 s.v _ e he

end w357961.v174784
