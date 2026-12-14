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

theorem w838749 (h : w333854 r) {ρ : w256928 r} (m : w899978 ρ) {I : Finset w656522}
    (A : w448677 r I) (s : w911996 w656522 σ κ) (hs : s.v225906 (w338030 I)) {a : ℝ} (ha : 0 < a) :
    IntegrableOn
      (fun β => Real.exp (a * β) * w322504.w553964 (w104239 s.v fun i => (m.F (s.x i)).step (β - s.β i)))
      Set.univ ∧
    w072078 r s a = ∫ β, a * Real.exp (a * β) *
      w322504.w553964 (w104239 s.v fun i => (m.F (s.x i)).step (β - s.β i)) := by
  obtain ⟨ρ'⟩ := w141786.w273739 A.r
  have hx : ∀ i, w338030 I (s.x i) := hs.1
  obtain ⟨hi, w573381⟩ := w562864.w164313 ρ' (s.v.map (↑)) s.β h hx ha
  simp only [w562864.w269418 m ρ' s.v hx]
  refine ⟨integrableOn_univ.2 ?_, ?_⟩
  · simpa [← mul_assoc, ha.ne'] using hi.const_mul a⁻¹
  · rw [w072078, ← A.agree (fun _ : σ => (⟨w142571.v665726, 0⟩ : Tag (w142571 w656522)))
      (fun i => ⟨w745815 (s.x i) a, a * s.β i⟩) _ (fun _ => w356567 I) fun i => (hx i).w745815 a]
    exact w573381

theorem w517162 (h : w333854 r) {ρ : w256928 r} (m : w899978 ρ) {I : Finset w656522}
    (A : w448677 r I) (s : w911996 w656522 σ κ) (hs : s.v225906 (w338030 I)) :
    Tendsto (fun L : ℕ => (Fintype.card σ : ℝ) *
        (L * (Real.log (w072078 r s (1 / L)) - Real.log (Fintype.card σ))))
      atTop (𝓝 (w445076 m.F s)) := by
  set f := fun β => w322504.w553964 (w104239 s.v fun i => (m.F (s.x i)).step (β - s.β i)) with hf
  have anti : Antitone f := fun b b' hb => w322504.w168669 <| iSup_mono fun i =>
    v747052.Sub.w766337 _ ((m.F _).anti (by linarith))
  have top : w322504.w553964 (⊤ : m.W.N.Sub σ) = Fintype.card σ := by rw [w322504.w038050, h.v296260 m, mul_one]
  have shift (x : m.W.N.F) (t : ℝ) :
      IntegrableOn (fun β => m.W.N.v296260 - w322504.w553964 (x.step (β - t))) (Set.Iio 0) := by
    have := ((w562864.w437863 x (-t)).integrable_indicator
      measurableSet_Iio).comp_sub_right t
    refine (integrable_indicator_iff measurableSet_Iio).1
      (this.congr (Eventually.of_forall fun β => ?_))
    simp only [Set.indicator, Set.mem_Iio, sub_lt_iff_lt_add, neg_add_cancel]
    split_ifs <;> rfl
  choose e he using hs.2
  have low : IntegrableOn (fun β => (Fintype.card σ : ℝ) - f β) (Set.Iio 0) := by
    refine Integrable.mono'
      (integrable_finsetSum univ fun j _ => shift (m.F (s.x (e j))) (s.β (e j)))
      (measurable_const.sub anti.measurable).aestronglyMeasurable (Eventually.of_forall fun β => ?_)
    rw [Real.norm_of_nonneg (sub_nonneg.2 (top ▸ w322504.w168669 le_top)), ← top]
    exact w562864.w745917 s.v _ e he
  convert w562864.w270382 anti.measurable (fun β => w322504.w847496 _)
    (fun β => top ▸ w322504.w168669 le_top) (fun a ha => (w838749 h m A s hs ha).imp_left
      integrableOn_univ.1) low using 2
  simp only [w445076, Finite.of_fintype, dite_true, hf]
  congr!

end w357961.v174784
