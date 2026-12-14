module

public import P.M42797
public import P.M03842

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace w357961.v174784.v287214

variable {F F' : Flat} {I : Finset w656522} {x : w142571 w656522} {r : w879198 (w142571 w656522) (w142571 w656522)}

theorem w902887 (x : w142571 w656522) : w745815 x 0 = w142571.v665726 := ite_eq_left le_rfl

theorem w513888 (I : Finset w656522) (x : w142571 w656522) : w894781 I x ^ 2 = w142571.w401833 I x x :=
  Real.sq_sqrt (w392374 I x)

theorem w791735 (h : w375746 F r) (hx : w338030 I x)
    (one : ∀ y ≥ (0 : ℝ), r.v122109 ⟨w142571.v665726, 0⟩ ⟨w745815 x y, 0⟩ = Real.exp (y ^ 2 * w894781 I x ^ 2 / 2))
    (two : ∀ y ≥ (0 : ℝ), ∀ β, r.v832052 (fun _ : Unit => ⟨w142571.v665726, 0⟩)
      (fun o : Bool => if o then ⟨w745815 x y, β⟩ else ⟨w142571.v665726, 0⟩) = w761973 (y * w894781 I x) β 0) :
    w495768 F I x where
  one y hy := by
    rw [← one y hy]
    refine (h I (fun _ : Unit => ⟨w142571.v665726, 0⟩) (fun _ : Unit => ⟨w745815 x y, 0⟩) 1 (fun _ => w356567 I)
      fun _ => hx.w745815 y).congr fun j => ?_
    simp only [neg_zero, w972818]
    rw [w483122]
    exact w227563 one_pos w328008 (w759140 _)
  two y hy β := by
    rw [← two y hy β]
    refine (h I (fun _ : Unit => ⟨w142571.v665726, 0⟩) (fun o : Bool => if o then ⟨w745815 x y, β⟩ else ⟨w142571.v665726, 0⟩)
      (fun _ _ => 1) (fun _ => w356567 I) fun o => ?_).congr fun j => w465261 one_pos (fun _ => ?_)
        (fun o => ?_) _
    · cases o
      exacts [w356567 I, hx.w745815 y]
    · rw [neg_zero, w972818]
      exact w328008
    · cases o
      · change ((w928243 I j w142571.v665726).up 0).w712604
        rw [w972818]
        exact w328008
      · exact w759140 _

theorem w135719 (h0 : w333854 r) (hx : w338030 I x) :
    w180619 r (fun _ : Bool => w745815 x) (fun _ : Bool => w745815 x) fun _ _ => w142571.w401833 I x x :=
  h0.chain I (fun _ => x) (fun _ => hx.1) hx.w047643

theorem w977102 (h : w375746 F r) (h0 : w333854 r) (hx : w338030 I x) : w495768 F I x := by
  have hf := w135719 h0 hx
  refine w791735 h hx (fun y hy => ?_) fun y hy β => ?_
  · rw [hf.v433296 (fun _ => w902887 x) (fun _ => w902887 x) true hy, w513888, sub_zero, zero_add]
  · exact hf.w649708 (fun _ => w902887 x) (fun _ => w902887 x) true hy β 0

theorem w591986 (hm : w012116 F F') (h : w375746 F r) (h0 : w333854 r) (hx : w338030 I x) : w495768 F' I x := by
  have hf := w135719 h0 hx
  refine w791735 (h.v388146 hm) hx (fun y hy => ?_) fun y hy β => ?_
  · rw [w397752, hf.w929360 (fun _ => w902887 x) (fun _ => w902887 x) true hy, w513888, sub_zero, zero_add]
  · refine Eq.trans ?_ (hf.w898106 (fun _ => w902887 x) (fun _ => w902887 x) true hy β 0)
    refine congrArg NNReal.toReal ((r.w703749 _ _ _).trans ?_)
    congr 1
    · funext o
      cases o <;> rfl
    · funext _
      simp [Tag.v480196]

theorem w384770 {σ : ℝ} (hσ : 0 < σ) (b : ℝ) : w051151 σ b ≤ 1 - w051151 σ (-b) := by
  have hmeas : MeasurableSet {z : ℝ | -b ≤ σ * z} := measurableSet_le measurable_const (by fun_prop)
  have hneg : (gaussianReal 0 1).map (fun z : ℝ => -z) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  have hsym : w051151 σ b = (gaussianReal 0 1).real {z | σ * z ≤ -b} := by
    rw [← hneg, map_measureReal_apply (by fun_prop) (measurableSet_le (by fun_prop) measurable_const), w051151]
    congr 1
    ext z
    simp
  have hsub : {z | σ * z ≤ -b} ⊆ {z | -b ≤ σ * z}ᶜ ∪ {-b / σ} := fun z hz => by
    by_cases h : -b ≤ σ * z
    · exact Or.inr (eq_div_of_mul_eq hσ.ne' (by rw [mul_comm]; exact le_antisymm hz h))
    · exact Or.inl h
  have hatom : (gaussianReal 0 1).real {-b / σ} = 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    rw [Measure.real, measure_singleton, ENNReal.toReal_zero]
  calc w051151 σ b ≤ (gaussianReal 0 1).real ({z | -b ≤ σ * z}ᶜ ∪ {-b / σ}) := hsym ▸ measureReal_mono hsub
    _ ≤ (gaussianReal 0 1).real {z | -b ≤ σ * z}ᶜ + (gaussianReal 0 1).real {-b / σ} := measureReal_union_le _ _
    _ = 1 - w051151 σ (-b) := by rw [probReal_compl_eq_one_sub hmeas, hatom, add_zero, w051151]

end w357961.v174784.v287214
