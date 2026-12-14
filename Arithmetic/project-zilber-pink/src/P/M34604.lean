module

public import P.M42797
public import P.M03842

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace w357961.v174784.v287214

variable {F F' : Flat} {I : Finset w656522} {x : w142571 w656522} {r : w879198 (w142571 w656522) (w142571 w656522)}

theorem w902887 (x : w142571 w656522) : w745815 x 0 = w142571.v665726 := if_pos le_rfl

theorem w513888 (I : Finset w656522) (x : w142571 w656522) : w894781 I x ^ 2 = w142571.w401833 I x x :=
  Real.sq_sqrt (w392374 I x)

theorem w791735 (h : w375746 F r) (hx : w338030 I x)
    (one : ∀ y ≥ (0 : ℝ), r.v122109 ⟨w142571.v665726, 0⟩ ⟨w745815 x y, 0⟩ = Real.exp (y ^ 2 * w894781 I x ^ 2 / 2))
    (two : ∀ y ≥ (0 : ℝ), ∀ β, r.v832052 (fun _ : Unit => ⟨w142571.v665726, 0⟩)
      (fun o : Bool => if o then ⟨w745815 x y, β⟩ else ⟨w142571.v665726, 0⟩) = w761973 (y * w894781 I x) β 0) :
    w495768 F I x := by
  refine ⟨fun y hy => ?_, fun y hy β => ?_⟩
  · rw [← one y hy]
    refine (h I (fun _ : Unit => ⟨w142571.v665726, 0⟩) (fun _ : Unit => ⟨w745815 x y, 0⟩) 1
      (fun _ => w356567 I) fun _ => hx.w745815 y).congr fun j => ?_
    simp only [neg_zero, w972818, w483122]
    exact w227563 one_pos w328008 (w759140 _)
  · rw [← two y hy β]
    refine (h I (fun _ : Unit => ⟨w142571.v665726, 0⟩)
      (fun o : Bool => if o then ⟨w745815 x y, β⟩ else ⟨w142571.v665726, 0⟩) (fun _ _ => 1)
      (fun _ => w356567 I) fun o => by cases o; exacts [w356567 I, hx.w745815 y]).congr
      fun j => w465261 one_pos
        (fun _ => by simpa [w972818, v879065.w712604] using w328008) (fun o => ?_) _
    cases o
    · simpa [w972818, v879065.w712604] using w328008
    · exact w759140 _

theorem w135719 (h0 : w333854 r) (hx : w338030 I x) :
    w180619 r (fun _ : Bool => w745815 x) (fun _ : Bool => w745815 x) fun _ _ => w142571.w401833 I x x :=
  h0.chain I (fun _ => x) (fun _ => hx.1) hx.w047643

theorem w977102 (h : w375746 F r) (h0 : w333854 r) (hx : w338030 I x) : w495768 F I x :=
  have e := w135719 h0 hx
  have z : ∀ _ : Bool, w745815 x 0 = w142571.v665726 := fun _ => w902887 x
  w791735 h hx (fun y hy => by rw [e.v433296 z z true hy, w513888]; simp)
    fun y hy β => e.w649708 z z true hy β 0

theorem w591986 (hm : w012116 F F') (h : w375746 F r) (h0 : w333854 r) (hx : w338030 I x) :
    w495768 F' I x :=
  have e := w135719 h0 hx
  have z : ∀ _ : Bool, w745815 x 0 = w142571.v665726 := fun _ => w902887 x
  w791735 (h.v388146 hm) hx
    (fun y hy => by rw [w397752, e.w929360 z z true hy, w513888]; simp)
    fun y hy β => Eq.trans (congrArg NNReal.toReal <| (r.w703749 _ _ _).trans <| by
      congr 1 <;> funext o <;> cases o <;> first | rfl | simp [Tag.v480196])
      (e.w898106 z z true hy β 0)

theorem w384770 {σ : ℝ} (hσ : 0 < σ) (b : ℝ) : w051151 σ b ≤ 1 - w051151 σ (-b) := by
  haveI := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  have hm : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hS : MeasurableSet {z : ℝ | -b ≤ σ * z} :=
    measurableSet_le measurable_const (measurable_const.mul measurable_id)
  have h1 : (gaussianReal 0 1).real {-b / σ} = 0 := by simp [Measure.real]
  unfold w051151
  conv_lhs => rw [← hm]
  rw [map_measureReal_apply (f := fun x : ℝ => -x) (by fun_prop)
    (measurableSet_le measurable_const (by fun_prop) : MeasurableSet {z : ℝ | b ≤ σ * z}),
    ← probReal_compl_eq_one_sub hS]
  refine (measureReal_mono (s₂ := {z | -b ≤ σ * z}ᶜ ∪ {-b / σ}) fun z hz => ?_).trans
    ((measureReal_union_le _ _).trans (by rw [h1, add_zero]))
  simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_union, Set.mem_compl_iff,
    Set.mem_singleton_iff, not_le, mul_neg] at hz ⊢
  rcases (show σ * z ≤ -b by linarith).lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ((eq_div_iff hσ.ne').2 (by rw [mul_comm]; exact h))

end w357961.v174784.v287214
