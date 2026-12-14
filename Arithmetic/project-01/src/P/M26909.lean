import P.M99354
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace w675311.w776185
namespace w624980
variable {n : ℕ}

theorem w264352 (A : E n →L[ℝ] E n) (g g' : w427199 n) (a : ℂ) : pull A (g + a • g') = pull A g + a • pull A g' := by
  simp only [pull, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem w296842 {Z : w990568 n} (g g' : Z.M → w427199 n) (a : ℂ) (c : w289150 n Z.M) (y : E n) :
    w646849 (fun x => g x + a • g' x) c y = w646849 g c y + a • w646849 g' c y := w264352 _ _ _ _

theorem v455516 (C : v285448) {Z : w990568 n} (g g' : Z.M → w427199 n) {c : w289150 n Z.M} (hc : w660551 c) {x : Z.M} (hx : x ∈ c.source) :
    (w646849 g c (c x)).det.re / (w646849 g' c (c x)).det.re = (g x).det.re / (g' x).det.re := by
  obtain ⟨-, -, -, -, -, w568345⟩ := (C.w400965 n).1 _ (((C.D1 n Z).1 c hc).2 _ (c.map_source hx)).1
  have pos : 0 < (toP c (c x)).det := ((C.D1 n Z).2.2.1 c ((C.D1 n Z).1 c hc).1 _ (c.map_source hx)).2.2
  rw [w646849, w646849, c.left_inv hx, (w568345 _).2.2.1, (w568345 _).2.2.1, re_ofReal_mul, re_ofReal_mul, mul_div_mul_left _ _ pos.ne']

end w624980

theorem w460567 : v285448 → w922719 := fun C n Z γ h => by
  refine continuous_iff_continuousAt.2 fun q => ?_
  obtain ⟨c, hc, hx, hγ⟩ := h q.2
  obtain ⟨m, ⟨G⟩⟩ := C.w979360 n
  obtain ⟨p, s, -⟩ := (C.w033410 n _ G Z).2.2.1 c hc _ (c.map_source hx)
  have h1 : ContinuousAt (w646849 Z.g c) (c q.2) :=
    continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => (s j k).continuousAt
  have h2 : ContinuousAt (fun q : ℝ × Z.M => c q.2) q :=
    ContinuousAt.comp (g := c) (c.continuousAt hx) continuous_snd.continuousAt
  have h0 : Continuous fun g : w427199 n => g.det.re := Complex.continuous_re.comp continuous_id.matrix_det
  have h3 : ContinuousAt (fun q : ℝ × Z.M => w646849 Z.g c (c q.2)) q :=
    ContinuousAt.comp (g := w646849 Z.g c) (f := fun q : ℝ × Z.M => c q.2) h1 h2
  have h4 : ContinuousAt (fun q : ℝ × Z.M => w646849 γ c (c q.2)) q :=
    ContinuousAt.comp (g := w646849 γ c) (f := fun q : ℝ × Z.M => c q.2) hγ h2
  have h5 : ContinuousAt (fun q : ℝ × Z.M => ((q.1 : ℝ) : ℂ)) q := (continuous_ofReal.comp continuous_fst).continuousAt
  have w911673 : ContinuousAt (fun q : ℝ × Z.M => (w646849 γ c (c q.2) + (q.1 : ℂ) • w646849 Z.g c (c q.2)).det.re /
      (w646849 Z.g c (c q.2)).det.re) q :=
    (h0.continuousAt.comp (h4.add (h5.smul h3))).div (h0.continuousAt.comp h3) ((C.w400965 n).2.1 _ p).1.ne'
  refine w911673.congr ?_
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hx)] with u hu
  rw [← w624980.w296842]
  exact w624980.v455516 C _ _ hc hu

end w675311.w776185
