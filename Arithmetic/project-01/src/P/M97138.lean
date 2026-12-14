import P.M62199
import P.M27255

noncomputable section
open Filter Topology Complex MeasureTheory
namespace w675311.w776185

theorem w600928 : w056416 → w361255 → w592678 → w545398 → w245994 := by
  intro l d1 d2 d3 n V _ _ _ G Z
  obtain ⟨c1, -, w915672, w905775, -⟩ := d1 n Z
  obtain ⟨-, t2, w823203, w748634, -⟩ := d3 n V G Z
  obtain ⟨g1, g2, -, -, w120277, -⟩ := l.G2 n V G
  have sσ := w748634 (fun x => G.σ (Z.g x)) (by simp)
  have gp := fun x => (l.w400965 n).2.1 _ (Z.pos x)
  have w586492 : ∀ x, (Z.g x).det ≠ 0 := fun x z => (gp x).1.ne' (by rw [z, zero_re])
  have w039537 : ∀ (u v : Z.M → V) (c : w289150 n Z.M) y, G.q (G.rep u c y) (G.rep v c y) = ((toP c y).det : ℝ) * G.q (u (c.symm y)) (v (c.symm y)) := fun u v c y => w120277 _ _ _
  have w930378 : ∀ c : w289150 n Z.M, w091285 c → ∀ y ∈ c.target, ContinuousAt (fun z => (toP c z).det * (Z.g (c.symm z)).det.re) y := fun c s y m => by
    obtain ⟨c', h, m', -⟩ := sσ (c.symm y)
    have a := (w905775 c c' s (c1 c' h).1 _ ⟨c.map_target m, m'⟩).1
    rw [c.right_inv m] at a
    have b : ContinuousAt (w646849 Z.g c') (c' (c.symm y)) :=
      continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => ((w823203 c' h _ (c'.map_source m')).2.1 j k).continuousAt
    have w747348 : ContinuousAt (fun z => (v159054 c c' z).det) y := ContinuousLinearMap.continuous_det.continuousAt.comp (a.continuousAt_fderiv (by simp))
    have w583709 : ContinuousAt (fun z => (w646849 Z.g c' (c' (c.symm z))).det.re) y :=
      (continuous_re.comp continuous_id.matrix_det).continuousAt.comp (ContinuousAt.comp (f := c' ∘ c.symm) b a.continuousAt)
    refine (w747348.mul w583709).congr ?_
    filter_upwards [c.open_target.mem_nhds m, (c.continuousAt_symm m).eventually (c'.open_source.mem_nhds m')] with z w617143 w020316
    have e := (w905775 c c' s (c1 c' h).1 _ ⟨c.map_target w617143, w020316⟩).2.2.1
    rw [c.right_inv w617143] at e
    have e' : (toP c z).det = (toP c' (c' (c.symm z))).det * (v159054 c c' z).det := by
      rw [e]
      exact LinearMap.det_comp _ _
    show (v159054 c c' z).det * (pull _ _).det.re = _
    rw [(((l.w400965 n).1 _ ((c1 c' h).2 _ (c'.map_source w020316)).1).2.2.2.2.2 _).2.2.1, c'.left_inv w020316, re_ofReal_mul, e']
    ring
  refine ⟨fun u v w592866 w743629 => ?_, fun c K s k sub => ?_⟩
  · have cF : Continuous fun x => G.q (u x) (v x) / (Z.g x).det := continuous_iff_continuousAt.2 fun x => by
      obtain ⟨c, h, m, -⟩ := w592866 x
      have s := (c1 c h).1
      have m' := c.map_source m
      have a : ContinuousAt (fun y => G.q (G.rep u c y) (G.rep v c y) / (((toP c y).det * (Z.g (c.symm y)).det.re : ℝ) : ℂ)) (c x) :=
        ((G.q.continuous.continuousAt.comp (((d2 n V G Z).2.2.1 u w592866).2 c s _ m').1.continuousAt).clm_apply (((d2 n V G Z).2.2.1 v w743629).2 c s _ m').1.continuousAt).div
          (continuous_ofReal.continuousAt.comp (w930378 c s _ m')) (ofReal_ne_zero.2 (mul_pos (w915672 c s _ m').2.2 (gp _).1).ne')
      refine (a.comp (c.continuousAt m)).congr ?_
      filter_upwards [c.open_source.mem_nhds m] with z w617143
      rw [Function.comp_apply, w039537, c.left_inv w617143, ofReal_mul, ← (gp z).2.1, mul_div_mul_left _ _ (ofReal_ne_zero.2 (w915672 c s _ (c.map_source w617143)).2.2.ne')]
    refine ⟨cF, fun μ hμ c s A a m => (hμ.2.2 c s _ cF A a m).trans (congrArg _ (funext fun y => ?_))⟩
    rw [w039537, mul_assoc, mul_div_cancel₀ _ (w586492 _)]
  have e : ∀ y ∈ K, ∀ u : Z.M → V, (G.q (G.rep u c y) (G.w745287 (fun x => G.σ (Z.g x)) c y (G.rep u c y))).re =
      (toP c y).det * (G.q (u (c.symm y)) (G.σ (Z.g (c.symm y)) (u (c.symm y)))).re := fun y m u => by
    rw [← ((t2 c s y (sub m)).1 _).2.1 u, w039537, re_ofReal_mul]
  obtain ⟨C, C0, h⟩ := w788566.v387518 G.q k (S := G.w745287 (fun x => G.σ (Z.g x)) c) (fun y m => (((t2 c s y (sub m)).1 _).1 sσ).continuousAt.continuousWithinAt)
    (fun y m => (w930378 c s y (sub m)).continuousWithinAt) (fun y m => mul_pos (w915672 c s y (sub m)).2.2 (gp _).1) fun y m r w575353 => by
      have a : G.rep (fun _ : Z.M => G.Γ (w255332 c y) r) c y = r := by
        show (G.Γ (toP c y) * G.Γ (w255332 c y)) r = r
        rw [← g2, (w915672 c s y (sub m)).2.1, g1]
        rfl
      have b := e y m fun _ => G.Γ (w255332 c y) r
      rw [a] at b
      rw [b]
      exact mul_pos (w915672 c s y (sub m)).2.2 ((l.w557516 n V G _ (Z.pos _)).2.2.1 _ fun z => w575353 (a.symm.trans ((congrArg (G.Γ (toP c y)) z).trans (map_zero _))))
  refine ⟨C, C0, fun y m => ⟨fun u => ?_, (h y m).2⟩⟩
  have := (h y m).1 (G.rep u c y)
  rw [e y m, mul_div_mul_left _ _ (w915672 c s y (sub m)).2.2.ne', ← div_ofReal_re, ← (gp _).2.1] at this
  exact this

end w675311.w776185
