module

public import P.M17294
import P.M81603

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace w357961.v174784.w260951
universe u

variable {N : Type} [w855532 N] [DecidableEq N] {I : Finset N} {x : w142571 N}

private theorem w482438 (I : Finset N) (Y : v973332 N) : 0 ≤ w536605 I Y := by
  unfold w536605
  refine Finset.expect_nonneg fun _ _ => neg_nonneg.2 (Real.log_nonpos (by positivity) ?_)
  exact_mod_cast Finset.dens_le_one

private theorem w392374 (I : Finset N) (x : w142571 N) :
    0 ≤ w142571.w401833 I x x :=
  intervalIntegral.integral_nonneg (w482438 I _) fun _ _ => mul_self_nonneg _

omit [DecidableEq N] in
private theorem w443841 (h : x.w892331 I) : w142571.w882850 I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun st => sup_le_sup_right (h.mono st) _)
    fun w684822 => sup_le_sup_right (h.mono w684822) _⟩

theorem w211986 {K : Type} [Field K] {M : w322504.{u} K} {Q : w142571 N → Prop}
    {F : w142571 N → M.F}
    (h : w159699 Q F) (hx : Q x) (hI : x.w892331 I) : (F x).v463997 = 0 := by
  set p := √(w142571.w401833 I x x)
  have hp : p ^ 2 = w142571.w401833 I x x := Real.sq_sqrt (w392374 I x)
  have hc := h I x x hx hx (w443841 hI) p p 0 hp (by rw [← sq, hp]) (by simpa using hp)
  have w451795 : (F x).v008408 = (gaussianReal 0 1).map (p * ·) := by
    refine w560912.w556583 _ fun a => ?_
    have e := hc a a
    rw [inf_idem] at e
    have hs : {z : ℝ × ℝ | a ≤ p * z.1 ∧ a ≤ p * z.1 + 0 * z.2} =
        ((p * ·) ⁻¹' Set.Ici a) ×ˢ Set.univ := by
      ext; simp
    rw [w322504.w230914, e, w585380, hs, measureReal_prod_prod,
      map_measureReal_apply (measurable_const_mul p) measurableSet_Ici]
    simp
  rw [w560912.v463997, w451795, gaussianReal_map_const_mul, integral_id_gaussianReal, mul_zero]

end w357961.v174784.w260951
