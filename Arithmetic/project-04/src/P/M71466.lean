import P.M74285

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w357961.w080701.w849039 w903466

theorem w856468 : w092033 := by
  intro p _ _ W _ n j k l η Δ D L c E Z y h hj hc hE hi hy α s
  have hc' : Function.Injective fun i => ((c i : ℤ) : AlgebraicClosure (ZMod p)) := fun i i' e =>
    hc ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (by simpa using e))
  have w745764 : w369767 (v040221 p j ∘ E) := hE.comp (w884073 hj)
  have hi' : Indep (v040221 p j ∘ E) Z := hi.mono (fun _ _ e => congrArg (v040221 p j) e) fun _ _ e => e
  obtain ⟨B, hB, hZ'⟩ := w745764.w503276 hi'
  have hG := L.good j
  have w228972 : w762319 (w688233 D η l j) := w309439 fun _ => (w485894.const 1).v121055 (w856684 (p := p) η l).1
  obtain ⟨w224517, w252960, on, -⟩ := v387518 ⟨hG.w228972.w252960 _ w745764, (hG.w228972.eqv.v062926 w745764).on hB.ge⟩
    ⟨w228972.w252960 _ w745764, (w228972.eqv.v062926 w745764).on hB.ge⟩ ((hG.v774571 h w745764).1.trans hB.top.symm)
  have keep := w811068 p hc' w224517 (fun v => (w838467 w224517 ⟨hG.w228972.w252960 _ w745764, (hG.w228972.eqv.v062926 w745764).on hB.ge⟩
    ⟨w252960, on⟩ ((hy v).v187697 hZ')).1) α s
  simp only [w583508.up, w661912 (α • _), w661912 (((k : ℝ≥0) * α) • _)]
  exact keep

end w439130.E.w999802
