import P.M46131
import P.M86607
import P.M79009
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w141886
open w380013
theorem w021945 (el : w760503) (w603763 : w300258) (w : w460388) : w193745 := fun _ => ⟨1, one_pos, fun p e _ _ r m U V π h d n z hz => by
  obtain ⟨⟨-, _, m'⟩, pa, -, l, -, ac, -⟩ := w.2 p e
  have k : RingHom.ker (IsLocalRing.residue e.W) = w584435 p e.W := IsLocalRing.ker_residue.trans
    (m'.trans (congrArg (fun a => Ideal.span {a}) (Subtype.ext (e.hϖ.trans (map_natCast e.W.subtype p).symm))))
  have hp := e.v.hp.1
  have c : π.comp (MvPolynomial.eval₂Hom U.j U.t) = MvPolynomial.eval₂Hom V.j V.t := by
    rw [MvPolynomial.comp_eval₂Hom, h.1, funext h.2]
  have w951878 : w377851 p (π.comp (MvPolynomial.eval₂Hom U.j U.t)) := c ▸ V.w368920
  obtain ⟨f, F, f1, f2, w207706⟩ := w269913 IsLocalRing.residue_surjective k pa.2 (w603763 p 1 e.W _ hp pa l).2.2.1.2 U.w368920 w951878 (w384715 el hp U.pad U.w368920)
    (w384715 el hp V.pad) d (fun t => bot_ne_top (Ideal.jacobson_eq_top_iff.1 (top_le_iff.1
      (t.ge.trans (@IsAdicComplete.le_jacobson_bot _ _ _ V.pad.2))))) (z := z)
    (fun c => (congrArg z (MvPolynomial.eval₂Hom_C ..)).trans (RingHom.congr_fun hz c)) r.w318654.1.2 r.w318654.2.2.1 r.ι r.w318654.2.2.2
  exact ⟨f, F, RingHom.ext fun c => (congrArg f (MvPolynomial.eval₂Hom_C ..)).symm.trans (f1 c), f2, w207706⟩⟩
end w581521.w556393.w141886
