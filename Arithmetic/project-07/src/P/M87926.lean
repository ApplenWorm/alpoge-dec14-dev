module
public import P.M29572

@[expose] public section

noncomputable section
namespace w439130.w979832.w569116
open Polynomial

namespace w292549

theorem w925479 {S : Type} [CommRing S] [Algebra ℚ S] (s t : S) :
    (MvPolynomial.aeval ![s, t]).toRingHom.comp (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) =
      eval₂RingHom (algebraMap ℚ S) s := by
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simp
  · simp

end w292549

theorem w428578 : w292549 := by
  intro S _ _ G s t
  have h := Polynomial.hom_eval₂ G (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
    (MvPolynomial.aeval ![s, t]).toRingHom (MvPolynomial.X 1)
  rw [w292549.w925479] at h
  simpa [w987627] using h

end w439130.w979832.w569116
