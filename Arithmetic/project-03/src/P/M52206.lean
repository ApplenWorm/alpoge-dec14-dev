import P.M36279
import P.M14877
import P.M57189
import P.M92348

noncomputable section
namespace w439130.w611278.w561494
open Dual w217432

theorem w361302 : w898502 := by
  intro K _ W _
  haveI : (W.baseChange w340002).IsElliptic :=
    inferInstanceAs (WeierstrassCurve.map W (algebraMap K w340002)).IsElliptic
  obtain ⟨hprime, w307406, hsmooth, w098009⟩ := w239535 (W.baseChange w340002)
  obtain ⟨A, c, θ, -, hθ, hA⟩ := (w812402.w312536 hprime w307406 hsmooth).v960740
    (w501278 (W.baseChange w340002) (fun P => P.point.out) fun P => (Quotient.out_eq P.point).symm)
  exact ⟨A, c, θ, w812402.w194873 A θ w098009,
    fun R _ e y hy => (hA R e y hy).trans (w812402.w256399 hprime w307406 hsmooth e y),
    fun P => ⟨(θ P).point.out, hθ P, (Quotient.out_eq _).symm⟩⟩

end w439130.w611278.w561494
