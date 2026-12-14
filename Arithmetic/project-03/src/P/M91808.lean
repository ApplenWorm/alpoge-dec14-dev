module
public import P.M53251

@[expose] public section

noncomputable section
namespace w439130.v447140.w851393
open w357961 w357961.w560388.w846893 MvPolynomial

theorem w285320 : w362078 := by
  intro p _ a b x f
  have hz : ∀ i : Fin 2, (w664217 p (w646443 p) x i).coeff 0 = (x i : w646443 p) := fun i =>
    map_intCast (WittVector.constantCoeff (p := p) (R := w646443 p)) (x i)
  simp only [w271110, v602423, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, lo, ev, aeval_rename]
  rw [show (fun i => (x i : w646443 p)) = fun i => (w664217 p (w646443 p) x (w321856 i 0).1.1).coeff (w321856 i 0).1.2 from
    funext fun i => (hz i).symm]
  rfl

end w439130.v447140.w851393
