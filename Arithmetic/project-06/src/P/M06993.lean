module
public import P.M21334

@[expose] public section

noncomputable section
namespace w439130.w000119.v692232
open w357961 w357961.w560388.w846893 MvPolynomial

namespace w501476

theorem w660550 {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {σ : Type} {S : Type} [CommRing S] [Algebra K S]
    (φ : MvPolynomial σ K →ₐ[K] S) (θ : WittVector p K) :
    WittVector.map (φ : MvPolynomial σ K →+* S) (WittVector.map (C : K →+* MvPolynomial σ K) θ) =
      WittVector.map (algebraMap K S) θ := by
  ext n
  simp only [WittVector.map_coeff, RingHom.coe_coe]
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]

end w501476

theorem w578031 : w501476 := by
  intro p _ K _ m S _ _ φ θ e
  funext i
  fin_cases i
  · simp [w699512, w694062, w548559.v089970, w548559.w220534, Matrix.mulVec, dotProduct, w300491.map, Fin.sum_univ_two]
  · simp [w699512, w694062, w548559.v089970, w548559.w220534, Matrix.mulVec, dotProduct, w300491.map, Fin.sum_univ_two,
      w501476.w660550]
    ring

end w439130.w000119.v692232
