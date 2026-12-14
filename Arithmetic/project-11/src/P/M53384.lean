import P.M39105

noncomputable section
namespace w403962.w578840
open w439130 w439130.w845435
open NumberField Polynomial IntermediateField Module WithZero w439130.D

variable {R : Type} [CommRing R]

def w458789 (g A : R[X][X]) (hg : g.Monic) : R[X][X] :=
  (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hg).basis (AdjoinRoot.mk g A)).charpoly

theorem w509529 (g A : R[X][X]) (hg : g.Monic) : (w458789 g A hg).Monic := by
  exact Matrix.charpoly_monic _

theorem w389784 [Nontrivial R] (g A : R[X][X]) (hg : g.Monic) :
    (w458789 g A hg).natDegree = g.natDegree := by
  rw [w458789, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  rfl

theorem w718270 {S : Type} [CommRing S] (g A : R[X][X]) (hg : g.Monic)
    (ψ : R →+* S) (t y : S) (hy : g.eval₂ (eval₂RingHom ψ t) y = 0) :
    (w458789 g A hg).eval₂ (eval₂RingHom ψ t) (A.eval₂ (eval₂RingHom ψ t) y) = 0 := by
  set φ : AdjoinRoot g →+* S := AdjoinRoot.lift (eval₂RingHom ψ t) y hy
  have hφ : φ.comp (algebraMap R[X] (AdjoinRoot g)) = eval₂RingHom ψ t :=
    AdjoinRoot.lift_comp_of hy
  have w579418 : aeval (AdjoinRoot.mk g A) (w458789 g A hg) = 0 := by
    apply (injective_iff_map_eq_zero
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hg).basis)).mp
      (Algebra.leftMulMatrix_injective _)
    rw [← Polynomial.aeval_algHom_apply, w458789, Matrix.aeval_self_charpoly]
  have h := congrArg φ w579418
  rw [aeval_def, Polynomial.hom_eval₂, hφ, map_zero] at h
  simpa [φ, AdjoinRoot.lift_mk] using h

end w403962.w578840
