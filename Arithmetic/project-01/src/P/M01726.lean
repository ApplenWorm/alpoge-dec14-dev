module
public import P.M53790
import P.M99598

@[expose] public section

noncomputable section
namespace w439130.w611278.w808686
open MvPolynomial w439130.V.w618655 w439130.w364882 w439130.v587466 Fintype
open scoped Nat

variable {g M : ℕ}
theorem w393987 {f : Frame g M} (hf : w725268 M f ≠ 0) :
    AlgebraicIndependent ℚ fun i => w131093 (g := g) M (f i) := by
  classical
  have w083319 : w439130.w056416.w999892.v882934 (fun s => w252331 (g := g) M (f s)) ≠ 0 := by
    intro h0
    apply hf
    rw [w725268, w637918, h0, mul_zero, smul_zero]
  have hconv : Convex ℝ (w144373 g : Set (w594081 g → ℂ)) :=
    fun x hx y hy a b ha hb hab => w947913 hx hy ha hb hab
  have hq : AlgebraicIndependent ℚ fun s => w252331 (g := g) M (f s) :=
    (w439130.w056416.w999892.w924973 hconv.isPreconnected w083319).restrictScalars
      (K := ℂ) (algebraMap ℚ ℂ).injective
  exact hq.map' (f := IsScalarTower.toAlgHom ℚ (w034115 g) (w951984 g))
    (IsFractionRing.injective (w034115 g) (w951984 g))

end w439130.w611278.w808686
