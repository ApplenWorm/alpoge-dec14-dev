import P.M21329
import P.M62924

noncomputable section
namespace w439130.V.w121505
open AlgebraicGeometry w439130.v875870 w439130.V.w052580

namespace w345948
variable {k : Type} [Field k] {V : w667230 k} {F : Type} [Field F] [Algebra k F]

def w492601 (P : V.v294081 F) : w461946 P.pt →+* F :=
  P.eval.comp (RingEquiv.ofLeftInverse
    (Function.leftInverse_invFun (w860346 P.pt))).symm.toRingHom

theorem w529190 (P : V.v294081 F) (a : V.X.presheaf.stalk P.pt)
    (h : algebraMap _ V.K a ∈ w461946 P.pt) : w492601 P ⟨_, h⟩ = P.eval a := by
  change P.eval (Function.invFun _ (algebraMap _ V.K a)) = P.eval a
  rw [Function.leftInverse_invFun (w860346 P.pt) a]

def w707737 (P : V.v294081 F) : w439130.V.v294081 V.K F := ⟨w461946 P.pt, w492601 P⟩

theorem w662731 (P : V.v294081 F) : (w707737 P).val = P.v080867 := by
  funext y
  rw [w439130.V.v294081.val]
  split_ifs with hy
  · obtain ⟨a, rfl⟩ := hy
    rw [w667230.v294081.w118507]
    exact w529190 P a _
  · exact (Function.extend_apply' (g := P.eval) (e' := (0 : V.K → F)) _ hy).symm

theorem w948328 (P : V.v294081 F) : w214750.v547350 (w707737 P) := by
  intro f _ hf
  rw [w662731] at hf
  exact (P.w603097.1 hf).2.2

theorem w054572 (x : V.X) : Subfield.closure (w461946 x : Set V.K) = ⊤ := by
  refine eq_top_iff.2 fun f _ => ?_
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := V.X.presheaf.stalk x) f
  exact Subfield.div_mem _ (Subfield.subset_closure ⟨a, rfl⟩) (Subfield.subset_closure ⟨b, rfl⟩)

end w345948

theorem w365576 : w345948 := by
  intro k _ _ V F _ _ P
  exact ⟨w345948.w707737 P, w345948.w662731 P, fun _ => Iff.rfl,
    w345948.w948328 P, w345948.w054572 P.pt⟩

end w439130.V.w121505
