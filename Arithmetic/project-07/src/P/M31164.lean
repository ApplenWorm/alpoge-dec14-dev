module
public import P.M78959

@[expose] public section

noncomputable section
namespace w439130.w979832.w569116
open Polynomial

namespace w060376

def w383177 {R : Type*} [CommRing R] (a b : R) : R[X][X] ≃+* R[X][X] :=
  (mapEquiv (algEquivAevalXAddC a).toRingEquiv).trans (algEquivAevalXAddC (C b)).toRingEquiv

theorem w092382 {R : Type*} [CommRing R] (a b : R) (G : R[X][X]) :
    w383177 a b G = (G.map (compRingHom (X + C a))).comp (X + C (C b)) := by
  have h : ((algEquivAevalXAddC a).toRingEquiv : R[X] →+* R[X]) = compRingHom (X + C a) := by
    refine RingHom.ext fun p => ?_
    simp [algEquivAevalXAddC_apply, comp_eq_aeval]
  simp [w383177, mapEquiv_apply, h, algEquivAevalXAddC_apply, comp_eq_aeval]

theorem w700279 (a : ℚ) :
    (mapRingHom (algebraMap ℚ ℂ)).comp (compRingHom (X + C a)) =
      (compRingHom (X + C (algebraMap ℚ ℂ a))).comp (mapRingHom (algebraMap ℚ ℂ)) := by
  refine RingHom.ext fun p => ?_
  simp [map_comp]

theorem w353929 (G : ℚ[X][X]) (a b : ℚ) :
    (shift G a b).map (mapRingHom (algebraMap ℚ ℂ)) =
      w383177 (algebraMap ℚ ℂ a) (algebraMap ℚ ℂ b) (G.map (mapRingHom (algebraMap ℚ ℂ))) := by
  rw [w092382, shift, map_comp, map_map, w700279, ← map_map]
  simp

end w060376

open w060376 in
theorem w089241 : w060376 := by
  intro G a b hG
  unfold w480661 at hG ⊢
  rw [w353929]
  exact (MulEquiv.irreducible_iff (w383177 (algebraMap ℚ ℂ a) (algebraMap ℚ ℂ b))).2 hG

end w439130.w979832.w569116
