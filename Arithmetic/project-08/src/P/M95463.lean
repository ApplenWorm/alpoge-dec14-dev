import P.M79571
import P.M92739
import P.M10527

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace w439130.w705092.Field

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ} (D : v760493 F K g)

theorem v760493.v844292 (f : K) :
    IsIntegral (Algebra.adjoin D.O {D.φ.1}) f ↔ f ∈ D.V ∧ IsIntegral (Algebra.adjoin F {D.φ.1}) f := by
  have le : Algebra.adjoin D.O {D.φ.1} ≤ (Algebra.adjoin F {D.φ.1}).restrictScalars D.O :=
    Algebra.adjoin_le Algebra.subset_adjoin
  refine ⟨fun h => ⟨D.w916673 h, h.map_of_comp_eq
    ((Algebra.adjoin D.O {D.φ.1}).val.toRingHom.codRestrict (Algebra.adjoin F {D.φ.1}) fun x => le x.2)
    (RingHom.id K) (RingHom.ext fun _ => rfl)⟩, fun ⟨hV, h⟩ => ?_⟩
  have := D.w580842.2
  obtain ⟨p, hp, -, hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (f := algebraMap (Algebra.adjoin D.O {D.φ.1}) K) (p := (minpoly F⟮D.φ.1⟯ f).map (algebraMap _ K))
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, D.v384259
      (w728531 D.w580842.1 h i) (D.w547708 hV i)⟩,
        by rw [Polynomial.coeff_map]; rfl⟩)
    ((minpoly.monic (Algebra.IsIntegral.isIntegral f)).map _)
  exact ⟨p, hm, by rw [← Polynomial.eval_map, hp, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]⟩

theorem v760493.w621416 :
    Module.Finite (Algebra.adjoin D.O {D.φ.1}) (integralClosure (Algebra.adjoin D.O {D.φ.1}) K) :=
  have := D.w580842.2
  have := w857624 fun a => (D.mem a).1
  have := w549777 fun a => (D.mem a).1
  w065794 D.w580842.1 D.O

theorem w246480 : v703907 := by
  intro F K _ _ _ _ g D
  obtain ⟨τ, hτ, -⟩ := D.w280025
  refine ⟨w458470 (fun a => (D.mem a).1) τ hτ, D.w281753, D.v733743, ?_⟩
  rintro ψ (rfl | rfl)
  exacts [⟨D.w621416, D.v844292⟩, ⟨D.swap.w621416, D.swap.v844292⟩]

end w439130.w705092.Field
