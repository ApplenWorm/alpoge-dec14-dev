import P.M18148
import P.M88068

set_option autoImplicit false
namespace w675311
open MvPolynomial w675025
theorem w877050 : v119115 → w005902 → w206093 := by
  intro _ u N n d E R J _ _ _ _ _ G l S x D hd p Ω R' _ _ _ φ j w281695 ⟨h1, h2, h3⟩
  let _ := φ.toAlgebra
  let _ := ((algebraMap Ω R').comp φ).toAlgebra
  have : IsScalarTower E Ω R' := .of_algebraMap_eq fun _ => rfl
  have : CharZero Ω := charZero_of_injective_ringHom φ.injective
  let j' : R →ₐ[E] R' := ⟨j, h1⟩
  have ld := (u.w401430.1 E Ω R' R j' p.frame.fg w281695 ⟨h2, h3⟩).2.1
  have t := top j' p.top h2
  have x1 : (j ∘ x) l = 1 := (congrArg j p.one).trans (map_one j)
  obtain ⟨D', w357546, -⟩ := (u.w676138 Ω R' (t ▸ IntermediateField.fg_adjoin_of_finite (Set.finite_range _) :) (Fin n) _ (v469795 j' ld p.frame.tb h3)).1
  refine ⟨D', ⟨Function.ne_iff.2 ⟨l, x1.trans_ne one_ne_zero⟩, fun f k hf => ⟨fun s => ?_, fun z => v105279 j' ld x f z (v609327 (gen (w910061 φ G))) fun g sub q l' => ?_⟩⟩, x1, t, w357546⟩
  · obtain ⟨e, he⟩ := s l
    have z : aeval (j ∘ x) (X l ^ e * f) = 0 := (Ideal.span_le (I := RingHom.ker (aeval (j ∘ x) : v288669 N Ω →ₐ[Ω] R'))).2 (Set.range_subset_iff.2 fun i =>
      (ev j' x (G i)).trans ((congrArg j' ((p.w630204.2 _ d (hd i)).1 fun _ => ⟨0, Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)⟩)).trans (map_zero _))) he
    rwa [map_mul, map_pow, aeval_X, x1, one_pow, one_mul] at z
  · obtain ⟨e, he⟩ := (p.w630204.2 g k fun α m => hf (mem_support_iff.1 (sub (mem_support_iff.2 m)))).2 q l'
    have m : map φ (X l' ^ e * g) ∈ gen (w910061 φ G) := (Ideal.span_le (I := (gen (w910061 φ G)).comap (map φ))).2
      (Set.range_subset_iff.2 fun i => Ideal.subset_span ⟨i, rfl⟩) he
    rw [map_mul, map_pow, map_X] at m
    exact ⟨e, m⟩
end w675311
