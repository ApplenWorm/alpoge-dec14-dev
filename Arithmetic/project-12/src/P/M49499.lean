import P.M38354
import P.M85440

noncomputable section

namespace w439130.w242815

open NumberField IsDedekindDomain Height Module w439130.w559789 w439130.w559789.Field w439130.w057554 w439130.w208215

namespace w071960

theorem w265423 {R T : Type} [CommRing R] [CommRing T] (f : R →+* T) (u : Fin 4 → R) :
    f (w016495 u) = w016495 (f ∘ u) := by
  simp only [w016495, w324735, Function.comp_apply, map_sub, map_add, map_mul, map_pow, map_ofNat]

theorem w863605 {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hS : S.Finite) (a : Fin 4 → F) (hF : v359527 S a) : w611714 a ≤ v655071 (· ∈ S) := by
  refine w439130.w559789.Field.w881496.w011796 _ _ hS ?_
  rintro v ⟨i, j, hj, hlt, hgt⟩
  by_contra w573381
  rcases hF v w573381 j hj i with h | h
  · rw [h] at hlt; exact lt_irrefl _ hlt
  · exact absurd h (not_le.2 hgt)

end w071960

theorem w071960 : w603119 := by
  intro hT hO F _ _ S hS a hP hF
  rcases hT F a hP with h | h
  · left
    obtain ⟨j, hj⟩ := hO _ _ h
    refine ⟨j, ?_⟩
    have e : w016495 ((fun i => algebraMap F (AlgebraicClosure F) (a i)) ∘ v137121 j) =
        algebraMap F (AlgebraicClosure F) (w016495 (a ∘ v137121 j)) := by
      rw [w071960.w265423]; rfl
    rw [e] at hj
    exact (map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).1 hj
  · right
    have hw := w071960.w863605 S hS a hF
    have h0 : (0 : ℝ) ≤ (ack 13 28 : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hw h0]

end w439130.w242815
