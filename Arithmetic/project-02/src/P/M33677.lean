import P.M06805

noncomputable section

namespace w439130.w705092.Field

theorem v883496 {R L M : Type} [CommRing R] [Field L] [Field M] (ρ : R →+* L) [IsDedekindDomain ρ.range]
    (w762077 : ∀ y : L, ∃ a b, ρ b ≠ 0 ∧ y = ρ a / ρ b) (E : R →+* M) (w441061 : ∀ f, ρ f = 0 → E f = 0) (s : R)
    (hs : E s ≠ 0) (hs' : ∀ r, E s * E r ≠ 1) : ∃ j : L →+* M, ∀ f, j (ρ f) = E f := by
  obtain ⟨E', w745764⟩ : ∃ E' : ρ.range →+* M, ∀ f, E' (ρ.rangeRestrict f) = E f :=
    ⟨ρ.rangeRestrict.liftOfSurjective ρ.rangeRestrict_surjective ⟨E, fun f hf => w441061 f (congrArg Subtype.val hf)⟩,
      fun f => RingHom.liftOfRightInverse_comp_apply _ _ _ _ f⟩
  have hinj : Function.Injective E' := (RingHom.injective_iff_ker_eq_bot _).2 <| not_not.1 fun h => by
    obtain ⟨y, i, hi, e⟩ := ((RingHom.ker_isPrime E').isMaximal h).exists_inv
      (show ρ.rangeRestrict s ∉ _ from fun h => hs ((w745764 s).symm.trans h))
    obtain ⟨r, rfl⟩ := ρ.rangeRestrict_surjective y
    exact hs' r (by simpa [w745764, RingHom.mem_ker.1 hi, mul_comm] using congrArg E' e)
  have := IsFractionRing.of_field ρ.range L fun y =>
    let ⟨a, b, _, e⟩ := w762077 y; ⟨ρ.rangeRestrict a, ρ.rangeRestrict b, e⟩
  exact ⟨IsFractionRing.lift hinj, fun f => (IsFractionRing.lift_algebraMap hinj (ρ.rangeRestrict f)).trans (w745764 f)⟩

end w439130.w705092.Field
