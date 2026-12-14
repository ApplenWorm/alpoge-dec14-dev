module

public import P.M11189

public section

namespace w439130.w611278.v276569

open IsLocalRing

private theorem w070029 (A : Type) [CommRing A] [IsDomain A]
    [IsLocalRing A] [IsNoetherianRing A] [IsIntegrallyClosed A] {a b : A}
    (ha₁ : a ∈ maximalIdeal A) (ha₂ : a ≠ 0) (hb₂ : b ∉ Ideal.span {a})
    (w877967 : ∀ m ∈ maximalIdeal A, ∃ k : A, k * a = b * m) : (maximalIdeal A).IsPrincipal := by
  have w207071 : b ≠ 0 := by rintro rfl; exact hb₂ (zero_mem _)
  let K := FractionRing A
  let x : K := algebraMap A K b / algebraMap A K a
  let M := Submodule.map (Algebra.linearMap A K) (maximalIdeal A)
  have ha₃ : algebraMap A K a ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr ha₂
  by_cases hx : ∀ y ∈ M, x * y ∈ M
  · have hM : M ≠ ⊥ := by
      rw [Submodule.ne_bot_iff]
      exact ⟨_, ⟨a, ha₁, rfl⟩, (IsFractionRing.to_map_eq_zero_iff (K := K)).not.mpr ha₂⟩
    have := isIntegral_of_smul_mem_submodule M hM ((IsNoetherian.noetherian _).map _) x hx
    obtain ⟨y, e⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral this
    refine (hb₂ (Ideal.mem_span_singleton'.mpr ⟨y, ?_⟩)).elim
    apply IsFractionRing.injective A K
    rw [map_mul, e, div_mul_cancel₀ _ ha₃]
  have htop : (M.map (DistribSMul.toLinearMap A K x)).comap (Algebra.linearMap A K) = ⊤ := by
    contrapose! hx with h
    rintro m' ⟨m, hm, rfl : algebraMap A K m = m'⟩
    obtain ⟨k, hk⟩ := w877967 m hm
    have hk' : x * algebraMap A K m = algebraMap A K k := by
      rw [← mul_div_right_comm, ← map_mul, ← hk, map_mul, mul_div_cancel_right₀ _ ha₃]
    exact ⟨k, le_maximalIdeal h ⟨_, ⟨_, hm, rfl⟩, hk'⟩, hk'.symm⟩
  obtain ⟨y, hy₁, hy₂⟩ : ∃ y ∈ maximalIdeal A, b * y = a := by
    rw [Ideal.eq_top_iff_one, Submodule.mem_comap] at htop
    obtain ⟨_, ⟨y, hy, rfl⟩, hy' : x * algebraMap A K y = algebraMap A K 1⟩ := htop
    rw [map_one, ← mul_div_right_comm, div_eq_one_iff_eq ha₃, ← map_mul] at hy'
    exact ⟨y, hy, IsFractionRing.injective A K hy'⟩
  refine ⟨⟨y, le_antisymm (fun m hm ↦ ?_) ?_⟩⟩
  · obtain ⟨k, hk⟩ := w877967 m hm
    rw [← hy₂, mul_comm, mul_assoc] at hk
    rw [← mul_left_cancel₀ w207071 hk, mul_comm]
    exact Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩
  · rwa [Submodule.span_le, Set.singleton_subset_iff]

theorem w973573 : w299601 := by
  intro A _ _ _ _ _ a ha h
  obtain ⟨-, x, hx⟩ := isAssociatedPrime_iff.mp (AssociatedPrimes.mem_iff.mp h)
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hmem : ∀ r, r ∈ maximalIdeal A ↔ ∃ k, k * a = b * r := fun r ↦ by
    rw [hx, Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def,
      Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton', mul_comm r b]
  refine w070029 A ((hmem a).mpr ⟨b, rfl⟩) ha
    (fun hb ↦ ?_) fun m hm ↦ (hmem m).mp hm
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton'.mp hb
  exact (maximalIdeal.isMaximal A).ne_top
    (Ideal.eq_top_of_isUnit_mem _ ((hmem 1).mpr ⟨k, by rw [hk, mul_one]⟩) isUnit_one)

end w439130.w611278.v276569
