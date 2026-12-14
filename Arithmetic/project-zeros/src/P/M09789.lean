module
public import P.M59972

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace w883580.Field.w865716.w677497

variable {L : Type} [Field L] [NumberField L]

theorem w648498 (q₀ : Nat.Primes) (𝔮 : Ideal (𝓞 L)) (w857772 : 𝔮.IsPrime) (hq : ((q₀ : ℕ) : 𝓞 L) ∈ 𝔮) :
    ∃ π : 𝓞 L, π ∈ 𝔮 ∧ π ∉ 𝔮 ^ 2 ∧
      ∀ 𝔯 : Ideal (𝓞 L), 𝔯.IsPrime → ((q₀ : ℕ) : 𝓞 L) ∈ 𝔯 → 𝔯 ≠ 𝔮 → π ∉ 𝔯 := by
  classical
  have w190203 : ((q₀ : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.2 q₀.2.ne_zero
  have hI0 : Ideal.span {((q₀ : ℕ) : 𝓞 L)} ≠ ⊥ := by
    rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hmem : ∀ 𝔯 : Ideal (𝓞 L), 𝔯.IsPrime → ((q₀ : ℕ) : 𝓞 L) ∈ 𝔯 →
      𝔯 ∈ (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {((q₀ : ℕ) : 𝓞 L)})).toFinset := by
    intro 𝔯 w053715 hr
    exact Multiset.mem_toFinset.2
      ((Ideal.mem_normalizedFactors_iff hI0).2 ⟨w053715, (Ideal.span_singleton_le_iff_mem _).2 hr⟩)
  have w873246 : 𝔮 ≠ ⊥ := by
    rintro rfl
    exact w190203 ((Submodule.mem_bot _).1 hq)
  obtain ⟨π₀, hπ₀, w153944⟩ := SetLike.exists_of_lt (Ideal.pow_lt_self 𝔮 w873246 w857772.ne_top 2 le_rfl)
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal
    (s := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {((q₀ : ℕ) : 𝓞 L)})).toFinset) id
    (fun 𝔯 => if 𝔯 = 𝔮 then 2 else 1)
    (fun 𝔯 w053715 => UniqueFactorizationMonoid.prime_of_normalized_factor 𝔯 (Multiset.mem_toFinset.1 w053715))
    (fun _ _ _ _ hij => hij)
    (fun 𝔯 => if (𝔯 : Ideal (𝓞 L)) = 𝔮 then π₀ else 1)
  have w830757 : y - π₀ ∈ 𝔮 ^ 2 := by simpa using hy 𝔮 (hmem 𝔮 w857772 hq)
  refine ⟨y, ?_, ?_, ?_⟩
  · have h1 : y - π₀ ∈ 𝔮 := Ideal.pow_le_self two_ne_zero w830757
    simpa using 𝔮.add_mem h1 hπ₀
  · intro hy2
    exact w153944 (by simpa using (𝔮 ^ 2).sub_mem hy2 w830757)
  · intro 𝔯 w053715 hr w713276 w554918
    have h1 : y - 1 ∈ 𝔯 := by simpa [w713276] using hy 𝔯 (hmem 𝔯 w053715 hr)
    have h2 : (1 : 𝓞 L) ∈ 𝔯 := by simpa using 𝔯.sub_mem w554918 h1
    exact w053715.ne_top ((Ideal.eq_top_iff_one _).2 h2)

end w883580.Field.w865716.w677497
