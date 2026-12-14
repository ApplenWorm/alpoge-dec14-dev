import Mathlib

set_option autoImplicit false
open nonZeroDivisors
namespace w675311.w730561
variable {B K : Type} [CommRing B] [IsDomain B] [IsNoetherianRing B] [Field K] [Algebra B K] [IsFractionRing B K]

theorem v113605 [IsIntegrallyClosed B] (q : K) (h : q ∉ (algebraMap B K).range) : ∃ (P : Ideal B) (π v : B), P.IsPrime ∧ P ≠ ⊥ ∧
    π ∈ P ∧ v ∉ P ∧ (∀ a ∈ P, π ∣ a * v) ∧ ∀ a u, q * algebraMap B K a = algebraMap B K u → a ∈ P := by
  have col : ∀ (c : K) (a : B), a ∈ (⊥ : Submodule B (K ⧸ (1 : Submodule B K))).colon {Submodule.Quotient.mk c} ↔
      ∃ u, algebraMap B K u = c * algebraMap B K a := fun c a => by
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_one, Algebra.smul_def, mul_comm]
  obtain ⟨P, hP, le⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing B
    (Submodule.Quotient.mk q : K ⧸ (1 : Submodule B K)) fun e =>
      h (Submodule.mem_one.1 ((Submodule.Quotient.mk_eq_zero _).1 e))
  obtain ⟨hp, c, hc⟩ := isAssociatedPrime_iff.1 hP
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  have mem : ∀ a, a ∈ P ↔ ∃ u, algebraMap B K u = c * algebraMap B K a := fun a => by rw [hc, col]
  obtain ⟨⟨x, y⟩, hx⟩ := IsLocalization.surj B⁰ c
  have w253539 : y.1 ≠ 0 := nonZeroDivisors.ne_zero y.2
  have w917920 : y.1 ∈ P := (mem _).2 ⟨x, hx.symm⟩
  obtain ⟨π, v, h1, h2, h3⟩ : ∃ π v, π ∈ P ∧ algebraMap B K v = c * algebraMap B K π ∧ v ∉ P := by
    by_contra! z
    have := isIntegral_of_smul_mem_submodule (Submodule.map (Algebra.linearMap B K) P) ((Submodule.ne_bot_iff _).2
      ⟨_, ⟨y, w917920, rfl⟩, (map_ne_zero_iff _ (IsFractionRing.injective B K)).2 w253539⟩)
      (Submodule.FG.map _ (IsNoetherian.noetherian _)) c (by
        rintro _ ⟨a, ha, rfl⟩
        obtain ⟨u, hu⟩ := (mem a).1 ha
        exact ⟨u, z a u ha hu, hu⟩)
    obtain ⟨u, hu⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral this
    exact hp.ne_top ((Ideal.eq_top_iff_one P).2 ((mem 1).2 ⟨u, by rw [map_one, mul_one, hu]⟩))
  refine ⟨P, π, v, hp, (Submodule.ne_bot_iff _).2 ⟨y, w917920, w253539⟩, h1, h3, fun a ha => ?_, fun a u e => le ((col q a).2 ⟨u, e.symm⟩)⟩
  obtain ⟨u, hu⟩ := (mem a).1 ha
  refine ⟨u, IsFractionRing.injective B K ?_⟩
  rw [map_mul, map_mul, h2, hu]
  ring

theorem w630540 (P : Ideal B) [P.IsPrime] (R : Type) [CommRing R] [IsDomain R] [Algebra B R] [IsLocalization.AtPrime R P] {π v : B}
    (h0 : P ≠ ⊥) (h1 : π ∈ P) (h2 : v ∉ P) (h3 : ∀ a ∈ P, π ∣ a * v) : IsDiscreteValuationRing R := by
  have := IsLocalization.AtPrime.isLocalRing R P
  have := IsLocalization.isNoetherianRing P.primeCompl R inferInstance
  refine ((IsDiscreteValuationRing.TFAE R (IsLocalization.AtPrime.not_isField B h0 R)).out 5 1).1
    (show (IsLocalRing.maximalIdeal R).IsPrincipal from ⟨algebraMap B R π, ?_⟩)
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P R]
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun a ha => Ideal.mem_span_singleton.2 ?_)
    ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_map_of_mem _ h1))
  have := map_dvd (algebraMap B R) (h3 a ha)
  rwa [map_mul, (IsLocalization.map_units R (⟨v, h2⟩ : P.primeCompl)).dvd_mul_right] at this

theorem w044104 [IsIntegrallyClosed B] (q : K) (h : ∀ O : ValuationSubring K, IsDiscreteValuationRing O →
    (∀ z, z ∈ O ↔ ∃ u v : B, O.valuation (algebraMap B K v) = 1 ∧ z * algebraMap B K v = algebraMap B K u) → q ∈ O) :
    q ∈ (algebraMap B K).range := by
  by_contra n
  obtain ⟨P, π, v, hp, h0, h1, h2, h3, h4⟩ := v113605 q n
  let R := Localization.subalgebra.ofField K P.primeCompl P.primeCompl_le_nonZeroDivisors
  have d : IsDiscreteValuationRing R := w630540 P R h0 h1 h2 h3
  have : IsFractionRing R K := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization P.primeCompl R K
  let O : ValuationSubring K := ⟨R.toSubring, fun z => (ValuationRing.isInteger_or_isInteger R z).imp
    (fun ⟨a, e⟩ => e ▸ a.2) fun ⟨a, e⟩ => e ▸ a.2⟩
  have ne : ∀ s ∈ P.primeCompl, algebraMap B K s ≠ 0 := fun s hs =>
    (map_ne_zero_iff _ (IsFractionRing.injective B K)).2 (nonZeroDivisors.ne_zero (P.primeCompl_le_nonZeroDivisors hs))
  obtain ⟨u, s, hs, e⟩ : q ∈ R := h O d fun z => ⟨fun ⟨u, s, hs, e⟩ => ⟨u, s, (O.valuation_eq_one_iff ⟨_, R.algebraMap_mem s⟩).1
      (IsLocalization.map_units R (⟨s, hs⟩ : P.primeCompl)), by rw [e, inv_mul_cancel_right₀ (ne s hs)]⟩,
    fun ⟨u, s, hs, e⟩ => (O.valuation_le_one_iff z).1 (by
      have := (O.valuation_le_one_iff _).2 (R.algebraMap_mem u)
      rwa [← e, map_mul, hs, mul_one] at this)⟩
  exact hs (h4 s u (by rw [e, inv_mul_cancel_right₀ (ne s hs)]))

end w675311.w730561
