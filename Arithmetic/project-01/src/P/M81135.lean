module
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian
public import Mathlib.FieldTheory.IsAlgClosed.Classification

@[expose] public section

namespace w729997

open Cardinal

private theorem w407841 {A B : Type*} [CommRing A] [IsDomain A]
    [CommRing B] [IsNoetherianRing B] [Algebra A B] (good : Ideal B → Prop)
    (h : ∀ q : Ideal B, q.IsPrime → q.comap (algebraMap A B) = ⊥ →
      ∃ b ∉ q, ∀ q' : Ideal B, q'.IsPrime → q ≤ q' → b ∉ q' → good q') (I : Ideal B) :
    ∃ a : A, a ≠ 0 ∧ ∀ q : Ideal B, q.IsPrime → I ≤ q → algebraMap A B a ∉ q → good q := by
  classical
  induction I using WellFoundedGT.induction with
  | _ I ih =>
  have lt_sup : ∀ x ∉ I, I < I ⊔ Ideal.span {x} := fun x hx =>
    SetLike.lt_iff_le_and_exists.mpr
      ⟨le_sup_left, x, Ideal.mem_sup_right (Ideal.mem_span_singleton_self x), hx⟩
  have sup_le' : ∀ {q : Ideal B} {x : B}, I ≤ q → x ∈ q → I ⊔ Ideal.span {x} ≤ q :=
    fun hIq hxq => sup_le hIq ((Ideal.span_singleton_le_iff_mem _).mpr hxq)
  by_cases htop : I = ⊤
  · exact ⟨1, one_ne_zero, fun q hq hIq _ => (hq.ne_top (top_le_iff.mp (htop ▸ hIq))).elim⟩
  by_cases hI : I.IsPrime
  · by_cases hc : I.comap (algebraMap A B) = ⊥
    · obtain ⟨b, hb, w926297⟩ := h I hI hc
      obtain ⟨a, ha, hqa⟩ := ih _ (lt_sup b hb)
      refine ⟨a, ha, fun q hq hIq haq => ?_⟩
      by_cases hbq : b ∈ q
      · exact hqa q hq (sup_le' hIq hbq) haq
      · exact w926297 q hq hIq hbq
    · obtain ⟨a, haI, ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc
      exact ⟨a, ha, fun q _ hIq haq => (haq (hIq haI)).elim⟩
  · obtain ⟨x, y, hxy, hx, hy⟩ : ∃ x y, x * y ∈ I ∧ x ∉ I ∧ y ∉ I := by
      by_contra hcon
      push Not at hcon
      exact hI ((Ideal.isPrime_iff).mpr ⟨htop, fun {x y} hxy => by
        by_cases hx : x ∈ I
        · exact Or.inl hx
        · exact Or.inr (hcon x y hxy hx)⟩)
    obtain ⟨a₁, ha₁, hq₁⟩ := ih _ (lt_sup x hx)
    obtain ⟨a₂, ha₂, hq₂⟩ := ih _ (lt_sup y hy)
    refine ⟨a₁ * a₂, mul_ne_zero ha₁ ha₂, fun q hq hIq haq => ?_⟩
    rw [map_mul] at haq
    rcases hq.mem_or_mem (hIq hxy) with hxq | w415551
    · exact hq₁ q hq (sup_le' hIq hxq) fun h => haq (q.mul_mem_right _ h)
    · exact hq₂ q hq (sup_le' hIq w415551) fun h => haq (q.mul_mem_left _ h)

theorem w555946 {A B : Type*} [CommRing A] [IsDomain A] [CommRing B]
    [IsNoetherianRing B] [Algebra A B] (good : Ideal B → Prop)
    (h : ∀ q : Ideal B, q.IsPrime → q.comap (algebraMap A B) = ⊥ →
      ∃ b ∉ q, ∀ q' : Ideal B, q'.IsPrime → q ≤ q' → b ∉ q' → good q') :
    ∃ a : A, a ≠ 0 ∧ ∀ q : Ideal B, q.IsPrime → algebraMap A B a ∉ q → good q := by
  obtain ⟨a, ha, hq⟩ := w407841 good h ⊥
  exact ⟨a, ha, fun q hq' hqa => hq q hq' bot_le hqa⟩

private theorem w256824 {S D M : Type*} [CommRing S] [CommRing D] [IsDomain D]
    [CommRing M] [Algebra S D] [Algebra S M] [Algebra.IsAlgebraic S D] (ψ : D →ₐ[S] M)
    (hS : Function.Injective (algebraMap S M)) : Function.Injective ψ := by
  rw [injective_iff_map_eq_zero]
  intro d hd
  by_contra w579870
  obtain ⟨r, hr, c, hc⟩ :=
    (Algebra.IsAlgebraic.isAlgebraic (R := S) d).exists_nonzero_dvd
      (mem_nonZeroDivisors_of_ne_zero w579870)
  apply hr
  apply hS
  rw [map_zero, ← ψ.commutes, hc, map_mul, hd, zero_mul]

theorem w770596 {A B : Type*} (Ω : Type*) [CommRing A] [CommRing B] [Countable B]
    [Algebra A B] [Field Ω] [IsAlgClosed Ω] [Uncountable Ω] [Algebra A Ω] [FaithfulSMul A Ω]
    (q : Ideal B) [q.IsPrime] (hq : q.comap (algebraMap A B) = ⊥) :
    ∃ φ : B →ₐ[A] Ω, RingHom.ker φ = q := by
  classical
  have hAD : Function.Injective (algebraMap A (B ⧸ q)) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    rw [IsScalarTower.algebraMap_apply A B (B ⧸ q), Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem] at ha
    have ha' : a ∈ q.comap (algebraMap A B) := ha
    rwa [hq, Ideal.mem_bot] at ha'
  have w571670 : Function.Injective (algebraMap A Ω) := FaithfulSMul.algebraMap_injective A Ω
  have : IsDomain A := w571670.isDomain _
  have : Countable (B ⧸ q) := Ideal.Quotient.mk_surjective.countable
  have : Countable A := hAD.countable
  have : FaithfulSMul A (B ⧸ q) := (faithfulSMul_iff_algebraMap_injective A _).mpr hAD
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis A (B ⧸ q)
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis A Ω
  have w714837 := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt _ ht
    (Cardinal.mk_le_aleph0 (α := A)) (Cardinal.aleph0_lt_mk_iff.mpr inferInstance)
  have : Infinite t := by
    rw [Cardinal.infinite_iff]
    have : ℵ₀ < #t := by
      simp only [Cardinal.lift_id] at w714837
      rw [← w714837]
      exact Cardinal.aleph0_lt_mk_iff.mpr inferInstance
    exact this.le
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat s
  let e : s → t := fun x => Infinite.natEmbedding t (f x)
  have he : Function.Injective e := (Infinite.natEmbedding t).injective.comp hf
  have w573381 : AlgebraicIndependent A (((↑) : t → Ω) ∘ e) := ht.1.comp e he
  let S := Algebra.adjoin A (Set.range ((↑) : s → B ⧸ q))
  let φ₀ : S →ₐ[A] Ω := (MvPolynomial.aeval (((↑) : t → Ω) ∘ e)).comp
    hs.1.aevalEquiv.symm.toAlgHom
  have hφ₀ : Function.Injective φ₀ :=
    (algebraicIndependent_iff_injective_aeval.mp w573381).comp hs.1.aevalEquiv.symm.injective
  let : Algebra S Ω := φ₀.toRingHom.toAlgebra
  have : Module.IsTorsionFree S Ω := Module.isTorsionFree_iff_algebraMap_injective.mpr hφ₀
  have : Algebra.IsAlgebraic S (B ⧸ q) := hs.isAlgebraic
  let ψ : (B ⧸ q) →ₐ[S] Ω := IsAlgClosed.lift
  have hψ : Function.Injective ψ := w256824 ψ hφ₀
  let w132914 : (B ⧸ q) →ₐ[A] Ω :=
    { ψ.toRingHom with
      commutes' := fun a => by
        change ψ (algebraMap A (B ⧸ q) a) = _
        rw [IsScalarTower.algebraMap_apply A S (B ⧸ q), ψ.commutes]
        exact φ₀.commutes a }
  refine ⟨w132914.comp (Ideal.Quotient.mkₐ A q), ?_⟩
  ext x
  rw [RingHom.mem_ker, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
  change ψ (Ideal.Quotient.mk q x) = 0 ↔ x ∈ q
  rw [map_eq_zero_iff ψ hψ, Ideal.Quotient.eq_zero_iff_mem]

end w729997
