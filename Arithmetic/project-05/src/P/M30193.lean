import P.M38134

noncomputable section
namespace w387988.w430892
namespace w178517
open NumberField w403962.v227629 w257916

theorem v184600 (K : Type) [Field K] [NumberField K] (p : ℕ) :
    Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) = p ^ Module.finrank ℚ K := by
  rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 K)) p, Algebra.norm_algebraMap,
    RingOfIntegers.rank]
  simp

theorem w505584 {K : Type} [Field K] [NumberField K] {p : ℕ} {P : Ideal (𝓞 K)}
    (h : (p : 𝓞 K) ∈ P) : Ideal.absNorm P ∣ p ^ Module.finrank ℚ K := by
  rw [← v184600 K p]
  exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem P).2 h)

variable {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [CharZero E]

theorem w334269 (F : Type) [Field F] [NumberField F] [Algebra F E] [IsAlgClosure F E]
    (e : E →+* PadicAlgCl p) : ∃ (σ : E ≃ₐ[F] E) (q : ℕ), 2 ≤ q ∧ q ≤ p ^ Module.finrank ℚ F ∧
      ∀ a, ‖e a‖ ≤ 1 → ‖e (σ a - a ^ q)‖ < 1 := by
  classical
  have : IsGalois F E := IsAlgClosure.isGalois F E
  have := w370557 (E := E) F
  let _ : TopologicalSpace (𝓞 E) := ⊥
  have : DiscreteTopology (𝓞 E) := ⟨rfl⟩
  have : ContinuousSMul (E ≃ₐ[F] E) (𝓞 E) :=
    continuousSMul_iff_stabilizer_isOpen.2 fun x => by
    convert stabilizer_isOpen_of_isIntegral (K := F) (x : E) using 2
    ext g
    exact RingOfIntegers.ext_iff
  have hint : Algebra.IsIntegral (𝓞 F) (𝓞 E) :=
    Algebra.IsInvariant.isIntegral_of_profinite (G := E ≃ₐ[F] E)
  let f : 𝓞 E →+* w083128 e := (algebraMap (𝓞 E) E).codRestrict (w083128 e) fun x =>
    w728768 (x.isIntegral_coe.map e.toIntAlgHom)
  let Q : Ideal (𝓞 E) := (IsLocalRing.maximalIdeal (w083128 e)).comap f
  have hQ : ∀ x : 𝓞 E, x ∈ Q ↔ ‖e x‖ < 1 := fun x => by
    rw [Ideal.mem_comap, ValuationSubring.valuation_lt_one_iff]
    exact v331342 e
  let P : Ideal (𝓞 F) := Q.under (𝓞 F)
  have hpP : (p : 𝓞 F) ∈ P := by
    change algebraMap (𝓞 F) (𝓞 E) p ∈ Q
    rw [map_natCast, hQ, show (((p : 𝓞 E)) : E) = p from map_natCast _ p, map_natCast,
      v106995.w013709]
  have hP0 : P ≠ ⊥ := fun h => (Fact.out : p.Prime).ne_zero (by
    have := h ▸ hpP
    exact_mod_cast Ideal.mem_bot.1 this)
  have w022361 : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP0
  have w544475 : Q.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (algebraMap (𝓞 F) (𝓞 E))
    (algebraMap_isIntegral_iff.2 hint) Q w022361
  have : Finite (𝓞 F ⧸ P) := Ideal.finiteQuotientOfFreeOfNeBot P hP0
  have hcard : Nat.card (𝓞 F ⧸ P) ≤ p ^ Module.finrank ℚ F := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
    exact Nat.le_of_dvd (pow_pos (Fact.out : p.Prime).pos _) (w505584 hpP)
  let _ := Ideal.Quotient.field P
  let _ := Ideal.Quotient.field Q
  obtain ⟨p', hc⟩ := CharP.exists (𝓞 F ⧸ P)
  cases nonempty_fintype (𝓞 F ⧸ P)
  obtain ⟨n, hp', hn⟩ := FiniteField.card (𝓞 F ⧸ P) p'
  have := CharP.of_ringHom_of_ne_zero (algebraMap (𝓞 F ⧸ P) (𝓞 E ⧸ Q)) p' hp'.ne_zero
  have : ExpChar (𝓞 E ⧸ Q) p' := .prime hp'
  have : PerfectField (𝓞 E ⧸ Q) := Algebra.IsAlgebraic.perfectField (𝓞 F ⧸ P)
  let l : (𝓞 E ⧸ Q) ≃ₐ[𝓞 F ⧸ P] 𝓞 E ⧸ Q :=
    { __ := iterateFrobeniusEquiv (𝓞 E ⧸ Q) p' n,
      commutes' r := by
        dsimp [iterateFrobenius_def]
        rw [← map_pow, ← hn, FiniteField.pow_card] }
  obtain ⟨σ, hσ⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := E ≃ₐ[F] E) P Q l
  have hx1 : ∀ x : 𝓞 E, σ.1 • x - x ^ (p' ^ (n : ℕ)) ∈ Q := fun x => by
    rw [← Ideal.Quotient.eq]
    have := DFunLike.congr_fun hσ (Ideal.Quotient.mk Q x)
    rw [Ideal.Quotient.stabilizerHom_apply, Subgroup.smul_def] at this
    rw [this, map_pow]
    exact iterateFrobeniusEquiv_apply (𝓞 E ⧸ Q) p' n _
  have hx2 : ∀ x : 𝓞 E, ((σ.1 • x - x ^ (p' ^ (n : ℕ)) : 𝓞 E) : E) = σ.1 (x : E) - (x : E) ^ (p' ^ (n : ℕ)) :=
    fun x => by push_cast; rfl
  have w613992 : ∀ x : E, IsIntegral ℤ x → ‖e (σ.1 x - x ^ (p' ^ (n : ℕ)))‖ < 1 := fun x hx => by
    convert (hQ _).1 (hx1 ⟨x, hx⟩) using 3
    exact (hx2 ⟨x, hx⟩).symm
  refine ⟨σ.1, p' ^ (n : ℕ), hp'.two_le.trans (Nat.le_self_pow n.ne_zero _), ?_, fun a ha => ?_⟩
  · rw [← hn, ← Nat.card_eq_fintype_card]
    exact hcard
  have : Algebra.IsAlgebraic ℚ E := Algebra.IsAlgebraic.trans ℚ F E
  exact w256331 e σ.1 _ w613992 ha

end w178517
end w387988.w430892
