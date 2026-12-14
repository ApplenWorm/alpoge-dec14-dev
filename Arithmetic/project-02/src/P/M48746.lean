import P.M41893

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

theorem w541597 (K : Subfield ℂ) (hK : (K : Set ℂ).Countable) (s : Type) [Finite s] :
    ∃ a : s → ℂ, AlgebraicIndependent K a := by
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis K ℂ
  have hinf : Infinite B := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have h := IsAlgClosed.cardinal_le_max_transcendence_basis' _ hB
    have hK' : Cardinal.mk K ≤ Cardinal.aleph0 := Cardinal.le_aleph0_iff_set_countable.2 hK
    rw [Cardinal.mk_complex] at h
    exact (h.trans (max_le (max_le hK' Cardinal.mk_le_aleph0) le_rfl)).not_gt Cardinal.aleph0_lt_continuum
  obtain ⟨n, ⟨φ⟩⟩ := Finite.exists_equiv_fin s
  exact ⟨_, hB.1.comp (fun i => Infinite.natEmbedding B (φ i))
    ((Infinite.natEmbedding B).injective.comp (Fin.val_injective.comp φ.injective))⟩

private theorem w498505 (K : Subfield ℂ) (s : Set ℂ) : ∃ K₁ : IntermediateField K ℂ,
    Algebra.trdeg K K₁ ≤ Cardinal.mk s ∧ ∀ z, IsAlgebraic (Algebra.adjoin K s) z → z ∈ K₁ := by
  let K₁ : IntermediateField K ℂ :=
    ((Subalgebra.algebraicClosure (Algebra.adjoin K s) ℂ).restrictScalars K).toIntermediateField
      fun _ hz => IsAlgebraic.inv hz
  refine ⟨K₁, ?_, fun z hz => hz⟩
  have : FaithfulSMul K K₁ := (faithfulSMul_iff_algebraMap_injective K K₁).2 (algebraMap K K₁).injective
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis K K₁
  have hi : AlgebraicIndependent K fun b : B => (b.1 : ℂ) := hB.1.map' (f := K₁.val) Subtype.val_injective
  have hsub : range (fun b : B => (b.1 : ℂ)) ⊆ (AlgebraicIndependent.matroid K ℂ).closure s := by
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨b, rfl⟩
    exact b.1.2
  have hind : (AlgebraicIndependent.matroid K ℂ).Indep (range fun b : B => (b.1 : ℂ)) := hi.to_subtype_range
  rw [← hB.cardinalMk_eq_trdeg, ← Cardinal.mk_range_eq _ hi.injective]
  exact (hind.cardinalMk_le_cRk_of_subset hsub).trans
    ((Matroid.cRk_closure _ _).trans_le (Matroid.cRk_le_cardinalMk _ _))

private theorem w495374 {K : Subfield ℂ} {s : Set ℂ} {t z : ℂ} (ht : t ∈ s) {p : ℂ[X][X]} (hp : p.Monic)
    (hK : ∀ m n, (p.coeff m).coeff n ∈ K) (hz : p.eval₂ (evalRingHom t) z = 0) :
    IsAlgebraic (Algebra.adjoin K s) z := by
  have hl : p.map (evalRingHom t) ∈ lifts (algebraMap (Algebra.adjoin K s) ℂ) := by
    refine (lifts_iff_coeff_lifts _).2 fun m => ⟨⟨(p.map (evalRingHom t)).coeff m, ?_⟩, rfl⟩
    rw [coeff_map, coe_evalRingHom, eval_eq_sum_range]
    exact sum_mem fun n _ => mul_mem (Subalgebra.algebraMap_mem _ (⟨_, hK m n⟩ : K))
      (pow_mem (Algebra.subset_adjoin ht) n)
  obtain ⟨q, hq, -, hm⟩ := lifts_and_natDegree_eq_and_monic hl (hp.map _)
  exact IsIntegral.isAlgebraic ⟨q, hm, by rw [← eval_map, hq, eval_map, hz]⟩

theorem w117648 {ι A : Type} [CommRing A] [Algebra ℂ A] [Countable ι] (e : Module.Basis ι ℂ A)
    (ψ : A) (hψ : ∀ y : A, ∃ p : ℂ[X][X], p.Monic ∧ p.eval₂ (aeval ψ : ℂ[X] →ₐ[ℂ] A).toRingHom y = 0) :
    ∃ K₀ : Subfield ℂ, (K₀ : Set ℂ).Countable ∧ w731894 e K₀ 1 ∧ (∀ i j, w731894 e K₀ (e i * e j)) ∧
      ∀ S : Set (A →ₐ[ℂ] ℂ), S.Finite → ∃ K₁ : IntermediateField K₀ ℂ, Algebra.trdeg K₀ K₁ ≤ S.ncard ∧
        ∀ x ∈ S, ∀ i, x (e i) ∈ K₁ := by
  choose p hp hp0 using fun i => hψ (e i)
  let G : Set ℂ := range (e.repr 1) ∪ range (fun q : ι × ι × ι => e.repr (e q.1 * e q.2.1) q.2.2) ∪
    range fun q : ι × ℕ × ℕ => ((p q.1).coeff q.2.1).coeff q.2.2
  have hG : G.Countable := ((countable_range _).union (countable_range _)).union (countable_range _)
  refine ⟨Subfield.closure G, Cardinal.le_aleph0_iff_set_countable.1 ((Subfield.cardinalMk_closure_le_max G).trans
    (max_le (Cardinal.le_aleph0_iff_set_countable.2 hG) le_rfl)),
    fun i => Subfield.subset_closure (.inl (.inl ⟨i, rfl⟩)),
    fun i j l => Subfield.subset_closure (.inl (.inr ⟨(i, j, l), rfl⟩)), fun S hS => ?_⟩
  obtain ⟨K₁, h₁, h₂⟩ := w498505 (Subfield.closure G) ((fun x => x ψ) '' S)
  refine ⟨K₁, h₁.trans (Cardinal.mk_image_le.trans_eq (Set.cast_ncard hS).symm), fun x hx i => h₂ _
    (w495374 ⟨x, hx, rfl⟩ (hp i) (fun m n => Subfield.subset_closure (.inr ⟨(i, m, n), rfl⟩)) ?_)⟩
  have h := congrArg x.toRingHom (hp0 i)
  rw [hom_eval₂, map_zero] at h
  convert h using 2
  ext <;> simp

end w439130.w705092.w742786
