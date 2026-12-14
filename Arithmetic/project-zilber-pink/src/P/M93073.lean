import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
namespace w581521.w245920.v413950
open MvPolynomial Function Set
open Algebra (trdeg adjoin)

theorem v784864 (R S : Type) [CommRing R] [CommRing S] [Algebra R S] [Algebra.Etale R S] [IsDomain R] [IsDomain S] :
    Algebra.IsAlgebraic R S := ⟨fun s => by
  let K := FractionRing R
  haveI : Module.Finite K (TensorProduct R K S) := Algebra.FormallyUnramified.finite_of_free _ _
  have h : IsAlgebraic R (Algebra.TensorProduct.includeRight (R := R) (A := K) s) :=
    (IsFractionRing.isAlgebraic_iff R K _).2 (Algebra.IsAlgebraic.isAlgebraic _)
  exact (isAlgebraic_algHom_iff _ (Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective R K))).1 h⟩
theorem w199234 {R S : Type} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S] {f : R →+* S} (h : f.Etale) : Injective f := by
  algebraize [f]
  exact FaithfulSMul.algebraMap_injective R S
theorem w034530 {R S k : Type} [CommRing R] [CommRing S] [CommRing k] [IsDomain R] [IsDomain S] {f : R →+* S} (h : f.Etale)
    (ψ : S →+* k) (i : Injective (ψ.comp f)) : Injective ψ := by
  algebraize [f]
  refine (injective_iff_map_eq_zero _).2 fun s hs => by_contra fun n => ?_
  obtain ⟨r, hr, c, e⟩ := ((v784864 R S).isAlgebraic s).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero n)
  refine hr (i ?_)
  show ψ (algebraMap R S r) = _
  rw [e, map_mul, hs, zero_mul, map_zero]
theorem v749107 {p m : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [IsDomain S] {f : MvPolynomial (Fin m) (ZMod p) →+* S}
    (h : f.Etale) (k : Type) [Field k] [IsAlgClosed k] [CharP k p] {r : S} (hr : r ≠ 0) : ∃ ψ : S →+* k, ψ r ≠ 0 := by
  letI := ZMod.algebra k p
  have w785716 : (f.comp C).FiniteType := (RingHom.FiniteType.of_finitePresentation h.finitePresentation).comp
    (RingHom.finiteType_algebraMap.2 (inferInstanceAs (Algebra.FiniteType (ZMod p) (MvPolynomial (Fin m) (ZMod p)))))
  algebraize [f.comp C]
  let L := Localization.Away r
  haveI : IsDomain L := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hr)
  obtain ⟨M, hM⟩ := Ideal.exists_maximal L
  letI := Ideal.Quotient.field M
  haveI : Algebra.FiniteType (ZMod p) L := .trans (inferInstance : Algebra.FiniteType (ZMod p) S) inferInstance
  haveI : Module.Finite (ZMod p) (L ⧸ M) := finite_of_finite_type_of_isJacobsonRing _ _
  let g : (L ⧸ M) →ₐ[ZMod p] k := IsAlgClosed.lift
  exact ⟨(g.toRingHom.comp (Ideal.Quotient.mk M)).comp (algebraMap S L),
    ((IsLocalization.Away.algebraMap_isUnit r).map (g.toRingHom.comp (Ideal.Quotient.mk M))).ne_zero⟩
theorem hom {σ R : Type} [CommRing R] (i : σ) (h : MvPolynomial σ R) : ∃ (k : ℕ) (h' : MvPolynomial σ R), h'.IsHomogeneous k ∧
    ∀ (A : Type) [CommRing A] [Algebra R A] (a : σ → A), a i = 1 → aeval a h' = aeval a h := by
  refine ⟨h.totalDegree, ∑ j ∈ Finset.range (h.totalDegree + 1), homogeneousComponent j h * X i ^ (h.totalDegree - j),
    IsHomogeneous.sum _ _ _ fun j hj => ?_, fun A _ _ a e => ?_⟩
  · have := (homogeneousComponent_isHomogeneous j h).mul (isHomogeneous_X_pow (R := R) i (h.totalDegree - j))
    rwa [Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))] at this
  · conv_rhs => rw [← sum_homogeneousComponent h]
    simp only [map_sum, map_mul, map_pow, aeval_X, e, one_pow, mul_one]
theorem w443571 {σ R A : Type} [CommRing R] [CommRing A] [Algebra R A] {h : MvPolynomial σ R} {k : ℕ} (hh : h.IsHomogeneous k)
    (c : A) (a : σ → A) : aeval (fun j => c * a j) h = c ^ k * aeval a h := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have := hh (mem_support_iff.1 hd)
  rw [← this]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply,
    smul_eq_mul, mul_one]
  ring
theorem w303928 {σ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (a : σ → A) (h : MvPolynomial σ ℤ) :
    φ (aeval a h) = aeval (fun j => φ (a j)) h := comp_aeval_apply (f := a) φ.toIntAlgHom h
theorem w608306 {σ S : Type} [CommRing S] [IsDomain S] {x : σ → S} (e : ∃ h : Sˣ, h.1 ∈ Subring.closure (range x) ∧
    (Subring.closure (insert h⁻¹.1 (range x))).subtype.Etale) (A : Subring S) (hA : ∀ j, x j ∈ A) : Algebra.IsAlgebraic A S := by
  obtain ⟨h, m, e⟩ := e
  set B := Subring.closure (insert h⁻¹.1 (range x))
  haveI : Algebra.Etale B S := e
  let T := Subalgebra.algebraicClosure A S
  have w636913 : h.1 ∈ A := (Subring.closure_le.2 (range_subset_iff.2 hA) : _ ≤ A) m
  have le : B ≤ T.toSubring := Subring.closure_le.2 (insert_subset (by
    refine IsAlgebraic.of_mul (y := h.1) (mem_nonZeroDivisors_of_ne_zero h.ne_zero) (isAlgebraic_algebraMap (⟨_, w636913⟩ : A)) ?_
    rw [h.mul_inv]; exact isAlgebraic_one) (range_subset_iff.2 fun j => isAlgebraic_algebraMap (⟨_, hA j⟩ : A)))
  letI : Algebra B T := (Subring.inclusion le).toAlgebra
  haveI : IsScalarTower B T S := .of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsAlgebraic T S := ⟨fun s => ((v784864 B S).isAlgebraic s).extendScalars (Subring.inclusion_injective le)⟩
  haveI : Algebra.IsAlgebraic A T := ⟨fun t => (isAlgebraic_algebraMap_iff (A := S) Subtype.val_injective).1 t.2⟩
  exact Algebra.IsAlgebraic.trans A T S
theorem ext {σ S k : Type} [CommRing S] [IsDomain S] [Field k] [IsAlgClosed k] {x : σ → S}
    (e : ∀ A : Subring S, (∀ j, x j ∈ A) → Algebra.IsAlgebraic A S) (r : σ → k)
    (h : ∀ P : MvPolynomial σ ℤ, aeval x P = 0 ↔ aeval r P = 0) : ∃ ψ : S →+* k, ∀ j, ψ (x j) = r j := by
  let φ := (aeval (R := ℤ) x).toRingHom
  haveI := e φ.range fun j => ⟨X j, by simp [φ]⟩
  let g : φ.range →+* k := φ.rangeRestrict.liftOfSurjective φ.rangeRestrict_surjective
    ⟨(aeval (R := ℤ) r).toRingHom, fun P hP => (h P).1 (congrArg Subtype.val hP)⟩
  have hg : ∀ P, g (φ.rangeRestrict P) = aeval r P := fun P => RingHom.liftOfRightInverse_comp_apply _ _ _ _ _
  letI := g.toAlgebra
  haveI : FaithfulSMul φ.range k := (faithfulSMul_iff_algebraMap_injective _ _).2 ((injective_iff_map_eq_zero _).2 fun a ha => by
    obtain ⟨P, rfl⟩ := φ.rangeRestrict_surjective a
    exact Subtype.ext ((h P).2 ((hg P).symm.trans ha)))
  let ψ : S →ₐ[φ.range] k := IsAlgClosed.lift
  refine ⟨ψ.toRingHom, fun j => ?_⟩
  have := (ψ.commutes (φ.rangeRestrict (X j))).trans (hg (X j))
  rw [aeval_X] at this
  rw [← this, ← aeval_X (R := ℤ) x j]; rfl
theorem inj {F A B : Type} [Field F] [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra F A] [Algebra F B]
    (π : A →ₐ[F] B) (m : ℕ) (hA : trdeg F A ≤ m) (hB : trdeg F B = m) [Algebra.IsAlgebraic (adjoin F (range π)) B] :
    Injective π := by
  obtain ⟨t, ht, b⟩ := exists_isTranscendenceBasis_subset (R := F) (range π)
  choose s hs using fun a : t => ht a.2
  have c : Cardinal.mk t = m := b.cardinalMk_eq_trdeg.trans hB
  haveI : Finite t := Cardinal.lt_aleph0_iff_finite.1 (c ▸ Cardinal.natCast_lt_aleph0)
  have e : π ∘ s = Subtype.val := funext hs
  have i : AlgebraicIndependent F s := .of_comp π (e ▸ b.1)
  haveI := (i.isTranscendenceBasis_of_trdeg_le_of_finite (c ▸ hA)).isAlgebraic
  refine (injective_iff_map_eq_zero _).2 fun z hz => by_contra fun n => ?_
  obtain ⟨⟨r, hr⟩, w575353, d, q⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := adjoin F (range s)) z).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero n)
  rw [Algebra.adjoin_range_eq_range_aeval] at hr
  obtain ⟨Q, rfl⟩ := hr
  have : Q = 0 := b.1.eq_zero_of_aeval_eq_zero Q (by
    have q' : aeval s Q = z * d := q
    have := comp_aeval_apply (f := s) π Q
    rw [q', map_mul, hz, zero_mul] at this
    rw [← e]; exact this.symm)
  exact w575353 (Subtype.ext (by simp [this]))
theorem v957260 {p m : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [IsDomain S] [Algebra (ZMod p) S]
    {f : MvPolynomial (Fin m) (ZMod p) →+* S} (h : f.Etale) : trdeg (ZMod p) S = m := by
  algebraize [f]
  haveI : IsScalarTower (ZMod p) (MvPolynomial (Fin m) (ZMod p)) S := .of_algebraMap_eq' (Subsingleton.elim _ _)
  haveI := v784864 (MvPolynomial (Fin m) (ZMod p)) S
  rw [← trdeg_add_eq (ZMod p) (MvPolynomial (Fin m) (ZMod p)), trdeg_of_isDomain, trdeg_eq_zero]
  simp
theorem dim {p m : ℕ} [Fact p.Prime] {σ S S' : Type} [CommRing S] [IsDomain S] [CommRing S'] [IsDomain S']
    {f : MvPolynomial (Fin m) (ZMod p) →+* S} (h : f.Etale) {f' : MvPolynomial (Fin m) (ZMod p) →+* S'} (h' : f'.Etale)
    {x : σ → S} {x' : σ → S'} (e : ∀ A : Subring S, (∀ j, x j ∈ A) → Algebra.IsAlgebraic A S) {i : σ} (o : x i = 1)
    (le : ∀ k (P : MvPolynomial σ ℤ), P.IsHomogeneous k → aeval x' P = 0 → aeval x P = 0)
    {k : ℕ} {P : MvPolynomial σ ℤ} (hP : P.IsHomogeneous k) (z : aeval x P = 0) : aeval x' P = 0 := by
  letI := (f.comp C).toAlgebra
  letI := (f'.comp C).toAlgebra
  let K := FractionRing S'
  have w842588 := IsFractionRing.injective S' K
  have c0 : algebraMap S' K (x' i) ≠ 0 := fun n => by
    have := le 1 (X i) (isHomogeneous_X _ i) (by simpa using w842588 (n.trans (map_zero _).symm))
    simp [o] at this
  let g : σ → K := fun j => (algebraMap S' K (x' i))⁻¹ * algebraMap S' K (x' j)
  have hg : ∀ k (P : MvPolynomial σ ℤ), P.IsHomogeneous k → (aeval g P = 0 ↔ aeval x' P = 0) := fun k P hP => by
    rw [w443571 hP, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero c0)), ← map_eq_zero_iff _ w842588,
      ← aeval_algebraMap_apply]; rfl
  let γ := aeval (R := ZMod p) g
  have kl : ∀ Q ∈ RingHom.ker γ, aeval x Q = 0 := fun Q hQ => by
    obtain ⟨Q, rfl⟩ := map_surjective (algebraMap ℤ (ZMod p)) (ZMod.ringHom_surjective _) Q
    obtain ⟨k, Q', a, b⟩ := hom i Q
    have hQ' : aeval g (map (algebraMap ℤ (ZMod p)) Q) = 0 := hQ
    rw [aeval_map_algebraMap] at hQ' ⊢
    rw [← b S x o]
    exact le k Q' a ((hg k Q' a).1 ((b K g (inv_mul_cancel₀ c0)).trans hQ'))
  haveI := RingHom.ker_isPrime γ
  let π := Ideal.Quotient.liftₐ (RingHom.ker γ) (aeval (R := ZMod p) x) kl
  haveI : Algebra.IsAlgebraic (adjoin (ZMod p) (range π)) S := e (adjoin (ZMod p) (range π)).toSubring fun j =>
    Algebra.subset_adjoin ⟨Ideal.Quotient.mk _ (X j), aeval_X (R := ZMod p) x j⟩
  haveI : Algebra.IsAlgebraic S' K := IsLocalization.isAlgebraic K (nonZeroDivisors S')
  have w635076 : trdeg (ZMod p) K = m := by rw [← trdeg_add_eq (ZMod p) S', v957260 h', trdeg_eq_zero, add_zero]
  have := inj π m (w635076 ▸ trdeg_le_of_injective _ (Ideal.kerLiftAlg_injective γ)) (v957260 h)
  have q : Ideal.Quotient.mk (RingHom.ker γ) (map (algebraMap ℤ (ZMod p)) P) = 0 := this (by
    rw [map_zero]; exact (aeval_map_algebraMap _ _ _).trans z)
  refine (hg k P hP).1 ?_
  rw [← aeval_map_algebraMap (ZMod p)]
  exact Ideal.Quotient.eq_zero_iff_mem.1 q
theorem v207062 (V : ValuationSubring ℂ) : IsAlgClosed (IsLocalRing.ResidueField V) := IsAlgClosed.of_exists_root _ fun P m ir => by
  obtain ⟨Q, e, d, w246276⟩ := Polynomial.lifts_and_degree_eq_and_monic ((Polynomial.mem_lifts P).2
    (Polynomial.map_surjective (IsLocalRing.residue V) IsLocalRing.residue_surjective P)) m
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero_of_injective ℂ (R := V) Subtype.val_injective Q
    (d ▸ (Polynomial.degree_pos_of_irreducible ir).ne')
  obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (⟨Q, w246276, hz⟩ : IsIntegral V z)
  refine ⟨IsLocalRing.residue V z, ?_⟩
  rw [Polynomial.aeval_algebraMap_apply, map_eq_zero_iff _ (IsFractionRing.injective V ℂ), Polynomial.coe_aeval_eq_eval] at hz
  rw [← e, Polynomial.eval_map, Polynomial.eval₂_at_apply, hz, map_zero]
theorem v105279 (s : ℂ →+* ℂ) (A : Subring ℂ) (al : ∀ a : ℂ, IsAlgebraic A a) (σ' : ℂ ≃+* ℂ) (h : ∀ a ∈ A, σ' (s a) = s a) :
    ∃ σ : ℂ ≃+* ℂ, ∀ a, s (σ a) = σ' (s a) := by
  have key : ∀ σ' : ℂ ≃+* ℂ, (∀ a ∈ A, σ' (s a) = s a) → ∀ a, ∃ b, s b = σ' (s a) := fun σ' h a => by
    obtain ⟨P, P0, e⟩ := al a
    have n : P.map A.subtype ≠ 0 := (Polynomial.map_ne_zero_iff Subtype.val_injective).2 P0
    have c : σ'.toRingHom.comp (s.comp A.subtype) = s.comp A.subtype := RingHom.ext fun a => h _ a.2
    have r : ((P.map A.subtype).map s).IsRoot (σ' (s a)) := by
      rw [Polynomial.IsRoot, Polynomial.map_map, Polynomial.eval_map, ← c, ← RingHom.comp_assoc]
      exact (Polynomial.hom_eval₂ P A.subtype (σ'.toRingHom.comp s) a).symm.trans (by
        rw [show Polynomial.eval₂ A.subtype a P = 0 from e, map_zero])
    exact (IsAlgClosed.splits (P.map A.subtype)).mem_range_of_isRoot n r
  choose f hf using key σ' h
  choose g hg using key σ'.symm fun a ha => σ'.symm_apply_eq.2 (h a ha).symm
  exact ⟨⟨⟨f, g, fun a => s.injective (by simp [hf, hg]), fun a => s.injective (by simp [hf, hg])⟩,
    fun a b => s.injective (by simp [hf]), fun a b => s.injective (by simp [hf])⟩, hf⟩

end w581521.w245920.v413950
