module
public import P.M82260
public import P.M60378
public import Mathlib.FieldTheory.Galois.Infinite

@[expose] public section

noncomputable section
namespace w387988.w430892.w806713
open MvPolynomial

private theorem w470785 {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

private theorem w465852 {R T σ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : σ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  ring

private theorem w188298 {k E L : Type} [Field k] [Field E] [Field L] [Algebra k L] [Algebra E L]
    {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : w473788 ρ} {P : ω.v294081 L}
    {x : Fin (r + 1) → L} (h : P.v753664 x) {q : MvPolynomial (Fin (r + 1)) E} {e : ℕ} (hq : q.IsHomogeneous e)
    (h0 : aeval x q = 0) : aeval P.1.rep q = 0 := by
  obtain ⟨u, -, hx⟩ := w473788.v294081.v753664.w317189 h (w473788.v294081.w627354 P)
  rw [hx, w465852 hq, h0, mul_zero]

variable (S : w192698) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]

theorem w019208 {P : S.G.v294081 K}
    (hstab : ∀ τ : S.E ≃ₐ[S.k] S.E, ∀ p ∈ S.w213036 P, S.v089970 τ p ∈ S.w213036 P)
    {K₀ : Type} [Field K₀] [Algebra S.k K₀] (ι : K₀ →ₐ[S.k] K) {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K₀}
    (hξ : S.ω.w402805 o ξ) (hadj : IntermediateField.adjoin S.k (Set.range ξ) = ⊤)
    (hP : P.v753664 fun l => ι (ξ l)) {c : K₀} (hc : IsAlgebraic S.k c) : c ∈ Set.range (algebraMap S.k K₀) := by
  classical
  have hc' : c ∈ IntermediateField.adjoin S.k (Set.range ξ) := hadj ▸ IntermediateField.mem_top
  obtain ⟨r₁, hr₁, s₁, hs₁, hcs⟩ := IntermediateField.mem_adjoin_iff_div.1 hc'
  rw [Algebra.adjoin_range_eq_range_aeval] at hr₁ hs₁
  obtain ⟨a, ha⟩ := hr₁
  obtain ⟨b, hb⟩ := hs₁
  replace ha : aeval ξ a = r₁ := ha
  replace hb : aeval ξ b = s₁ := hb
  by_cases hs0 : s₁ = 0
  · exact ⟨0, by rw [map_zero, hcs, hs0, div_zero]⟩
  obtain ⟨a', w023411, w716863⟩ := w810767 a o (max a.totalDegree b.totalDegree) (le_max_left _ _)
  obtain ⟨b', w135539, w392096⟩ := w810767 b o (max a.totalDegree b.totalDegree) (le_max_right _ _)
  set N := max a.totalDegree b.totalDegree
  have w443672 : aeval ξ a' = r₁ := by rw [w716863 K₀ ξ hξ.2.1, ha]
  have w529691 : aeval ξ b' = s₁ := by rw [w392096 K₀ ξ hξ.2.1, hb]
  have hint : IsIntegral S.E (ι c) := (hc.isIntegral.map ι).tower_top
  obtain ⟨β, hβ⟩ : ∃ β : S.E, algebraMap S.E K β = ι c := by
    have h := IsAlgClosed.degree_eq_one_of_irreducible S.E (minpoly.irreducible hint)
    have hq : (minpoly S.E (ι c)).leadingCoeff = 1 := minpoly.monic hint
    have hx : Polynomial.aeval (ι c) (minpoly S.E (ι c)) = 0 := minpoly.aeval _ _
    rw [Polynomial.eq_X_add_C_of_degree_eq_one h, hq, Polynomial.C_1, one_mul, Polynomial.aeval_add,
      Polynomial.aeval_X, Polynomial.aeval_C, add_eq_zero_iff_eq_neg] at hx
    exact ⟨-(minpoly S.E (ι c)).coeff 0, by rw [map_neg]; exact hx.symm⟩
  let q : MvPolynomial (Fin (S.r + 1)) S.E :=
    MvPolynomial.map (algebraMap S.k S.E) a' - C β * MvPolynomial.map (algebraMap S.k S.E) b'
  have w348626 : q.IsHomogeneous N := by
    have := (isHomogeneous_C (Fin (S.r + 1)) β).mul (w135539.map (algebraMap S.k S.E))
    rw [zero_add] at this
    exact (w023411.map _).sub this
  have w255491 : ∀ {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
      (x : Fin (S.r + 1) → L), aeval x q = aeval x a' - algebraMap S.E L β * aeval x b' := by
    intro L _ _ _ _ x
    simp only [q, map_sub, map_mul, aeval_C, MvPolynomial.aeval_map_algebraMap]
  have w681560 : aeval P.1.rep q = 0 := by
    refine w188298 hP w348626 ?_
    rw [w255491, w470785, w470785, w443672, w529691, hβ, hcs, ← map_mul,
      div_mul_cancel₀ _ hs0, sub_self]
  have hloc : ∀ p ∈ S.w213036 P, ∀ x, p.v753664 x → aeval x (MvPolynomial.map (algebraMap S.k S.E) a') =
      β * aeval x (MvPolynomial.map (algebraMap S.k S.E) b') := by
    intro p hp x hx
    have h1 : aeval p.1.rep q = 0 := hp q N w348626 w681560
    obtain ⟨u, hu, hxu⟩ := w473788.v294081.v753664.w317189 hx (w473788.v294081.w627354 p)
    rw [hxu, w465852 w348626, mul_eq_zero, or_iff_right (pow_ne_zero _ hu), w255491] at h1
    rw [MvPolynomial.aeval_map_algebraMap, MvPolynomial.aeval_map_algebraMap]
    simpa [sub_eq_zero] using h1
  obtain ⟨p, w618899, hpb⟩ : ∃ p ∈ S.w213036 P, aeval p.1.rep b' ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have h1 := (S.w223748 P P).2 (fun _ _ _ h => h) (MvPolynomial.map (algebraMap S.k S.E) b') N
      (w135539.map _) fun p hp => by rw [MvPolynomial.aeval_map_algebraMap]; exact hcon p hp
    rw [MvPolynomial.aeval_map_algebraMap] at h1
    obtain ⟨u, hu, hxu⟩ := w473788.v294081.v753664.w317189 hP (w473788.v294081.w627354 P)
    rw [hxu, w465852 w135539, mul_eq_zero, or_iff_right (pow_ne_zero _ hu), w470785,
      w529691, map_eq_zero_iff ι ι.toRingHom.injective] at h1
    exact hs0 h1
  have hfix : ∀ τ : S.E ≃ₐ[S.k] S.E, τ β = β := by
    intro τ
    have h1 := hloc p w618899 _ (w473788.v294081.w627354 p)
    have h2 := hloc _ (hstab τ.symm p w618899) _
      (w473788.w606158.w508735 S.G S.homogeneous (τ.symm : S.E →ₐ[S.k] S.E) (w473788.v294081.w627354 p))
    rw [MvPolynomial.aeval_map_algebraMap, MvPolynomial.aeval_map_algebraMap] at h1 h2
    rw [w470785, w470785] at h2
    have h3 : aeval p.1.rep a' = τ β * aeval p.1.rep b' := by
      have h5 := congrArg τ h2
      rwa [map_mul, show ∀ z, τ ((τ.symm : S.E →ₐ[S.k] S.E) z) = z from fun z => τ.apply_symm_apply z,
        show ∀ z, τ ((τ.symm : S.E →ₐ[S.k] S.E) z) = z from fun z => τ.apply_symm_apply z] at h5
    have h4 : (τ β - β) * aeval p.1.rep b' = 0 := by rw [sub_mul, ← h3, ← h1, sub_self]
    exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_right hpb)
  haveI : IsGalois S.k S.E := { }
  have w916578 : β ∈ (⊥ : IntermediateField S.k S.E) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, IntermediateField.mem_fixedField_iff]
    exact fun τ _ => hfix τ
  obtain ⟨β₀, hβ₀⟩ := IntermediateField.mem_bot.1 w916578
  refine ⟨β₀, ι.toRingHom.injective ?_⟩
  change ι (algebraMap S.k K₀ β₀) = ι c
  rw [AlgHom.commutes, ← hβ, ← hβ₀, ← IsScalarTower.algebraMap_apply]

end w387988.w430892.w806713
