import P.M43977
import P.M27013

set_option autoImplicit false
noncomputable section
namespace w803620.w465195
open IntermediateField Set Filter
open MvPolynomial hiding funext

lemma w671177 {R A ι : Type} [Field R] [Field A] [Algebra R A] (x : ι → A) :
    AlgebraicIndependent R x ↔ LinearIndependent R fun m : ι →₀ ℕ => m.prod fun i e => x i ^ e := by
  have h : (aeval x).toLinearMap ∘ basisMonomials ι R = fun m : ι →₀ ℕ => m.prod fun i e => x i ^ e :=
    funext fun m => by simp [aeval_monomial]
  rw [← h]
  exact ⟨fun hx => (basisMonomials ι R).linearIndependent.map' _ (LinearMap.ker_eq_bot.2 hx),
    LinearMap.injective_of_linearIndependent (basisMonomials ι R).span_eq⟩

lemma w121142 {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} (z : Fin (n + 1) → K) (hz : adjoin k (range z) = ⊤)
    (hn : Algebra.trdeg k K = n) : ∃ e : Option (Fin n) ≃ Fin (n + 1), IsTranscendenceBasis k fun i => z (e (some i)) := by
  have : Algebra.IsAlgebraic (Algebra.adjoin k (range z)) K := isAlgebraic_adjoin_iff_top.1
    ⟨fun a => isAlgebraic_algebraMap (⟨a, hz.ge mem_top⟩ : adjoin k (range z))⟩
  obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_subset (R := k) (range z)
  obtain ⟨f⟩ := Cardinal.mk_eq_nat_iff.1 (hb.cardinalMk_eq_trdeg.trans hn)
  choose g hg using fun i => ht (f.symm i).2
  have hi : Function.Injective g := fun i i' h => f.symm.injective (Subtype.ext (by rw [← hg, ← hg, h]))
  obtain ⟨o, ho⟩ : ∃ o, o ∉ range g := not_forall.1 fun h => by simpa using Fintype.card_le_of_surjective g h
  refine ⟨Equiv.ofBijective (fun x => x.elim o g) ((Fintype.bijective_iff_injective_and_card _).2
    ⟨Option.injective_iff.2 ⟨hi, ho⟩, by simp⟩), ?_⟩
  convert (isTranscendenceBasis_equiv f.symm).2 hb using 1
  exact funext hg

lemma w051257 {R K : Type} [CommRing R] [IsDomain R] [Field K] (f : R →+* K) (hf : Function.Injective f) (θ : K)
    (p A : Polynomial R) (hp : Prime p) (h0 : p.eval₂ f θ = 0) (hA : A.eval₂ f θ = 0) : p ∣ A := by
  let _ := f.toAlgebra
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).2 hf
  let _ := FractionRing.liftAlgebra R K
  have := FractionRing.isScalarTower_liftAlgebra R K
  have h1 : ∀ B : Polynomial (FractionRing R), ∃ r ≠ (0 : R), ∃ B' : Polynomial R,
      B'.map (algebraMap R _) = (Polynomial.C r).map (algebraMap R _) * B := fun B => by
    obtain ⟨r, hr, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) B
    exact ⟨r, nonZeroDivisors.ne_zero hr, _, by rw [h, Polynomial.map_C, Algebra.smul_def, Polynomial.algebraMap_apply]⟩
  obtain ⟨r, hr, M, hM⟩ := h1 (minpoly (FractionRing R) θ)
  have h2 : ∀ A : Polynomial R, A.eval₂ f θ = 0 → ∃ s ≠ (0 : R), M ∣ Polynomial.C s * A := fun A h => by
    obtain ⟨B, hB⟩ := minpoly.dvd (FractionRing R) θ ((Polynomial.aeval_map_algebraMap (FractionRing R) θ A).trans h)
    obtain ⟨s, hs, B', hB'⟩ := h1 B
    refine ⟨r * s, mul_ne_zero hr hs, B', Polynomial.map_injective _ (IsFractionRing.injective R (FractionRing R)) ?_⟩
    rw [Polynomial.map_mul, Polynomial.map_mul, hM, hB', hB, Polynomial.C_mul, Polynomial.map_mul]
    ring
  have h3 : ∀ (q : Polynomial R) s, q.eval₂ f θ = 0 → q ∣ Polynomial.C s → s = 0 := fun q s h h' =>
    hf (by rw [map_zero, ← Polynomial.eval₂_C f θ, Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero f θ h' h])
  have h4 : M.eval₂ f θ = 0 := (Polynomial.aeval_map_algebraMap (FractionRing R) θ M).symm.trans
    (by rw [hM, map_mul, minpoly.aeval, mul_zero])
  obtain ⟨s, hs, B, hB⟩ := h2 p h0
  obtain ⟨s', hs', hB'⟩ := h2 A hA
  rcases hp.dvd_or_dvd (hB ▸ dvd_mul_left p _) with h | ⟨B', rfl⟩
  · exact (hp.dvd_or_dvd (h.trans hB')).resolve_left fun h => hs' (h3 p s' h0 h)
  · exact (hs (h3 M s h4 ⟨B', mul_right_cancel₀ hp.ne_zero (hB.trans (by ring))⟩)).elim

lemma w596128 {k K σ : Type} [Field k] [Field K] [Algebra k K] (z : Option σ → K)
    (hz : AlgebraicIndependent k fun i => z (some i)) (P : MvPolynomial (Option σ) k) (hP : P ≠ 0) (h0 : aeval z P = 0) :
    ∃ Q ≠ (0 : MvPolynomial (Option σ) k), Q.totalDegree ≤ P.totalDegree ∧ aeval z Q = 0 ∧ ∀ A, aeval z A = 0 → Q ∣ A := by
  obtain ⟨Q, h1, h2, h3⟩ : ∃ Q, Prime Q ∧ Q ∣ P ∧ aeval z Q = 0 := by
    induction P using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact (hP rfl).elim
    | h₂ x hx => exact ((hx.map (aeval z)).ne_zero h0).elim
    | h₃ a p ha hp ih =>
      rcases mul_eq_zero.1 ((map_mul _ _ _).symm.trans h0) with h | h
      · exact ⟨p, hp, dvd_mul_right p a, h⟩
      · obtain ⟨Q, h1, h2, h3⟩ := ih ha h
        exact ⟨Q, h1, h2.mul_left p, h3⟩
  have h4 : ∀ A, (optionEquivLeft k σ A).eval₂ (aeval fun i => z (some i)).toRingHom (z none) = aeval z A := fun A => by
    induction A using MvPolynomial.induction_on with
    | C a => simp
    | add A B hA hB => rw [map_add, Polynomial.eval₂_add, hA, hB, map_add]
    | mul_X A i hA =>
      rw [map_mul, Polynomial.eval₂_mul, hA, map_mul]
      cases i <;> simp
  exact ⟨Q, h1.ne_zero, totalDegree_le_of_dvd_of_isDomain h2 hP, h3, fun A hA => (map_dvd_iff (optionEquivLeft k σ)).1
    (w051257 _ hz _ _ _ ((MulEquiv.prime_iff (optionEquivLeft k σ)).2 h1) ((h4 Q).trans h3) ((h4 A).trans hA))⟩

section w664113
variable {k : Type} [Field k] {K : ℕ → Type} [∀ j, Field (K j)] [∀ j, Algebra k (K j)] {U : Ultrafilter ℕ}

variable (k K U) in
lemma w664113 : ∃ (M : Type) (_ : Field M) (_ : Algebra k M) (π : (∀ j, K j) →ₐ[k] M), Function.Surjective π ∧
    ∀ f g, π f = π g ↔ ∀ᶠ j in U, f j = g j := by
  let I : Ideal (∀ j, K j) := ⟨⟨⟨{f | ∀ᶠ j in U, f j = 0}, fun h h' => (Eventually.and h h').mono fun j h => by
    rw [Pi.add_apply, h.1, h.2, add_zero]⟩, Eventually.of_forall fun _ => rfl⟩, fun c _ h =>
      Eventually.mono h fun j h => mul_eq_zero_of_right (c j) h⟩
  have : I.IsMaximal := Ideal.isMaximal_iff.2 ⟨fun h => (Eventually.exists h).elim fun _ => one_ne_zero, fun J x h1 h2 h3 => by
    rw [← sub_add_cancel 1 (x * x⁻¹)]
    exact J.add_mem (h1 ((Ultrafilter.eventually_not.2 h2).mono fun j h => sub_eq_zero.2 (mul_inv_cancel₀ h).symm))
      (J.mul_mem_right _ h3)⟩
  exact ⟨_ ⧸ I, Ideal.Quotient.field I, inferInstance, Ideal.Quotient.mkₐ k I, Ideal.Quotient.mk_surjective, fun f g =>
    Ideal.Quotient.eq.trans (eventually_congr (Eventually.of_forall fun _ => sub_eq_zero))⟩

variable {M : Type} [Field M] [Algebra k M] {π : (∀ j, K j) →ₐ[k] M}

lemma w264126 {τ : Type} (w : ∀ j, τ → K j) (A : MvPolynomial τ k) : aeval (fun t => π fun j => w j t) A = π fun j => aeval (w j) A := by
  rw [← comp_aeval_apply]
  exact congrArg π (funext fun j => comp_aeval_apply (f := fun t j => w j t) (Pi.evalAlgHom k K j) A)

variable (hπ : ∀ f g, π f = π g ↔ ∀ᶠ j in U, f j = g j)
include hπ

lemma w302371 (f : ∀ j, K j) : π f = 0 ↔ ∀ᶠ j in U, f j = 0 := map_zero π ▸ hπ f 0

lemma w891789 (f : ∀ j, K j) : π f⁻¹ = (π f)⁻¹ := by
  by_cases h : π f = 0
  · rw [h, inv_zero]
    exact (w302371 hπ _).2 (((w302371 hπ _).1 h).mono fun j h => inv_eq_zero.2 h)
  · refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, ← map_one π]
    exact (hπ _ _).2 ((Ultrafilter.eventually_not.2 (mt (w302371 hπ _).2 h)).mono fun j h => inv_mul_cancel₀ h)

lemma w355485 {τ : Type} [Finite τ] (w : ∀ j, τ → K j) : ∀ᶠ j in U, RingHom.ker (aeval fun t => π fun j => w j t : _ →ₐ[k] M) ≤
    RingHom.ker (aeval (w j) : MvPolynomial τ k →ₐ[k] K j) := by
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (RingHom.ker (aeval fun t => π fun j => w j t : MvPolynomial τ k →ₐ[k] M))
  filter_upwards [(eventually_all_finset s).2 fun A hA => (w302371 hπ _).1
    ((w264126 w A).symm.trans (hs.le (Submodule.subset_span hA)))] with j hj
  exact hs.ge.trans (Submodule.span_le.2 hj)

lemma w793225 {F L : Type} [Field F] [Field L] [Algebra F L] (φ : L →+* M) (E : ∀ j, IntermediateField k (K j)) (S : Set L)
    (h : ∀ a ∈ range (algebraMap F L) ∪ S, ∃ f, π f = φ a ∧ ∀ j, f j ∈ E j) : ∀ a ∈ adjoin F S, ∃ f, π f = φ a ∧ ∀ j, f j ∈ E j := by
  intro a ha
  induction ha using adjoin_induction with
  | mem x hx => exact h x (Or.inr hx)
  | algebraMap x => exact h _ (Or.inl ⟨x, rfl⟩)
  | add x y _ _ hx hy =>
    obtain ⟨f, h1, h2⟩ := hx
    obtain ⟨g, h3, h4⟩ := hy
    exact ⟨f + g, by rw [map_add, map_add, h1, h3], fun j => add_mem (h2 j) (h4 j)⟩
  | inv x _ hx =>
    obtain ⟨f, h1, h2⟩ := hx
    exact ⟨f⁻¹, by rw [w891789 hπ, map_inv₀, h1], fun j => inv_mem (h2 j)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨f, h1, h2⟩ := hx
    obtain ⟨g, h3, h4⟩ := hy
    exact ⟨f * g, by rw [map_mul, map_mul, h1, h3], fun j => mul_mem (h2 j) (h4 j)⟩

variable {F L : Type} [Field F] [Field L] [Algebra F L] [Algebra F M]
  (hF : ∀ s : F, ∃ t : ℕ → k, π (fun j => algebraMap k (K j) (t j)) = algebraMap F M s)
include hF

lemma w455494 {τ : Type} (v : ∀ j, τ → K j) (h : ∀ j, LinearIndependent k (v j)) : LinearIndependent F fun t => π fun j => v j t := by
  refine linearIndependent_iff'.2 fun s g hg m hm => (algebraMap F M).injective ?_
  choose t ht using hF
  have h1 : π (∑ m ∈ s, (fun j => algebraMap k (K j) (t (g m) j)) * fun j => v j m) = 0 := by
    simpa only [map_sum, map_mul, ht, Algebra.smul_def] using hg
  rw [← ht, map_zero, w302371 hπ]
  filter_upwards [(w302371 hπ _).1 h1] with j hj
  have h2 : t (g m) j = 0 := linearIndependent_iff'.1 (h j) s (fun m => t (g m) j) (by
    simpa only [Finset.sum_apply, Pi.mul_apply, Algebra.smul_def] using hj) m hm
  rw [h2, map_zero]

lemma w542863 {τ : Type} (w : ∀ j, τ → K j) (h : ∀ j, AlgebraicIndependent k (w j)) :
    AlgebraicIndependent F fun t => π fun j => w j t := by
  rw [w671177]
  convert w455494 hπ hF _ fun j => (w671177 _).1 (h j) using 2 with m
  simp only [Finsupp.prod, ← map_pow, ← map_prod]
  exact congrArg π (funext fun j => Finset.prod_apply j _ _)

lemma w983510 (hs : Function.Surjective π) (D : ∀ j, Derivation k (K j) (K j)) :
    ∃ Δ : Derivation F M M, ∀ f, Δ (π f) = π fun j => D j (f j) := by
  choose ρ hρ using id hs
  obtain ⟨d, hd⟩ : ∃ d : M → M, ∀ f, d (π f) = π fun j => D j (f j) :=
    ⟨fun a => π fun j => D j (ρ a j), fun f => (hπ _ _).2 (((hπ _ _).1 (hρ (π f))).mono fun j h => congrArg (D j) h)⟩
  refine ⟨Derivation.mk' ⟨⟨d, hs.forall₂.2 fun f g => ?_⟩, fun s => hs.forall.2 fun f => ?_⟩ (hs.forall₂.2 fun f g => ?_), hd⟩
  · rw [← map_add, hd, hd, hd, ← map_add]
    exact congrArg π (funext fun j => map_add (D j) _ _)
  · obtain ⟨t, ht⟩ := hF s
    simp only [RingHom.id_apply, Algebra.smul_def, ← ht, ← map_mul, hd]
    exact congrArg π (funext fun j => by simp only [Pi.mul_apply, ← Algebra.smul_def, Derivation.map_smul])
  · show d _ = π f * d _ + π g * d _
    simp only [← map_mul, hd, ← map_add]
    exact congrArg π (funext fun j => (D j).leibniz _ _)

omit hπ in
lemma star (φ : L →ₐ[F] M) : ∃ S : (∀ j, Submodule k (K j)) → Submodule F L,
    (∀ V a, a ∈ S V ↔ ∃ f, π f = φ a ∧ ∀ j, f j ∈ V j) ∧ (∀ V W, S V * S W ≤ S (V * W)) ∧ ∀ V (n : ℕ), S V ^ n ≤ S (V ^ n) := by
  obtain ⟨S, hS⟩ : ∃ S : (∀ j, Submodule k (K j)) → Submodule F L, ∀ V a, a ∈ S V ↔ ∃ f, π f = φ a ∧ ∀ j, f j ∈ V j := by
    refine ⟨fun V => ⟨⟨⟨{a | ∃ f, π f = φ a ∧ ∀ j, f j ∈ V j}, ?_⟩, 0, by rw [map_zero, map_zero], fun j => zero_mem _⟩, ?_⟩,
      fun _ _ => Iff.rfl⟩
    · rintro a b ⟨f, h1, h2⟩ ⟨g, h3, h4⟩
      exact ⟨f + g, by rw [map_add, map_add, h1, h3], fun j => add_mem (h2 j) (h4 j)⟩
    · rintro s a ⟨f, h1, h2⟩
      obtain ⟨t, ht⟩ := hF s
      refine ⟨(fun j => algebraMap k (K j) (t j)) * f, by rw [map_mul, ht, h1, map_smul, Algebra.smul_def], fun j => ?_⟩
      rw [Pi.mul_apply, ← Algebra.smul_def]
      exact (V j).smul_mem _ (h2 j)
  have h : ∀ V W, S V * S W ≤ S (V * W) := fun V W => Submodule.mul_le.2 fun a ha b hb => by
    obtain ⟨f, h1, h2⟩ := (hS _ _).1 ha
    obtain ⟨g, h3, h4⟩ := (hS _ _).1 hb
    exact (hS _ _).2 ⟨f * g, by rw [map_mul, map_mul, h1, h3], fun j => Submodule.mul_mem_mul (h2 j) (h4 j)⟩
  refine ⟨S, hS, h, fun V n => ?_⟩
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact Submodule.one_le.2 ((hS _ _).2 ⟨1, by rw [map_one, map_one], fun j => Submodule.one_le.1 le_rfl⟩)
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (mul_le_mul' ih le_rfl).trans (h _ _)
end w664113

lemma w395860 {k K ι : Type} [Field k] [Field K] [Algebra k K] (θ : K) (x : ι → K) (n : ℕ) (V : Submodule k K) :
    Submodule.span k {θ} * Submodule.span k (range x) ^ n ≤ V ↔ ∀ w : Fin n → ι, θ * ∏ i, x (w i) ∈ V := by
  rw [Submodule.span_pow, Submodule.span_mul_span, Submodule.span_le]
  refine ⟨fun h w => h ⟨θ, rfl, _, Set.mem_pow_iff_prod.2 ⟨_, fun i => ⟨w i, rfl⟩, rfl⟩, rfl⟩, fun h => ?_⟩
  rintro _ ⟨_, rfl, a, ha, rfl⟩
  obtain ⟨f, hf, rfl⟩ := Set.mem_pow_iff_prod.1 ha
  choose w hw using hf
  obtain rfl : f = fun i => x (w i) := (funext hw).symm
  exact h w

lemma v602423 (k : ℕ → Type) [∀ j, Field (k j)] [∀ j, CharZero (k j)] :
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : CharZero Ω), ∀ j, Nonempty (k j →+* Ω) := by
  let R := MvPolynomial (Σ j, k j) ℚ
  let f := (algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R))).comp (algebraMap R (FractionRing R))
  have hi : Function.Injective f := fun _ _ h => IsFractionRing.injective R (FractionRing R)
    ((algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R))).injective h)
  refine ⟨AlgebraicClosure (FractionRing R), inferInstance, inferInstance, charZero_of_injective_ringHom hi, fun j => ?_⟩
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis ℚ (k j)
  have := ht.isAlgebraic
  exact ⟨(ext1 (F := k j) (f.comp ((rename fun a : t => (⟨j, a⟩ : Σ j, k j)).toRingHom.comp
    ht.1.aevalEquiv.symm.toRingEquiv.toRingHom)) fun _ _ h => ht.1.aevalEquiv.symm.injective
      (rename_injective _ (sigma_mk_injective.comp Subtype.val_injective) (hi h))).choose⟩

lemma w533037 {F L σ : Type} [Field F] [Field L] [Algebra F L] (z : Option σ → L) (hz : adjoin F (range z) = ⊤)
    (h : AlgebraicIndependent F fun i => z (some i)) (h' : ¬ AlgebraicIndependent F z) :
    IsTranscendenceBasis F fun i => z (some i) := by
  have h1 : adjoin F (range z) ≤ (algebraicClosure (adjoin F (range fun i => z (some i))) L).restrictScalars F := by
    refine adjoin_le_iff.2 (range_subset_iff.2 fun o => mem_algebraicClosure_iff.2 ?_)
    cases o with
    | none =>
      refine isAlgebraic_adjoin_iff.2 (not_not.1 fun h2 => h' ?_)
      convert (h.option_iff_transcendental _).2 h2 using 2 with o
      cases o <;> rfl
    | some i => exact isAlgebraic_algebraMap (⟨_, subset_adjoin F _ ⟨i, rfl⟩⟩ : adjoin F (range fun i => z (some i)))
  exact h.isTranscendenceBasis_iff_isAlgebraic.2
    (isAlgebraic_adjoin_iff_top.1 ⟨fun a => mem_algebraicClosure_iff.1 (h1 (hz.ge (mem_top (x := a))))⟩)

lemma w317477 {k τ : Type} [Field k] (s : Finset (τ →₀ ℕ)) : ∃ P : MvPolynomial (s ⊕ τ) k, ∀ (R : Type) [CommRing R] [Algebra k R]
    (b : τ → R), (∀ a : s → R, aeval (Sum.elim a b) P = ∑ α, a α * α.1.prod fun i e => b i ^ e) ∧ ∀ Q : MvPolynomial τ k,
      Q.support ⊆ s → aeval (Sum.elim (algebraMap k R ∘ fun α : s => Q.coeff α) b) P = aeval b Q := by
  refine ⟨∑ α : s, X (.inl α) * rename .inr (monomial α.1 1), fun R _ _ b => ⟨fun a => ?_, fun Q hQ => ?_⟩⟩
  · simp only [map_sum, map_mul, aeval_X, aeval_rename, aeval_monomial, Sum.elim_comp_inr, Sum.elim_inl, map_one, one_mul]
  · conv_rhs => rw [Q.as_sum, Finset.sum_subset hQ fun α _ h => by rw [notMem_support_iff.1 h, map_zero], ← Finset.sum_coe_sort]
    simp only [map_sum, map_mul, aeval_X, aeval_rename, aeval_monomial, Sum.elim_comp_inr, Sum.elim_inl, map_one, one_mul,
      Function.comp_apply]

section
variable {k F L K : Type} [Field k] [Field F] [Field L] [Field K] [Algebra k F] [Algebra F L] [Algebra k L] [Algebra k K]
  (j : K →ₐ[k] L) (hl : ∀ (ι : Type) (ψ : ι → K), LinearIndependent k ψ → LinearIndependent F (j ∘ ψ))
include hl
omit [Algebra k F] in
lemma w969160 {τ : Type} {v : τ → K} (h : AlgebraicIndependent k v) : AlgebraicIndependent F (j ∘ v) := by
  rw [w671177]
  convert hl _ _ ((w671177 v).1 h) using 2 with m
  simp only [Function.comp_apply, map_finsuppProd, map_pow]

lemma w058046 [IsScalarTower k F L] (C : IntermediateField k K) (E : IntermediateField F L) (hE : E ≤ adjoin F (j '' C))
    (ha : Algebra.IsAlgebraic E L) : Algebra.IsAlgebraic C K := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' k C
  have hx' : AlgebraicIndependent k (C.val ∘ x) := hx.1.map' Subtype.val_injective
  have h4 : adjoin F (j '' C) ≤ (algebraicClosure (adjoin F (range (j ∘ C.val ∘ x))) L).restrictScalars F := by
    refine adjoin_le_iff.2 ?_
    rintro _ ⟨c, hc, rfl⟩
    exact mem_algebraicClosure_iff.2 ((hx.isAlgebraic_field.isAlgebraic ⟨c, hc⟩).ringHom_of_comp_eq
      (((j.comp C.val : C →+* L).comp (algebraMap (adjoin k (range x)) C)).codRestrict (adjoin F (range (j ∘ C.val ∘ x)))
        fun b => adjoin.mono F _ _ (range_comp (j.comp C.val) x).ge (v797687 (j.comp C.val) _ _ b.2))
      (j.comp C.val : C →+* L) (RingHom.injective _) rfl)
  refine ⟨fun a => IsAlgebraic.tower_top_of_subalgebra_le (B := C.toSubalgebra)
    (Algebra.adjoin_le (range_subset_iff.2 fun i => (x i).2) : Algebra.adjoin k (range (C.val ∘ x)) ≤ _)
    (not_not.1 fun h => ((w969160 j hl hx').option_iff_transcendental (j a)).1 ?_ (isAlgebraic_adjoin_iff.1 ?_))⟩
  · convert w969160 j hl ((hx'.option_iff_transcendental a).2 h) using 2 with o
    cases o <;> rfl
  · exact ((ha.isAlgebraic (j a)).ringHom_of_comp_eq ((algebraMap E L).codRestrict
      (algebraicClosure (adjoin F (range (j ∘ C.val ∘ x))) L) fun b => h4 (hE b.2)) (RingHom.id L) (RingHom.injective _)
        rfl).restrictScalars _
end

open GT w955610 w740347.w196953.J
section
variable {k σ : Type} [Field k] [CharZero k] [Fintype σ] [DecidableEq σ] {K : ℕ → Type} [∀ j, Field (K j)] [∀ j, Algebra k (K j)]

lemma v105279 (hC : w870198) (hK : w942037) {U : Ultrafilter ℕ} {M F L : Type} [Field M] [Algebra k M] {π : (∀ j, K j) →ₐ[k] M}
    (hs : Function.Surjective π) (hπ : ∀ f g, π f = π g ↔ ∀ᶠ j in U, f j = g j) [Field F] [CharZero F] [Field L] [Algebra F L]
    [Algebra F M] (hF : ∀ s : F, ∃ t : ℕ → k, π (fun j => algebraMap k (K j) (t j)) = algebraMap F M s) (φ : L →ₐ[F] M)
    (z : ∀ j, Option σ → K j) (D : ∀ j, σ → Derivation k (K j) (K j)) (hD : ∀ j, w387038 (fun i => z j (some i)) (D j))
    (hz : ∀ j, adjoin k (range (z j)) = ⊤) (ξ : Option σ → L) (hξ : ∀ o, φ (ξ o) = π fun j => z j o)
    {D' : σ → Derivation F L L} (hD' : w387038 (fun i => ξ (some i)) D') {n e N : ℕ} {x : Fin n → L} {θ : L}
    (hM : w558391 F (fun i => ξ (some i)) (D' ·) x θ e N) : ∀ᶠ j in U, v080436 k (K j) e := by
  choose Δ hΔ using fun i => w983510 hπ hF hs fun j => D j i
  have := hD'.tb.isAlgebraic_field
  have hd : ∀ i a f, π f = φ a → π (fun j => D j i (f j)) = φ (D' i a) := fun i a f h => by
    have h1 : ∀ b, π (fun j => D j i (z j (some b))) = if i = b then 1 else 0 := fun b => by
      simp only [(hD _).dual]
      split_ifs
      exacts [map_one π, map_zero π]
    rw [← hΔ, h, v113546 hD'.dual φ (Δ i) a]
    simp only [hξ, hΔ, h1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  choose X hX using fun a => hs (φ (x a))
  obtain ⟨Θ, hΘ⟩ := hs (φ θ)
  obtain ⟨S, hS, h1, h2⟩ := star hF φ
  have w217862 : v657442 F x ≤ S fun j => v657442 k fun a => X a j := Submodule.span_le.2 (range_subset_iff.2 fun a =>
    (hS _ _).2 ⟨X a, hX a, fun j => Submodule.subset_span ⟨a, rfl⟩⟩)
  have hwr : w850611 F (D' ·) x ≤ S fun j => w850611 k (D j ·) fun a => X a j := Submodule.span_le.2 (range_subset_iff.2 fun J => by
    let A : Matrix (Option σ) (Option σ) (∀ j, K j) := .of fun a b j => a.elim (X (J b) j) fun a => D j a (X (J b) j)
    refine (hS _ _).2 ⟨A.det, ?_, fun j => Submodule.subset_span ⟨J, (RingHom.map_det (Pi.evalRingHom K j) A).symm⟩⟩
    rw [v778588, AlgHom.map_det, AlgHom.map_det]
    refine congrArg _ (Matrix.ext fun a b => ?_)
    cases a with
    | none => exact hX _
    | some a => exact hd a _ _ (hX _))
  have h3 : ∀ w : Fin (N + e * (Fintype.card σ + 1) + 1) → Fin n, ∀ᶠ j in U, Θ j * ∏ i, X (w i) j ∈
      (w850611 k (D j ·) fun a => X a j) ^ e * (v657442 k fun a => X a j) ^ N := fun w => by
    obtain ⟨f, h4, h5⟩ := (hS _ _).1 ((w395860 θ x _ _).1 (hM.cert.trans ((mul_le_mul' ((pow_le_pow_left' hwr e).trans (h2 _ e))
      ((pow_le_pow_left' w217862 N).trans (h2 _ N))).trans (h1 _ _))) w)
    filter_upwards [(hπ f (Θ * ∏ i, X (w i))).1 (by simp only [h4, map_mul, map_prod, hΘ, hX])] with j hj
    rw [Pi.mul_apply, Finset.prod_apply] at hj
    exact hj ▸ h5 j
  have h4 : ∀ o, ∀ᶠ j in U, z j o ∈ adjoin k (range fun a => X a j) := fun o => by
    obtain ⟨f, h4, h5⟩ := w793225 hπ (F := F) (φ : L →+* M) (fun j => adjoin k (range fun a => X a j)) (range x) (by
      rintro _ (⟨s, rfl⟩ | ⟨a, rfl⟩)
      · exact (hF s).elim fun t ht => ⟨_, ht.trans (φ.commutes s).symm, fun j => IntermediateField.algebraMap_mem _ _⟩
      · exact ⟨X a, hX a, fun j => subset_adjoin k _ ⟨a, rfl⟩⟩) (ξ o) (hM.top.ge mem_top)
    exact ((hπ _ _).1 (h4.trans (hξ o))).mono fun j hj => hj ▸ h5 j
  obtain ⟨a, ha⟩ := hM.mem (mem_insert _ _)
  choose b hb using fun i => hM.mem (mem_insert_of_mem _ ⟨i, rfl⟩)
  filter_upwards [eventually_all.2 h3, eventually_all.2 h4, (hπ (X a) 1).1 (by rw [hX, ha, map_one, map_one]),
    eventually_all.2 fun i => (hπ (X (b i)) _).1 ((hX _).trans ((congrArg φ (hb i)).trans (hξ _))),
    Ultrafilter.eventually_not.2 (mt (w302371 hπ Θ).2 (hΘ ▸ (map_ne_zero φ).2 hM.ne))] with j h5 w911673 h7 w376869 w004267
  have w754179 : adjoin k (range fun a => X a j) = ⊤ := top_le_iff.1 ((hz j).ge.trans (adjoin_le_iff.2 (range_subset_iff.2 w911673)))
  have w206190 : ∀ a, Θ j * X a j ∈ w392597 (D j) e := fun a' => by
    have h := (hC k (K j) (hD j).fg σ _ _ (hD j) n (fun a => X a j) (Θ j) e N ⟨insert_subset ⟨a, h7⟩
      (range_subset_iff.2 fun i => ⟨b i, w376869 i⟩), w754179, w004267, hM.pos, (w395860 _ _ _ _).2 h5⟩).2 1 0 (by simp) (Θ j * X a' j) (by
        simp only [w467740, pow_one, pow_zero, mul_one, zero_mul, Nat.sub_zero]
        exact Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) (Submodule.subset_span ⟨a', rfl⟩))
    rw [mul_one, add_zero] at h
    exact w106561.2 h
  have h12 : Θ j ∈ w392597 (D j) e := by simpa only [h7, Pi.one_apply, mul_one] using w206190 a
  exact (hK k (K j) (hD j).fg σ _ _ (hD j) e).2.2.2.1.2 ⟨(Submodule.ne_bot_iff _).2 ⟨_, h12, w004267⟩,
    w735673 _ (top_le_iff.1 (w754179.ge.trans (adjoin.mono _ _ _ (range_subset_iff.2 fun a =>
      ⟨_, w206190 a, _, h12, (mul_div_cancel_left₀ _ w004267).symm⟩))))⟩

lemma w079837 [IsAlgClosed k] (hR : w846000) (hS : w456900) (hO : w811516) (hC : w870198) (hA : w128749) (hK : w942037) (U : Ultrafilter ℕ) (e : ℕ)
    (z : ∀ j, Option σ → K j) (hz : ∀ j, adjoin k (range (z j)) = ⊤) (tb : ∀ j, IsTranscendenceBasis k fun i => z j (some i))
    (hP : ∀ j, ∃ P ≠ (0 : MvPolynomial _ k), P.totalDegree ≤ e ∧ aeval (z j) P = 0) (hg : ∀ j, w909576 k (K j)) :
    ∃ m > 0, ∀ᶠ j in U, v080436 k (K j) m := by
  choose P P0 w086616 w495851 using hP
  choose Q w828684 w955793 w196408 w333723 using fun j => w596128 (z j) (tb j).1 (P j) (P0 j) (w495851 j)
  obtain ⟨s, hs⟩ : ∃ s : Finset (Option σ →₀ ℕ), ∀ j, (Q j).support ⊆ s := ⟨(Finsupp.finite_of_degree_le e).toFinset,
    fun j α h => (Finite.mem_toFinset _).2 ((le_totalDegree h).trans ((w955793 j).trans (w086616 j)))⟩
  obtain ⟨T, hT⟩ := w317477 (k := k) s
  obtain ⟨M, _, _, π, w592866, hπ⟩ := w664113 k K U
  let c : s → M := fun α => π fun j => algebraMap k (K j) ((Q j).coeff α)
  let ξ : Option σ → M := fun o => π fun j => z j o
  have e1 : (fun t => π fun j => Sum.elim (algebraMap k (K j) ∘ fun α : s => (Q j).coeff α) (z j) t) = Sum.elim c ξ :=
    funext fun t => by cases t <;> rfl
  have h1 : aeval (Sum.elim c ξ) T = 0 := by
    rw [← e1, w264126, w302371 hπ]
    exact Eventually.of_forall fun j => ((hT _ _).2 _ (hs j)).trans (w196408 j)
  obtain ⟨r, hr, h2⟩ := hA k M s _ _ c ξ id
  obtain ⟨j, h3, h4⟩ := ((w355485 hπ fun j => Sum.elim (algebraMap k (K j) ∘ fun α : s => (Q j).coeff α) (z j)).and
    (Ultrafilter.eventually_not.2 fun h => hr ((w264126 (fun j => algebraMap k (K j) ∘ fun α : s => (Q j).coeff α) r).trans
      ((w302371 hπ _).2 h)))).exists
  rw [e1] at h3
  have gt : w909576 (adjoin k (range c)) (adjoin (adjoin k (range c)) (range ξ)) :=
    h2 (fun α => (Q j).coeff α) (K j) (z j) (fun h => h4 ((aeval_algebraMap_apply _ _ _).trans
      ((congrArg _ h).trans (map_zero _)))) h3 (fun x h A hA' => by
        obtain ⟨B, rfl⟩ := w333723 j A hA'
        exact Ideal.mul_mem_right _ _ (((hT k x).2 _ (hs j)).symm.trans (h h1)))
      (hS k k _ (K j) ⟨(RingHom.id (K j)).codRestrict _ fun a => (hz j).ge mem_top, fun _ => rfl⟩ (hg j)
        (w511741 _ (fg_adjoin_of_finite (finite_range _))) (w735673 _ (eq_top_iff.2 fun a _ => subset_adjoin k _ ⟨a.1, rfl⟩)))
  have hF : ∀ a : adjoin k (range c), ∃ t : ℕ → k, π (fun j => algebraMap k (K j) (t j)) = algebraMap _ M a := fun a => by
    obtain ⟨f, h5, w911673⟩ := w793225 hπ (F := k) (RingHom.id M) (fun _ => ⊥) (range c) (by
      rintro _ (⟨t, rfl⟩ | ⟨α, rfl⟩)
      · exact ⟨_, π.commutes t, fun j => IntermediateField.algebraMap_mem _ t⟩
      · exact ⟨_, rfl, fun j => IntermediateField.algebraMap_mem _ _⟩) a a.2
    choose t ht using fun j => mem_bot.1 (w911673 j)
    exact ⟨t, (congrArg π (funext ht)).trans h5⟩
  have hc : ∀ α, c α ∈ adjoin k (range c) := fun α => subset_adjoin k _ ⟨α, rfl⟩
  generalize adjoin k (range c) = F at gt hF hc
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let y : Option σ → adjoin F (range ξ) := fun o => ⟨ξ o, subset_adjoin F _ ⟨o, rfl⟩⟩
  have ty : IsTranscendenceBasis F fun i => y (some i) := by
    refine w533037 y (w981437 _ _ (congrArg _ (range_comp Subtype.val y).symm))
      (.of_comp (adjoin F (range ξ)).val (w542863 hπ hF (fun j i => z j (some i)) fun j => (tb j).1)) fun h => ?_
    have h5 := Fintype.linearIndependent_iff.1 (((w671177 _).1 (h.map' (f := (adjoin F (range ξ)).val)
      Subtype.val_injective)).comp (Subtype.val : s → _) Subtype.val_injective) (fun α => ⟨c α, hc α⟩)
      (((hT M ξ).1 c).symm.trans h1)
    obtain ⟨j, hj⟩ := (eventually_all.2 fun α => (w302371 hπ _).1 (congrArg Subtype.val (h5 α))).exists
    obtain ⟨α, hα⟩ := support_nonempty.2 (w828684 j)
    exact mem_support_iff.1 hα ((map_eq_zero _).1 (hj ⟨α, hs j hα⟩))
  obtain ⟨D', hD'⟩ := (hR F _ gt.1 σ _ ty).1.exists
  choose D hD using fun j => (hR k (K j) (hg j).1 σ _ (tb j)).1.exists
  obtain ⟨n, x, θ, m, N, hM⟩ := hO F _ gt.1 σ _ _ hD' gt
  exact ⟨m, hM.pos, v105279 hC hK w592866 hπ hF (adjoin F (range ξ)).val z D hD hz y (fun _ => rfl) hD' hM⟩
end

lemma w043498 (hR : w846000) (hS : w456900) (hT : w357598) (hK : w942037) (hX : w992987) {k K Ω : Type} [Field k] [CharZero k] [Field K] [Algebra k K]
    [Field Ω] [CharZero Ω] (f : k →+* Ω) {n e : ℕ} (z : Fin (n + 1) → K) (hz : adjoin k (range z) = ⊤)
    (hn : Algebra.trdeg k K = n) (hG : v775441 k K) (hP : ∃ P ≠ (0 : MvPolynomial _ k), P.totalDegree ≤ e ∧ aeval z P = 0)
    (hg : w909576 k K) : ∃ (L : Type) (_ : Field L) (_ : Algebra Ω L) (y : Option (Fin n) → L), adjoin Ω (range y) = ⊤ ∧
      (IsTranscendenceBasis Ω fun i => y (some i)) ∧ (∃ P ≠ (0 : MvPolynomial _ Ω), P.totalDegree ≤ e ∧ aeval y P = 0) ∧
        w909576 Ω L ∧ ∀ m, v080436 Ω L m → ∀ a > 0, v080436 k K (a * m) := by
  let _ := f.toAlgebra
  obtain ⟨P, P0, w086616, w495851⟩ := hP
  obtain ⟨ε, tb⟩ := w121142 z hz hn
  obtain ⟨L, _, _, _, _, j, hj⟩ := hT.2 k K hg.1 Ω
  have hl := (hT.1 k Ω L K j hg.1 hG hj).2.1
  have h1 : adjoin Ω (range fun o => j (z (ε o))) = ⊤ := top_le_iff.1 (hj.1.ge.trans (adjoin_le_iff.2 (range_subset_iff.2
    fun a => adjoin.mono Ω _ _ (by
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨ε.symm i, by simp only [Equiv.apply_symm_apply]⟩) (v797687 j _ a (hz.ge mem_top)))))
  have h2 : MvPolynomial.map (algebraMap k Ω) (rename ε.symm P) ≠ 0 := fun h => P0 (rename_injective _ ε.symm.injective
    (MvPolynomial.map_injective _ (algebraMap k Ω).injective (by rw [h, map_zero, map_zero])))
  have h3 : aeval (fun o => j (z (ε o))) (MvPolynomial.map (algebraMap k Ω) (rename ε.symm P)) = 0 := by
    rw [aeval_map_algebraMap, ← comp_aeval_apply, aeval_rename]
    simp only [Function.comp_def, Equiv.apply_symm_apply, w495851, map_zero]
  have w995763 := w533037 _ h1 (w969160 j hl tb.1) fun h => h2 (h.eq_zero_of_aeval_eq_zero _ h3)
  have fg := w077518 j hj.1 hg.1
  refine ⟨L, inferInstance, inferInstance, _, h1, w995763, ⟨_, h2, (Finset.sup_mono (support_map_subset _ _)).trans
    ((totalDegree_rename_le _ _).trans w086616), h3⟩, hS k Ω L K j hg fg (w735673 _ hj.1), fun m hm => ?_⟩
  obtain ⟨D, hD⟩ := (hR k K hg.1 _ _ tb).1.exists
  obtain ⟨D', hD'⟩ := (hR Ω L fg _ _ w995763).1.exists
  obtain ⟨h4, h5⟩ := (hK Ω L fg _ _ _ hD' m).2.2.2.1.1 hm
  rw [hX k Ω L K j hG hj _ _ D D' m hD hD'] at h4 h5
  have w911673 : w392597 D m ≠ ⊥ := fun h => h4 (by simp [h])
  obtain ⟨g, hg', w586492⟩ := (Submodule.ne_bot_iff _).1 w911673
  refine ((hK k K hg.1 _ _ _ hD m).2.2.2.2.1 ((hK k K hg.1 _ _ _ hD m).2.2.2.1.2
    ⟨w911673, w058046 j hl _ _ (adjoin_le_iff.2 ?_) h5⟩)).1
  have h7 : ∀ u ∈ Submodule.span Ω (j '' w392597 D m), u / j g ∈
      adjoin Ω (j '' adjoin k {a | ∃ g ∈ w392597 D m, ∃ g' ∈ w392597 D m, a = g / g'}) := fun u hu => by
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨x, hx, rfl⟩ := hx
      exact subset_adjoin Ω _ ⟨x / g, subset_adjoin k _ ⟨x, hx, g, hg', rfl⟩, map_div₀ j x g⟩
    | zero => exact (zero_div (j g)).symm ▸ zero_mem _
    | add x y _ _ hx hy => exact (add_div x y (j g)).symm ▸ add_mem hx hy
    | smul a x _ hx => exact (smul_div_assoc a x (j g)).symm ▸ IntermediateField.smul_mem _ hx
  rintro _ ⟨u, hu, u', hu', rfl⟩
  rw [← div_div_div_cancel_right₀ ((map_ne_zero j).2 w586492)]
  exact div_mem (h7 u hu) (h7 u' hu')

theorem w441847 (hR : w803620.w846000) (hS : w803620.w456900) (hT : w803620.w357598) (hO : w803620.w811516) (hC : w803620.w870198) (hA : w803620.w128749) (hK : w803620.w942037)
    (hX : w803620.w992987) : w803620.w089537 := by
  intro n e
  by_contra h
  simp only [not_exists, not_and, w046856, not_forall] at h
  choose k K _ _ _ _ z hz hn hG hP hg hL using fun j : ℕ => h j.factorial j.factorial_pos
  obtain ⟨Ω, _, _, _, f⟩ := v602423 k
  choose L _ _ y h1 h2 h3 h4 h5 using fun j => w043498 hR hS hT hK hX (f j).some (z j) (hz j) (hn j) (hG j) (hP j) (hg j)
  obtain ⟨m, hm, w911673⟩ := w079837 hR hS hO hC hA hK (hyperfilter ℕ) e y h1 h2 h3 h4
  obtain ⟨j, h7, w376869⟩ := (w911673.and (Nat.hyperfilter_le_atTop (eventually_ge_atTop m))).exists
  obtain ⟨a, ha⟩ := Nat.dvd_factorial hm w376869
  refine hL j ?_
  rw [ha, mul_comm]
  exact h5 j m h7 a (Nat.pos_of_ne_zero fun h0 => j.factorial_ne_zero (by rw [ha, h0, mul_zero]))

end w803620.w465195
