import Mathlib
import P.M63191
import P.M96892
import P.M15518
import P.M78420
set_option autoImplicit false
set_option linter.all false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
noncomputable section
namespace w581521.v169275
open Polynomial

theorem w906328 {f : ℂ[X]} (hf : f.Monic) {r : ℂ} (hr : f.eval r = 0) :
    ‖r‖ ≤ max 1 (∑ i ∈ Finset.range f.natDegree, ‖f.coeff i‖) := by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := max_lt_iff.1 hc
  set N := f.natDegree with w902749
  have hN : N ≠ 0 := by
    intro h0
    have : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf h0
    rw [this] at hr; simp at hr
  rw [eval_eq_sum_range, Finset.sum_range_succ] at hr
  have hl : f.coeff N = 1 := hf
  rw [hl, one_mul] at hr
  have key : r ^ N = -∑ i ∈ Finset.range N, f.coeff i * r ^ i := by linear_combination hr
  have hle : ‖r‖ ^ N ≤ (∑ i ∈ Finset.range N, ‖f.coeff i‖) * ‖r‖ ^ (N - 1) := by
    calc ‖r‖ ^ N = ‖r ^ N‖ := (norm_pow _ _).symm
    _ = ‖∑ i ∈ Finset.range N, f.coeff i * r ^ i‖ := by rw [key, norm_neg]
    _ ≤ ∑ i ∈ Finset.range N, ‖f.coeff i * r ^ i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range N, ‖f.coeff i‖ * ‖r‖ ^ (N - 1) := by
        apply Finset.sum_le_sum; intro i hi
        rw [norm_mul, norm_pow]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact pow_le_pow_right₀ h1.le (by have := Finset.mem_range.1 hi; omega)
    _ = _ := by rw [Finset.sum_mul]
  have hpos : 0 < ‖r‖ ^ (N - 1) := pow_pos (by linarith) _
  have hs : ‖r‖ ^ N = ‖r‖ * ‖r‖ ^ (N - 1) := by rw [← pow_succ']; congr 1; omega
  nlinarith [mul_lt_mul_of_pos_right h2 hpos]

theorem w058018 (t : ℂ) {δ : ℝ} (hδ : 0 ≤ δ) (s : Multiset ℂ) (h : ∀ a ∈ s, δ ≤ ‖t - a‖) :
    δ ^ Multiset.card s ≤ ‖(s.map fun a => t - a).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
    exact mul_le_mul (h a (Multiset.mem_cons_self _ _)) (ih fun b hb => h b (Multiset.mem_cons_of_mem hb))
      (by positivity) (norm_nonneg _)

theorem w354137 {f : ℂ[X]} (hf : f.Monic) (t : ℂ) {δ : ℝ} (hδ : 0 < δ)
    (h : ‖f.eval t‖ < δ ^ f.natDegree) : ∃ r, f.eval r = 0 ∧ ‖t - r‖ < δ := by
  by_contra hc
  push Not at hc
  have hp := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hf IsAlgClosed.card_roots_eq_natDegree
  have he : f.eval t = (f.roots.map fun a => t - a).prod := by
    conv_lhs => rw [← hp]
    rw [eval_multiset_prod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro a _; simp
  have h2 := w058018 t hδ.le f.roots fun a ha => hc a ((mem_roots hf.ne_zero).1 ha)
  rw [← he, IsAlgClosed.card_roots_eq_natDegree] at h2
  linarith

theorem w220729 {s : ℕ} (G : MvPolynomial (Fin s) ℂ) (hG : G ≠ 0) (a : Fin s → ℂ) {ε : ℝ}
    (hε : 0 < ε) : ∃ b, dist b a < ε ∧ MvPolynomial.eval b G ≠ 0 := by
  by_contra hc
  push Not at hc
  apply hG
  let f : Fin s → ℕ → ℂ := fun i k => a i + ((ε / ((k : ℝ) + 2) : ℝ) : ℂ)
  have w379032 : ∀ i, Function.Injective (f i) := by
    intro i k j hkj
    have h1 : (ε / ((k : ℝ) + 2) : ℝ) = ε / ((j : ℝ) + 2) := by
      have := add_left_cancel hkj
      exact_mod_cast this
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hj : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    rw [div_eq_div_iff hk.ne' hj.ne'] at h1
    have : (k : ℝ) = j := by nlinarith
    exact_mod_cast this
  refine MvPolynomial.funext_set (fun i => Set.range (f i)) (fun i => Set.infinite_range_of_injective (w379032 i)) ?_
  intro x hx
  rw [map_zero]
  apply hc
  rw [dist_pi_lt_iff hε]
  intro i
  obtain ⟨k, hk⟩ := hx i (Set.mem_univ _)
  rw [← hk]
  simp only [f, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
  have w053627 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  rw [abs_of_pos (div_pos hε w053627), div_lt_iff₀ w053627]
  nlinarith


theorem w538703 {R S : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [Algebra R S]
    (h : Function.Injective (algebraMap R S)) : Module.IsTorsionFree R S := by
  haveI : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).2 h
  infer_instance

theorem w218833 {R : Type} [CommRing R] (I : Ideal R) (f : R →+* ℂ) (hI : ∀ a, f a = 0 ↔ a ∈ I) :
    Function.Injective (Ideal.Quotient.lift I f fun a ha => (hI a).2 ha) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.lift_mk] at hx
  exact Ideal.Quotient.eq_zero_iff_mem.2 ((hI a).1 hx)

theorem w089233 {P A : Type} [CommRing P] [IsDomain P] [IsIntegrallyClosed P] [CommRing A] [IsDomain A]
    [Algebra P A] [Module.IsTorsionFree P A] [Algebra.IsIntegral P A] (ξ : A) (ψ : P →+* ℂ) (t : ℂ)
    (ht : (minpoly P ξ).eval₂ ψ t = 0) : ∃ φ : A →+* ℂ, φ.comp (algebraMap P A) = ψ ∧ φ ξ = t := by
  let e : P[X] →ₐ[P] A := Polynomial.aeval ξ
  letI iA : Algebra P[X] A := e.toRingHom.toAlgebra
  haveI : IsScalarTower P P[X] A := IsScalarTower.of_algebraMap_eq fun p => by
    change algebraMap P A p = e (algebraMap P P[X] p); rw [e.commutes]
  haveI : Algebra.IsIntegral P[X] A := ⟨fun a => (Algebra.IsIntegral.isIntegral (R := P) a).tower_top⟩
  let χ : P[X] →+* ℂ := Polynomial.eval₂RingHom ψ t
  haveI : (RingHom.ker χ).IsPrime := RingHom.ker_isPrime χ
  have hξ : IsIntegral P ξ := Algebra.IsIntegral.isIntegral ξ
  have hle : Ideal.under P[X] (⊥ : Ideal A) ≤ RingHom.ker χ := by
    intro p hp
    have hp' : Polynomial.aeval ξ p = 0 := by
      have : algebraMap P[X] A p ∈ (⊥ : Ideal A) := hp
      exact (Ideal.mem_bot).1 this
    obtain ⟨q, rfl⟩ := minpoly.isIntegrallyClosed_dvd hξ hp'
    rw [RingHom.mem_ker, map_mul]
    change (minpoly P ξ).eval₂ ψ t * _ = 0
    rw [ht, zero_mul]
  obtain ⟨Q, -, hQp, hQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker χ) (⊥ : Ideal A) hle
  let R' := P[X] ⧸ Ideal.under P[X] Q
  have hmem : ∀ a, χ a = 0 ↔ a ∈ Ideal.under P[X] Q := fun a => by rw [hQ]; exact RingHom.mem_ker.symm
  let j : R' →+* ℂ := Ideal.Quotient.lift _ χ fun a ha => (hmem a).2 ha
  have w253639 : Function.Injective j := w218833 _ χ hmem
  letI : Algebra R' ℂ := j.toAlgebra
  haveI : (Ideal.under P[X] Q).IsPrime := Ideal.comap_isPrime _ _
  haveI : IsDomain R' := Ideal.Quotient.isDomain _
  haveI : IsDomain (A ⧸ Q) := Ideal.Quotient.isDomain _
  haveI : Module.IsTorsionFree R' ℂ := w538703 w253639
  haveI : Module.IsTorsionFree R' (A ⧸ Q) := w538703 Ideal.algebraMap_quotient_injective
  haveI : Algebra.IsAlgebraic R' (A ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  let L : A ⧸ Q →ₐ[R'] ℂ := IsAlgClosed.lift
  have key : ∀ p : P[X], L (Ideal.Quotient.mk Q (algebraMap P[X] A p)) = χ p := fun p => by
    have : Ideal.Quotient.mk Q (algebraMap P[X] A p) = algebraMap R' (A ⧸ Q) (Ideal.Quotient.mk _ p) := rfl
    rw [this, L.commutes]
    rfl
  refine ⟨L.toRingHom.comp (Ideal.Quotient.mk Q), ?_, ?_⟩
  · ext p
    have h1 : algebraMap P A p = algebraMap P[X] A (Polynomial.C p) := by
      change _ = e (Polynomial.C p); rw [Polynomial.aeval_C]
    simp only [RingHom.comp_apply]
    rw [h1]
    change L (Ideal.Quotient.mk Q (algebraMap P[X] A (Polynomial.C p))) = ψ p
    rw [key]; simp [χ]
  · have h1 : ξ = algebraMap P[X] A Polynomial.X := by
      change _ = e Polynomial.X; rw [Polynomial.aeval_X]
    change L (Ideal.Quotient.mk Q ξ) = t
    rw [h1, key]; simp [χ]


theorem w870952 {κ : Type} [Fintype κ] (F : Set (κ → ℂ)) (hF : F.Finite) :
    ∃ c : κ → ℕ, ∀ v ∈ F, ∀ v' ∈ F, ∑ i, (c i : ℂ) * v i = ∑ i, (c i : ℂ) * v' i → v = v' := by
  classical
  let e := Fintype.equivFin κ
  let w455305 : (κ → ℂ) → ℂ[X] := fun d => ∑ i, C (d i) * X ^ (e i : ℕ)
  have w920755 : ∀ d : κ → ℂ, d ≠ 0 → w455305 d ≠ 0 := by
    intro d hd h0
    apply hd; funext i
    have := congrArg (fun q => q.coeff (e i : ℕ)) h0
    simp only [w455305, finset_sum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
    rw [Finset.sum_eq_single i] at this
    · simpa using this
    · intro j _ hj; rw [if_neg]; intro h; exact hj (e.injective (Fin.ext h.symm))
    · simp
  let S : Finset ((κ → ℂ) × (κ → ℂ)) := (hF.prod hF).toFinset.filter (fun p => p.1 ≠ p.2)
  let w757149 : Set ℕ := ⋃ p ∈ S, {t : ℕ | (w455305 (p.1 - p.2)).eval (t : ℂ) = 0}
  have w373821 : w757149.Finite := by
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun p hp => ?_
    have hp' : p.1 - p.2 ≠ 0 := sub_ne_zero.2 (Finset.mem_filter.1 hp).2
    refine (Set.Finite.preimage (Nat.cast_injective.injOn) (w455305 (p.1 - p.2)).roots.toFinset.finite_toSet).subset ?_
    intro t ht
    simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset]
    exact (mem_roots (w920755 _ hp')).2 ht
  obtain ⟨M, hM⟩ := w373821.bddAbove
  have ht : M + 1 ∉ w757149 := fun h => by have := hM h; omega
  refine ⟨fun i => (M + 1) ^ (e i : ℕ), fun v w573381 v' hv' h => ?_⟩
  by_contra w713276
  apply ht
  simp only [w757149, Set.mem_iUnion]
  refine ⟨(v, v'), ?_, ?_⟩
  · simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_prod]
    exact ⟨⟨w573381, hv'⟩, w713276⟩
  · simp only [Set.mem_setOf_eq, w455305, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X, Pi.sub_apply]
    have h' := h
    push_cast at h'
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h'
    rw [← h']
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring

theorem w829994 {P A : Type} [CommRing P] [IsDomain P] [IsIntegrallyClosed P] [CommRing A] [IsDomain A]
    [Algebra P A] [Module.IsTorsionFree P A] [Algebra.IsIntegral P A] (g : A) (hg : g ≠ 0) :
    ∃ g₀ : P, g₀ ≠ 0 ∧ ∃ h : A, algebraMap P A g₀ = g * h := by
  have hi : IsIntegral P g := Algebra.IsIntegral.isIntegral g
  have hm : (minpoly P g).Monic := minpoly.monic hi
  refine ⟨(minpoly P g).coeff 0, ?_, -(aeval g (minpoly P g).divX), ?_⟩
  · intro h0
    obtain ⟨q, hq⟩ := X_dvd_iff.2 h0
    have w190203 : aeval g q = 0 := by
      have := minpoly.aeval P g
      rw [hq, map_mul, aeval_X] at this
      exact (mul_eq_zero.1 this).resolve_left hg
    have hd := minpoly.isIntegrallyClosed_dvd hi w190203
    have w675390 : q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hq
      exact hm.ne_zero hq
    have h1 := natDegree_le_of_dvd hd w675390
    have h2 : (minpoly P g).natDegree = q.natDegree + 1 := by
      rw [hq, natDegree_mul X_ne_zero w675390, natDegree_X]; ring
    omega
  · have h1 := congrArg (aeval g) (divX_mul_X_add (minpoly P g))
    rw [minpoly.aeval] at h1
    simp only [map_add, map_mul, aeval_X, aeval_C] at h1
    linear_combination h1

theorem w699991 {P A : Type} [CommRing P] [CommRing A] [Algebra P A] (φ : A →+* ℂ) (x : A) (p : P[X])
    (h : aeval x p = 0) : (p.map (φ.comp (algebraMap P A))).eval (φ x) = 0 := by
  rw [eval_map, ← Polynomial.hom_eval₂, ← aeval_def, h, map_zero]


theorem w880710 {K A : Type} [Field K] [Algebra K ℂ] [CommRing A] [IsDomain A] [Algebra K A]
    {κ : Type} [Fintype κ] (z : κ → A) (hz : Algebra.adjoin K (Set.range z) = ⊤)
    (φ₀ : A →ₐ[K] ℂ) (g : A) (hg : g ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : A →ₐ[K] ℂ, φ g ≠ 0 ∧ ∀ i, ‖φ (z i) - φ₀ (z i)‖ < ε := by
  classical
  have hsurj : Function.Surjective (MvPolynomial.aeval z : MvPolynomial κ K →ₐ[K] A) := by
    intro x
    have : x ∈ Algebra.adjoin K (Set.range z) := hz ▸ Algebra.mem_top
    rw [← MvPolynomial.aeval_range] at this
    exact this
  haveI : Algebra.FiniteType K A := ⟨⟨Finset.univ.image z, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hz]⟩⟩
  obtain ⟨s, w684781, ginj, w776307⟩ := exists_finite_inj_algHom_of_fg K A
  letI : Algebra (MvPolynomial (Fin s) K) A := w684781.toRingHom.toAlgebra
  haveI : IsScalarTower K (MvPolynomial (Fin s) K) A := IsScalarTower.of_algebraMap_eq fun k => (w684781.commutes k).symm
  haveI : Module.Finite (MvPolynomial (Fin s) K) A := w776307
  haveI : Module.IsTorsionFree (MvPolynomial (Fin s) K) A := w538703 ginj
  let ψ : (Fin s → ℂ) → MvPolynomial (Fin s) K →+* ℂ := fun b => MvPolynomial.eval₂Hom (algebraMap K ℂ) b
  have w225531 : ∀ b (k : K), ψ b (MvPolynomial.C k) = algebraMap K ℂ k := fun b k => MvPolynomial.eval₂Hom_C _ _ _
  have w727592 : ∀ b (j : Fin s), ψ b (MvPolynomial.X j) = b j := fun b j => MvPolynomial.eval₂Hom_X' _ _ _
  have hcont : ∀ p : MvPolynomial (Fin s) K, Continuous fun b => ψ b p := fun p => by
    have : (fun b => ψ b p) = fun b => MvPolynomial.eval b (MvPolynomial.map (algebraMap K ℂ) p) := by
      funext b; rw [MvPolynomial.eval_map]; rfl
    rw [this]; exact MvPolynomial.continuous_eval _
  have hKA : ∀ k : K, algebraMap K A k = algebraMap (MvPolynomial (Fin s) K) A (MvPolynomial.C k) := fun k =>
    IsScalarTower.algebraMap_apply K (MvPolynomial (Fin s) K) A k
  have hcomm : ∀ (b : Fin s → ℂ) (φ : A →+* ℂ), φ.comp (algebraMap (MvPolynomial (Fin s) K) A) = ψ b →
      ∀ k, φ (algebraMap K A k) = algebraMap K ℂ k := by
    intro b φ hφ k
    rw [hKA, ← RingHom.comp_apply, hφ, w225531]
  let toK : ∀ (b : Fin s → ℂ) (φ : A →+* ℂ), φ.comp (algebraMap (MvPolynomial (Fin s) K) A) = ψ b → A →ₐ[K] ℂ :=
    fun b φ hφ => AlgHom.mk φ (hcomm b φ hφ)
  let a : Fin s → ℂ := fun j => φ₀ (algebraMap (MvPolynomial (Fin s) K) A (MvPolynomial.X j))
  have w293929 : φ₀.toRingHom.comp (algebraMap (MvPolynomial (Fin s) K) A) = ψ a := by
    apply MvPolynomial.ringHom_ext
    · intro k
      rw [RingHom.comp_apply, w225531, ← hKA]
      exact φ₀.commutes k
    · intro j
      rw [RingHom.comp_apply, w727592]
      rfl
  obtain ⟨g₀, hg₀, hgh, w566702⟩ := w829994 (P := MvPolynomial (Fin s) K) g hg
  let F : Set (κ → ℂ) := {v | ∃ φ : A →+* ℂ, φ.comp (algebraMap (MvPolynomial (Fin s) K) A) = ψ a ∧ v = fun i => φ (z i)}
  have w549770 : F.Finite := by
    refine (Set.Finite.pi (t := fun i => {r : ℂ | ((minpoly (MvPolynomial (Fin s) K) (z i)).map (ψ a)).eval r = 0})
      fun i => ?_).subset ?_
    · exact Polynomial.finite_setOf_isRoot
        ((minpoly.monic (Algebra.IsIntegral.isIntegral (z i))).map (ψ a)).ne_zero
    · rintro v ⟨φ, hφ, rfl⟩ i -
      have := w699991 φ (z i) _ (minpoly.aeval (MvPolynomial (Fin s) K) (z i))
      rw [hφ] at this
      exact this
  obtain ⟨c, hc⟩ := w870952 F w549770
  let ξ : A := ∑ i, (c i : A) * z i
  have w378971 : ∀ φ : A →+* ℂ, φ ξ = ∑ i, (c i : ℂ) * φ (z i) := fun φ => by
    simp only [ξ, map_sum, map_mul, map_natCast]
  have w833242 : IsIntegral (MvPolynomial (Fin s) K) ξ := Algebra.IsIntegral.isIntegral ξ
  let μ := minpoly (MvPolynomial (Fin s) K) ξ
  have hμ : μ.Monic := minpoly.monic w833242
  set N := μ.natDegree with hN
  let t₀ := φ₀ ξ
  let E : (Fin s → ℂ) → ℂ := fun b => (μ.map (ψ b)).eval t₀
  have hE : Continuous E := by
    have : E = fun b => ∑ i ∈ Finset.range (μ.natDegree + 1), ψ b (μ.coeff i) * t₀ ^ i := by
      funext b; simp only [E, eval_map, eval₂_eq_sum_range]
    rw [this]
    exact continuous_finset_sum _ fun i _ => (hcont _).mul continuous_const
  have w686179 : E a = 0 := by
    have := w699991 φ₀.toRingHom ξ μ (minpoly.aeval _ ξ)
    rw [w293929] at this
    exact this
  have w424931 : ∀ n : ℕ, ∃ b : Fin s → ℂ, ∃ t : ℂ, ∃ φ : A →+* ℂ, dist b a < 1 / ((n : ℝ) + 1) ∧ ψ b g₀ ≠ 0 ∧
      ‖t₀ - t‖ < 1 / ((n : ℝ) + 1) ∧ φ.comp (algebraMap (MvPolynomial (Fin s) K) A) = ψ b ∧ φ ξ = t := by
    intro n
    have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨η, hη, w661533⟩ := Metric.continuous_iff.1 hE a _ (pow_pos hδ N)
    have hG : MvPolynomial.map (algebraMap K ℂ) g₀ ≠ 0 := fun h0 =>
      hg₀ (MvPolynomial.map_injective _ (algebraMap K ℂ).injective (by rw [h0, map_zero]))
    obtain ⟨b, hb, hbg⟩ := w220729 _ hG a (lt_min hη hδ)
    have w639603 : ‖(μ.map (ψ b)).eval t₀‖ < (1 / ((n : ℝ) + 1)) ^ (μ.map (ψ b)).natDegree := by
      have := w661533 b (lt_of_lt_of_le hb (min_le_left _ _))
      rw [dist_eq_norm, w686179, sub_zero] at this
      rwa [hμ.natDegree_map]
    obtain ⟨r, hr, w098450⟩ := w354137 (hμ.map (ψ b)) t₀ hδ w639603
    obtain ⟨φ, hφ, w564164⟩ := w089233 ξ (ψ b) r (by rw [← eval_map]; exact hr)
    refine ⟨b, r, φ, lt_of_lt_of_le hb (min_le_right _ _), ?_, w098450, hφ, w564164⟩
    rw [MvPolynomial.eval_map] at hbg
    exact hbg
  choose b t φ hb hbg ht hφ w564164 using w424931
  have w700477 : ∀ i, ∃ C : ℝ, ∀ n, ‖φ n (z i)‖ ≤ C := by
    intro i
    let q := minpoly (MvPolynomial (Fin s) K) (z i)
    have hq : q.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral (z i))
    let B : (Fin s → ℂ) → ℝ := fun b' => ∑ j ∈ Finset.range q.natDegree, ‖ψ b' (q.coeff j)‖
    have hB : Continuous B := continuous_finset_sum _ fun j _ => (hcont _).norm
    obtain ⟨C, hC⟩ := (isCompact_closedBall a 1).exists_bound_of_continuousOn hB.continuousOn
    refine ⟨max 1 C, fun n => ?_⟩
    have hr := w699991 (φ n) (z i) q (minpoly.aeval _ (z i))
    rw [hφ n] at hr
    have h1 := w906328 (hq.map (ψ (b n))) hr
    rw [hq.natDegree_map] at h1
    simp only [coeff_map] at h1
    refine h1.trans (max_le_max le_rfl ?_)
    have hm : b n ∈ Metric.closedBall a 1 := by
      rw [Metric.mem_closedBall]
      refine (hb n).le.trans ?_
      rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    have := hC _ hm
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  choose C hC using w700477
  let R : ℝ := ∑ i, |C i|
  have hR : ∀ n, (fun i => φ n (z i)) ∈ Metric.closedBall (0 : κ → ℂ) R := by
    intro n
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)]
    intro i
    exact (hC i n).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |C i|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)))
  obtain ⟨v', -, σ, hσ, hlim⟩ := (isCompact_closedBall (0 : κ → ℂ) R).tendsto_subseq hR
  have w740289 : Filter.Tendsto (fun n : ℕ => 1 / ((σ n : ℝ) + 1)) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    have : (n : ℝ) ≤ σ n := by exact_mod_cast hσ.id_le n
    gcongr
  have hbl : Filter.Tendsto (fun n => b (σ n)) Filter.atTop (nhds a) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun n => dist_nonneg) (fun n => (hb (σ n)).le) w740289)
  have w326185 : Filter.Tendsto (fun n => t (σ n)) Filter.atTop (nhds t₀) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun n => dist_nonneg) (fun n => ?_) w740289)
    rw [dist_comm, dist_eq_norm]; exact (ht (σ n)).le
  have w721131 : ∀ i, Filter.Tendsto (fun n => φ (σ n) (z i)) Filter.atTop (nhds (v' i)) := fun i =>
    ((continuous_apply i).tendsto v').comp hlim
  have w372025 : ∀ (w : MvPolynomial κ K), Filter.Tendsto (fun n => φ (σ n) (MvPolynomial.aeval z w)) Filter.atTop
      (nhds (MvPolynomial.aeval v' w)) := by
    intro w
    have e1 : ∀ n, φ (σ n) (MvPolynomial.aeval z w) = MvPolynomial.eval (fun i => φ (σ n) (z i))
        (MvPolynomial.map (algebraMap K ℂ) w) := fun n => by
      have := DFunLike.congr_fun (MvPolynomial.comp_aeval (R := K) z (toK (b (σ n)) (φ (σ n)) (hφ (σ n)))) w
      simp only [AlgHom.comp_apply] at this
      rw [MvPolynomial.eval_map]
      exact this.trans rfl
    have e2 : MvPolynomial.aeval v' w = MvPolynomial.eval v' (MvPolynomial.map (algebraMap K ℂ) w) := by
      rw [MvPolynomial.eval_map]; rfl
    simp only [e1, e2]
    exact ((MvPolynomial.continuous_eval _).tendsto v').comp hlim
  have w441061 : ∀ w ∈ RingHom.ker (MvPolynomial.aeval z : MvPolynomial κ K →ₐ[K] A),
      (MvPolynomial.aeval v' : MvPolynomial κ K →ₐ[K] ℂ) w = 0 := by
    intro w hw
    rw [RingHom.mem_ker] at hw
    have := w372025 w
    simp only [hw, map_zero] at this
    exact tendsto_nhds_unique this tendsto_const_nhds
  let e := Ideal.quotientKerAlgEquivOfSurjective hsurj
  let φs : A →ₐ[K] ℂ := (Ideal.Quotient.liftₐ _ (MvPolynomial.aeval v') w441061).comp e.symm.toAlgHom
  have w398641 : ∀ w, φs (MvPolynomial.aeval z w) = MvPolynomial.aeval v' w := fun w => by
    have : e.symm (MvPolynomial.aeval z w) = Ideal.Quotient.mk _ w := by
      rw [AlgEquiv.symm_apply_eq]; rfl
    change (Ideal.Quotient.liftₐ _ (MvPolynomial.aeval v') w441061) (e.symm (MvPolynomial.aeval z w)) = _
    rw [this]
    rfl
  have w202459 : ∀ i, φs (z i) = v' i := fun i => by
    have := w398641 (MvPolynomial.X i); rwa [MvPolynomial.aeval_X, MvPolynomial.aeval_X] at this
  have w080318 : v' ∈ F := by
    refine ⟨φs.toRingHom, ?_, funext fun i => (w202459 i).symm⟩
    apply MvPolynomial.ringHom_ext
    · intro k
      rw [RingHom.comp_apply, w225531, ← hKA]
      exact φs.commutes k
    · intro j
      rw [RingHom.comp_apply, w727592]
      obtain ⟨w, hw⟩ := hsurj (algebraMap (MvPolynomial (Fin s) K) A (MvPolynomial.X j))
      change φs _ = _
      rw [← hw, w398641]
      have h1 := w372025 w
      have h2 : (fun n => φ (σ n) (MvPolynomial.aeval z w)) = fun n => b (σ n) j := by
        funext n; rw [hw, ← RingHom.comp_apply, hφ, w727592]
      rw [h2] at h1
      exact tendsto_nhds_unique h1 (((continuous_apply j).tendsto a).comp hbl)
  have w036517 : (fun i => φ₀ (z i)) ∈ F := ⟨φ₀.toRingHom, w293929, rfl⟩
  have hsum : ∑ i, (c i : ℂ) * v' i = ∑ i, (c i : ℂ) * φ₀ (z i) := by
    have h1 : Filter.Tendsto (fun n => φ (σ n) ξ) Filter.atTop (nhds (∑ i, (c i : ℂ) * v' i)) := by
      simp only [w378971]
      exact tendsto_finsetSum _ fun i _ => (w721131 i).const_mul _
    have h2 : (fun n => φ (σ n) ξ) = fun n => t (σ n) := funext fun n => w564164 _
    rw [h2] at h1
    rw [tendsto_nhds_unique h1 w326185]
    exact w378971 φ₀.toRingHom
  have w726213 : v' = fun i => φ₀ (z i) := hc v' w080318 _ w036517 hsum
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.1 hlim ε hε
  refine ⟨toK (b (σ n₀)) (φ (σ n₀)) (hφ _), ?_, fun i => ?_⟩
  · intro h0
    apply hbg (σ n₀)
    rw [← hφ (σ n₀), RingHom.comp_apply, w566702, map_mul]
    change φ (σ n₀) g * _ = 0
    have : φ (σ n₀) g = 0 := h0
    rw [this, zero_mul]
  · have := hn₀ n₀ le_rfl
    rw [w726213] at this
    have h2 := (dist_le_pi_dist (fun i => φ (σ n₀) (z i)) (fun i => φ₀ (z i)) i).trans_lt this
    rw [dist_eq_norm] at h2
    exact h2


theorem w409945 {κ k : Type} [Fintype κ] [Field k] [Algebra k ℂ] (I : Ideal (MvPolynomial κ k))
    (χ : Finset (κ →₀ ℕ))
    (h : ∀ w : κ → ℂ, (∀ p ∈ I, MvPolynomial.aeval w p = 0) →
      (∀ c ∈ χ, MvPolynomial.aeval w (MvPolynomial.monomial c (1 : k)) = 0) → w = 0)
    (i : κ) : ∃ (N : ℕ) (b : (κ →₀ ℕ) → MvPolynomial κ k),
      MvPolynomial.X i ^ N - ∑ c ∈ χ, b c * MvPolynomial.monomial c 1 ∈ I := by
  classical
  let f : χ → MvPolynomial κ k := fun c => MvPolynomial.monomial c.1 1
  let J := I ⊔ Ideal.span (Set.range f)
  have hX : MvPolynomial.X i ∈ MvPolynomial.vanishingIdeal k (MvPolynomial.zeroLocus ℂ J) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro w hw
    rw [MvPolynomial.mem_zeroLocus_iff] at hw
    have hw0 : w = 0 := h w (fun p hp => by rw [MvPolynomial.aeval_def]; exact hw p (Ideal.mem_sup_left hp))
      (fun c hc => by
        rw [MvPolynomial.aeval_def]
        exact hw _ (Ideal.mem_sup_right (Ideal.subset_span ⟨⟨c, hc⟩, rfl⟩)))
    rw [hw0]; simp
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hX
  obtain ⟨N, hN⟩ := hX
  obtain ⟨y, hy, u, hu, w003997⟩ := Submodule.mem_sup.1 hN
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hu
  refine ⟨N, fun c => if hc : c ∈ χ then a ⟨c, hc⟩ else 0, ?_⟩
  have : ∑ c ∈ χ, (if hc : c ∈ χ then a ⟨c, hc⟩ else 0) * MvPolynomial.monomial c 1 = u := by
    rw [← ha, ← Finset.sum_coe_sort χ]
    apply Finset.sum_congr rfl
    intro c _
    rw [dif_pos c.2, smul_eq_mul]
  rw [this, ← w003997, add_sub_cancel_right]
  exact hy

theorem w240774 (V : ValuationSubring ℂ) {p : ℕ} (hp : p.Prime) (hV : V.valuation p < 1) (y : ℤ)
    (hy : ¬ (p : ℤ) ∣ y) : V.valuation (y : ℂ) = 1 := by
  have hle : ∀ n : ℤ, V.valuation (n : ℂ) ≤ 1 := fun n => (V.valuation_le_one_iff _).2 (intCast_mem V n)
  refine le_antisymm (hle y) ?_
  by_contra hlt
  push Not at hlt
  have hcop : IsCoprime (p : ℤ) y := (Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 hy
  obtain ⟨u, w, huw⟩ := hcop
  have hp' : V.valuation ((p : ℤ) : ℂ) < 1 := by exact_mod_cast hV
  have : V.valuation ((u * p + w * y : ℤ) : ℂ) < 1 := by
    push_cast
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (hle u)) (by exact_mod_cast hp')
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (hle w)) hlt
  rw [huw] at this
  simp at this

theorem w712933 (q : ℂ) (hq : IsAlgebraic ℚ q) : ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ →
    ∀ V : ValuationSubring ℂ, V.valuation p < 1 → q ∈ V := by
  have hz : IsAlgebraic ℤ q := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 hq
  obtain ⟨y, hy0, hyi⟩ := hz.exists_integral_multiple
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy0, fun p hp w237598 V hV => ?_⟩
  have hyV : V.valuation (y : ℂ) = 1 := w240774 V hp hV y fun h => w237598 (Int.natCast_dvd.1 h)
  have hint : IsIntegral V (y • q) := hyi.tower_top
  have hmem : y • q ∈ V := by
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
    rw [← hr]; exact r.2
  rw [← V.valuation_le_one_iff] at hmem ⊢
  rw [zsmul_eq_mul, map_mul, hyV, one_mul] at hmem
  exact hmem


open Matrix w581521.w397618 w581521.w397618.w534253
open w933418 (w940399 Eqv v261831 w014786 w524132 w277309 v083616 v159054)

theorem w501663 (D : w063846) (v : w295602 D.n ℤ) :
    ad D.L ℚ (w684624 v) = (Int.castRingHom ℚ).mapMatrix (ad D.L ℤ v) := by
  ext i j
  simp only [w581521.ad, w684624, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Int.cast_id, eq_intCast]
  push_cast
  rfl

theorem w801431 {D : w063846} {𝔱 : w508236 D.n} (h : w014786 D.y₀ 𝔱 ⊤) (c : D.w498032) : c.m = 0 := by
  by_contra hm
  let j : Fin c.m := ⟨0, Nat.pos_of_ne_zero hm⟩
  have hnil : IsNilpotent (ad D.L ℚ (w684624 (c.N j))) := by
    refine ⟨3, ?_⟩
    rw [w501663, ← map_pow, pow_succ, pow_two, (c.w067924 j j j).2, map_zero]
  have h0 := h.2.2.2 (w684624 (c.N j)) Submodule.mem_top hnil
  have : c.N j = 0 := funext fun i => by
    have := congrFun h0 i
    simpa [w684624] using this
  exact c.ind.ne_zero j this

theorem w913189 {D : w063846} (c : D.w498032) (h : c.m = 0) : c.set ⊆ c.K := by
  rintro y ⟨t, -, x, hx, w351038⟩
  haveI : IsEmpty (Fin c.m) := by rw [h]; infer_instance
  have hz : c.w366591 (fun j => Complex.I * t j) = 0 := by simp [w063846.w498032.w366591]
  rw [hz] at w351038
  obtain ⟨w793224, w618899⟩ := w351038
  have he : D.e2 0 = 1 := by simp [w063846.e2, w581521.ad]
  rw [he, Matrix.one_mulVec] at w618899
  suffices w579870 : y - x = 0 by rw [sub_eq_zero] at w579870; rw [w579870]; exact hx
  have hd : v337716 y - v337716 x = v337716 (y - x) := by funext i; simp [v337716]
  rw [hd] at w618899
  have hA : ∀ v : w295602 D.n ℝ, D.w046811 y *ᵥ v337716 v = v337716 (ad D.L ℝ y *ᵥ v) := fun v => w581521.v783488.w851393.w362187 y v
  have w501293 : D.v132842 y *ᵥ v337716 (y - x) = -((2:ℂ)⁻¹ • (Complex.I • v337716 (ad D.L ℝ y *ᵥ (y - x)) +
      v337716 (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (y - x))))) := by
    simp only [w063846.v132842, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec, pow_two,
      ← Matrix.mulVec_mulVec, hA]
  rw [w501293] at w618899
  have h1 : ad D.L ℝ y *ᵥ (y - x) = 0 := funext fun i => by
    have := congrArg (fun v => (v i).im) w618899
    simp [v337716] at this
    simpa using this
  rw [h1] at w618899
  funext i
  have := congrArg (fun v => (v i).re) w618899
  simp [v337716] at this
  first
  | simpa using this.symm
  | simpa using this
  | (simp only [Pi.zero_apply, Pi.sub_apply]; linarith)

theorem w628601 (D : w063846) {κ : Type} (θ : w295602 D.n ℝ → κ → ℂ) (w938110 : ∀ i, (fun y => θ y i) ∈ D.w414667) :
    ContinuousOn θ D.X := by
  have w734129 : ContinuousOn (D.co D.y₀) D.X := fun y hy =>
    (w581521.v783488.w690583.w360852 w581521.L.w764984 w581521.L.w926741 w581521.v783488.w851393.w347119 hy).continuousAt.continuousWithinAt
  refine continuousOn_pi.2 fun i => ?_
  obtain ⟨⟨φ, hφ, w063781⟩, -⟩ := w938110 i
  exact (hφ.continuousOn.comp w734129 (Set.mapsTo_image _ _)).congr fun y hy => w063781 y hy


theorem w099508 {D : w063846} {𝔱 : w508236 D.n} {C : D.v410370} {M : ℕ} {T : w534253} {o : w057085 T D} {m : T.w558391}
    (w313416 : One D 𝔱) (hM : 0 < M) (h3 : 3 ∣ M) (hIs : Is o 1 C M m) (w : m.κ → ℂ) (hw0 : w ≠ 0)
    (hwr : ∀ P : MvPolynomial m.κ w340002, MvPolynomial.aeval m.z P = 0 → MvPolynomial.aeval w P = 0) :
    ∃ c ∈ m.χ, ∀ i ∈ c.support, w i ≠ 0 := by
  classical
  let I := RingHom.ker (MvPolynomial.aeval m.z : MvPolynomial m.κ w340002 →ₐ[w340002] T.R)
  haveI : I.IsPrime := RingHom.ker_isPrime _
  haveI : IsDomain (MvPolynomial m.κ w340002 ⧸ I) := Ideal.Quotient.isDomain I
  let z' : m.κ → MvPolynomial m.κ w340002 ⧸ I := fun i => Ideal.Quotient.mk I (MvPolynomial.X i)
  have w062960 : ∀ P, MvPolynomial.aeval z' P = Ideal.Quotient.mk I P := fun P => by
    have := DFunLike.congr_fun (MvPolynomial.comp_aeval (R := w340002) (MvPolynomial.X (σ := m.κ) (R := w340002))
      (Ideal.Quotient.mkₐ w340002 I)) P
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X_left_apply] at this
    exact this.symm
  have hz' : Algebra.adjoin w340002 (Set.range z') = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval, eq_top_iff]
    intro a _
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨P, w062960 P⟩
  have w441061 : ∀ P ∈ I, (MvPolynomial.aeval w : MvPolynomial m.κ w340002 →ₐ[w340002] ℂ) P = 0 := fun P hP => hwr P hP
  let φ₀ : (MvPolynomial m.κ w340002 ⧸ I) →ₐ[w340002] ℂ := Ideal.Quotient.liftₐ I (MvPolynomial.aeval w) w441061
  have hφ₀ : ∀ i, φ₀ (z' i) = w i := fun i => by
    show (MvPolynomial.aeval w) (MvPolynomial.X i) = w i
    exact MvPolynomial.aeval_X _ _
  have w000881 : ∀ (x : T.X) (P : MvPolynomial m.κ w340002), T.ev x (MvPolynomial.aeval m.z P) =
      MvPolynomial.aeval (fun i => T.ev x (m.z i)) P := fun x P =>
    DFunLike.congr_fun (MvPolynomial.comp_aeval (R := w340002) m.z (T.ev x)) P
  have w295639 : ∀ (u : m.κ → ℂ) (c : m.κ →₀ ℕ), MvPolynomial.aeval u (MvPolynomial.monomial c (1 : w340002)) =
      c.prod fun i k => u i ^ k := fun u c => by
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]
  obtain ⟨x₀, -⟩ : ∃ x : T.X, o.pr x = D.y₀ := by
    have : D.y₀ ∈ Set.range o.pr := o.im.1 ▸ w581521.v783488.w851393.w347119
    exact this
  obtain ⟨c₀, w752945, hc₀⟩ := ((m.w715738 _).1 ⟨x₀, rfl⟩).1
  let g : MvPolynomial m.κ w340002 ⧸ I := Ideal.Quotient.mk I (MvPolynomial.monomial c₀ 1)
  have hg : g ≠ 0 := by
    intro h0
    have h1 : MvPolynomial.monomial c₀ (1 : w340002) ∈ I := Ideal.Quotient.eq_zero_iff_mem.1 h0
    rw [RingHom.mem_ker] at h1
    have h2 := congrArg (T.ev x₀) h1
    rw [map_zero] at h2
    change T.ev x₀ (MvPolynomial.aeval m.z _) = 0 at h2
    rw [w000881, w295639] at h2
    exact (Finsupp.prod_ne_zero_iff.2 fun i hi => pow_ne_zero _ (hc₀ i hi)) h2
  have w424931 : ∀ n : ℕ, ∃ x : T.X, ∀ i, ‖T.ev x (m.z i) - w i‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨φ, hφg, hφ⟩ := w880710 z' hz' φ₀ g hg (ε := 1 / ((n : ℝ) + 1)) (by positivity)
    have w653643 : ∀ P, φ (Ideal.Quotient.mk I P) = MvPolynomial.aeval (fun i => φ (z' i)) P := fun P => by
      rw [← w062960, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    have hrel : ∀ P : MvPolynomial m.κ w340002, MvPolynomial.aeval m.z P = 0 →
        MvPolynomial.aeval (fun i => φ (z' i)) P = 0 := fun P hP => by
      rw [← w653643, Ideal.Quotient.eq_zero_iff_mem.2 hP, map_zero]
    have hc : ∀ i ∈ c₀.support, φ (z' i) ≠ 0 := by
      have : φ g ≠ 0 := hφg
      change φ (Ideal.Quotient.mk I _) ≠ 0 at this
      rw [w653643, w295639] at this
      exact fun i hi h => (Finsupp.prod_ne_zero_iff.1 this i hi) (by rw [h, zero_pow (Finsupp.mem_support_iff.1 hi)])
    obtain ⟨x, hx⟩ := (m.w715738 _).2 ⟨⟨c₀, w752945, hc⟩, hrel⟩
    refine ⟨x, fun i => ?_⟩
    have := hφ i
    rw [hφ₀] at this
    rwa [show T.ev x (m.z i) = φ (z' i) from (congrFun hx i).symm]
  choose x hx using w424931
  obtain ⟨a, e, w448518, -, -⟩ := hIs.w644741
  have w694619 := (C.base M hM h3).1
  obtain ⟨𝒞, w413126, w136561, -⟩ := w694619.low
  let w216463 := ⋃ c ∈ 𝒞, c.K
  have w854993 : IsCompact w216463 := w413126.isCompact_biUnion fun c _ => c.w115587.1
  have hKX : w216463 ⊆ D.X := Set.iUnion₂_subset fun c _ => c.w115587.2
  have w592256 : ∀ y : w295602 D.n ℝ, w933418.v159054 (1 : Matrix (Fin D.n) (Fin D.n) ℚ) y = y := fun y => by simp [w933418.v159054]
  let w071321 : (Fin (C.r M) → ℂ) → m.κ → ℂ := fun t i => ∏ j, t (e i j)
  have hVc : Continuous w071321 := continuous_pi fun i => continuous_finset_prod _ fun j _ => continuous_apply _
  have hrep : ∀ x : T.X, ∃ k ∈ w216463, ∃ s : ℂ, ∀ i, T.ev x (m.z i) = s * w071321 (C.θ M k) i := by
    intro x
    obtain ⟨s, hs⟩ := w448518 x
    have hpx : o.pr x ∈ D.X := o.im.1 ▸ ⟨x, rfl⟩
    obtain ⟨γ, hγ, c, hc, hcs⟩ := w136561 _ hpx
    have hk : v089970 γ (o.pr x) ∈ c.K := w913189 c (w801431 w313416.2 c) hcs
    have w012985 : v089970 γ (o.pr x) ∈ D.X := c.w115587.2 hk
    obtain ⟨l, w308160, hl⟩ := (w694619.sep _ hpx _ w012985).2 ⟨γ, hγ, rfl⟩
    refine ⟨_, Set.mem_biUnion hc hk, s * (l⁻¹) ^ (a + 1), fun i => ?_⟩
    rw [hs i, w592256, hl]
    simp only [w071321, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [inv_pow]
    field_simp
  choose k hk s hs using hrep
  obtain ⟨w076561, w099518, σ, hσ, hlim⟩ := w854993.tendsto_subseq fun n => hk (x n)
  have w103763 := w628601 D (C.θ M) w694619.w499379
  have w201145 : Filter.Tendsto (fun n => C.θ M (k (x (σ n)))) Filter.atTop (nhds (C.θ M w076561)) :=
    (w103763 w076561 (hKX w099518)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Filter.Eventually.of_forall fun n => hKX (hk _)⟩)
  have w522946 : Filter.Tendsto (fun n => w071321 (C.θ M (k (x (σ n))))) Filter.atTop (nhds (w071321 (C.θ M w076561))) :=
    (hVc.tendsto _).comp w201145
  obtain ⟨xs, hxs⟩ : ∃ xs, o.pr xs = w076561 := by
    have : w076561 ∈ Set.range o.pr := o.im.1 ▸ hKX w099518
    exact this
  obtain ⟨w833695, hss⟩ := w448518 xs
  rw [w592256, hxs] at hss
  obtain ⟨cs, w102884, hcs⟩ := ((m.w715738 _).1 ⟨xs, rfl⟩).1
  obtain ⟨i₁, hi₁⟩ : cs.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h0
    have := (m.w872670.2 cs w102884)
    rw [h0] at this
    simp at this
    exact m.w872670.1.ne this
  have w943303 : w833695 ≠ 0 := fun h0 => hcs i₁ hi₁ (by rw [hss i₁, h0, zero_mul])
  have hV1 : w071321 (C.θ M w076561) i₁ ≠ 0 := fun h0 => hcs i₁ hi₁ (by rw [hss i₁]; simp only [w071321] at h0 ⊢; rw [h0, mul_zero])
  have w740289 : Filter.Tendsto (fun n : ℕ => 1 / ((σ n : ℝ) + 1)) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    have : (n : ℝ) ≤ σ n := by exact_mod_cast hσ.id_le n
    gcongr
  have w772182 : ∀ i, Filter.Tendsto (fun n => T.ev (x (σ n)) (m.z i)) Filter.atTop (nhds (w i)) := fun i =>
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun n => norm_nonneg _) (fun n => (hx (σ n) i).le) w740289)
  have w021286 : ∀ i, Filter.Tendsto (fun n => w071321 (C.θ M (k (x (σ n)))) i) Filter.atTop (nhds (w071321 (C.θ M w076561) i)) :=
    fun i => ((continuous_apply i).tendsto _).comp w522946
  have w181829 : Filter.Tendsto (fun n => s (x (σ n))) Filter.atTop
      (nhds (w i₁ / w071321 (C.θ M w076561) i₁)) := by
    refine ((w772182 i₁).div (w021286 i₁) hV1).congr' ?_
    filter_upwards [(w021286 i₁).eventually_ne hV1] with n hn
    simp only [Pi.div_apply]
    rw [hs (x (σ n)) i₁]
    field_simp
  have hw : ∀ i, w i = w i₁ / w071321 (C.θ M w076561) i₁ * w071321 (C.θ M w076561) i := fun i => by
    have h1 : Filter.Tendsto (fun n => T.ev (x (σ n)) (m.z i)) Filter.atTop
        (nhds (w i₁ / w071321 (C.θ M w076561) i₁ * w071321 (C.θ M w076561) i)) := by
      have : (fun n => T.ev (x (σ n)) (m.z i)) = fun n => s (x (σ n)) * w071321 (C.θ M (k (x (σ n)))) i :=
        funext fun n => hs _ i
      rw [this]
      exact w181829.mul (w021286 i)
    exact tendsto_nhds_unique (w772182 i) h1
  set ŝ := w i₁ / w071321 (C.θ M w076561) i₁
  have w532217 : ŝ ≠ 0 := by
    intro h0
    apply hw0
    funext i
    rw [hw i, h0, zero_mul, Pi.zero_apply]
  refine ⟨cs, w102884, fun i hi => ?_⟩
  rw [hw i]
  refine mul_ne_zero w532217 fun h0 => hcs i hi ?_
  rw [hss i]
  simp only [w071321] at h0 ⊢
  rw [h0, mul_zero]

theorem w344022 : w162231 := by
  intro D 𝔱 ρ C M T o m w313416 hM h3 hIs
  classical
  have hns : ∀ i, ∃ (N : ℕ) (b : (m.κ →₀ ℕ) → MvPolynomial m.κ w340002), MvPolynomial.X i ^ N -
      ∑ c ∈ m.χ, b c * MvPolynomial.monomial c 1 ∈ RingHom.ker (MvPolynomial.aeval m.z : MvPolynomial m.κ w340002 →ₐ[w340002] T.R) := by
    intro i
    refine w409945 _ m.χ (fun w hw w295639 => ?_) i
    by_contra hw0
    obtain ⟨c, hc, w351557⟩ := w099508 w313416 hM h3 hIs w hw0 fun P hP => hw P hP
    have := w295639 c hc
    rw [MvPolynomial.aeval_monomial, map_one, one_mul] at this
    exact (Finsupp.prod_ne_zero_iff.2 fun i hi => pow_ne_zero _ (w351557 i hi)) this
  choose N b hb using hns
  have halg : ∀ q : w340002, IsAlgebraic ℚ (q : ℂ) := fun q => by
    first
    | exact mem_algebraicClosure_iff'.1 q.2
    | exact mem_algebraicClosure_iff.1 q.2
    | exact (mem_algebraicClosure_iff'.1 q.2).isAlgebraic
    | exact (mem_algebraicClosure_iff.1 q.2).isAlgebraic
  choose w967974 w854262 hq using fun q : w340002 => w712933 (q : ℂ) (halg q)
  let S : Finset w340002 := Finset.univ.biUnion fun i => m.χ.biUnion fun c => (b i c).support.image fun μ => (b i c).coeff μ
  refine ⟨∏ q ∈ S, w967974 q, Finset.prod_pos fun q _ => w854262 q, fun p hp w237598 V hV => ?_⟩
  have hS : ∀ q ∈ S, (q : ℂ) ∈ V := fun q w569101 =>
    hq q p hp (fun h => w237598 (dvd_trans h (Finset.dvd_prod_of_mem _ w569101))) V hV
  have w207513 : ∀ i, ∀ c ∈ m.χ, MvPolynomial.aeval m.z (b i c) ∈ m.A V ⊤ := by
    intro i c hc
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    refine sum_mem fun μ hμ => mul_mem ?_ (prod_mem fun j _ =>
      pow_mem (show m.z j ∈ m.A V ⊤ from Subring.subset_closure (Or.inr ⟨j, rfl⟩)) _)
    refine (show _ ∈ m.A V ⊤ from Subring.subset_closure (Or.inl ?_))
    refine Subring.mem_map.2 ⟨(b i c).coeff μ, ?_, rfl⟩
    refine ⟨hS _ ?_, by simp⟩
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_image_of_mem _ hμ⟩⟩
  intro i
  refine ⟨N i, fun c => if hc : c ∈ m.χ then (⟨MvPolynomial.aeval m.z (b i c), w207513 i c hc⟩ : m.A V ⊤) else 0, ?_⟩
  have h1 := hb i
  rw [RingHom.mem_ker, map_sub, map_pow, MvPolynomial.aeval_X, map_sum, sub_eq_zero] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun c hc => ?_
  dsimp only
  rw [dif_pos hc, map_mul, MvPolynomial.aeval_monomial, map_one, one_mul]
  rfl

end w581521.v169275
