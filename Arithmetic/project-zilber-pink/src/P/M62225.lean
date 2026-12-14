import Mathlib
set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w442963


section sep
open MvPolynomial
variable {k D σ : Type} [Field k] [CommRing D] [Algebra k D] [Fintype σ] [DecidableEq σ]

theorem v113546 {ι : Type} [Fintype ι] [DecidableEq ι] (δ : Derivation k D D) (a : ι → D) (F : MvPolynomial ι k) :
    δ (aeval a F) = ∑ o, aeval a (pderiv o F) * δ (a o) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add u v h1 h2 => simp only [map_add, h1, h2, add_mul, Finset.sum_add_distrib]
  | mul_X u i h =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, h, map_add, add_mul, Finset.sum_add_distrib, pderiv_X,
      Pi.single_apply, apply_ite (aeval a), map_one, map_zero, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum, mul_assoc]

variable [IsDomain D] [PerfectField k] {p : ℕ} [hp : Fact p.Prime] [CharP k p] (δ : σ → Derivation k D D)
include hp

theorem w044482 (a : Option σ → D) (h : ∀ i j, δ i (a (some j)) = if i = j then 1 else 0)
    (H : ∀ G : MvPolynomial (Option σ) k, aeval a G = 0 → aeval a (pderiv none G) = 0)
    (F : MvPolynomial (Option σ) k) (hF : aeval a F = 0) : F = 0 := by
  induction' hn : F.totalDegree using Nat.strong_induction_on with n ih generalizing F
  rcases n with _ | n
  · rw [totalDegree_eq_zero_iff_eq_C.1 hn, aeval_C, map_eq_zero] at hF
    rw [totalDegree_eq_zero_iff_eq_C.1 hn, hF, C_0]
  have dg : ∀ d ∈ F.support, Finsupp.degree d ≤ n + 1 := fun d hd => hn ▸ le_totalDegree hd
  have h1 : ∀ o, pderiv o F = 0 := fun o => by
    refine ih _ (Nat.lt_succ_of_le (Finset.sup_le fun d hd => ?_)) _ ?_ rfl
    · have := dg _ (mem_support_iff.2 (left_ne_zero_of_mul ((coeff_pderiv F d).symm.trans_ne (mem_support_iff.1 hd))))
      rw [map_add, Finsupp.degree_single] at this
      exact Nat.le_of_succ_le_succ this
    · rcases o with _ | i
      · exact H F hF
      · have := v113546 (δ i) a F
        simpa [hF, Fintype.sum_option, H F hF, h] using this.symm
  have h2 : ∀ d ∈ F.support, ∃ d', d = p • d' := fun d hd => by
    refine ⟨d.mapRange (· / p) (Nat.zero_div p), Finsupp.ext fun o => (Nat.mul_div_cancel' ?_).symm⟩
    rcases Nat.eq_zero_or_pos (d o) with z | z
    · rw [z]; exact dvd_zero p
    have := coeff_pderiv (i := o) F (d - Finsupp.single o 1)
    rw [h1, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 z), Finsupp.tsub_apply, Finsupp.single_eq_same,
      ← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel z] at this
    exact (CharP.cast_eq_zero_iff k p _).1 ((mul_eq_zero.1 this.symm).resolve_left (mem_support_iff.1 hd))
  choose! r hr using h2
  have h3 : F = (∑ d ∈ F.support, monomial (r d) ((frobeniusEquiv k p).symm (F.coeff d))) ^ p := by
    rw [sum_pow_char]
    refine F.as_sum.trans (Finset.sum_congr rfl fun d hd => ?_)
    rw [monomial_pow, ← hr d hd, frobeniusEquiv_symm_pow_p]
  rw [h3, map_pow, pow_eq_zero_iff hp.out.ne_zero] at hF
  rw [h3, ih _ (Nat.lt_succ_of_le (totalDegree_finsetSum_le fun d hd => (totalDegree_monomial_le _ _).trans ?_)) _ hF rfl,
    zero_pow hp.out.ne_zero]
  have := dg d hd
  rw [hr d hd, map_nsmul, smul_eq_mul] at this
  have := Nat.mul_le_mul_right (Finsupp.degree (r d)) hp.out.two_le
  show Finsupp.degree (r d) ≤ n
  omega

theorem w842682 (τ : σ → D) (h : ∀ i j, δ i (τ j) = if i = j then 1 else 0) (u : D) (e : MvPolynomial σ k →+* D)
    (e1 : ∀ c, e (C c) = algebraMap k D c) (e2 : ∀ i, e (X i) = τ i) {P : Polynomial (MvPolynomial σ k)} (P0 : P ≠ 0)
    (hP : P.eval₂ e u = 0) : ∃ G : Polynomial (MvPolynomial σ k), G.eval₂ e u = 0 ∧ G.derivative.eval₂ e u ≠ 0 := by
  by_contra! H
  have a : ∀ F, aeval (fun o : Option σ => o.elim u τ) F = (optionEquivLeft k σ F).eval₂ e u := fun F => by
    induction F using MvPolynomial.induction_on with
    | C c => simp [e1]
    | add u v h1 h2 => simp only [map_add, h1, h2, Polynomial.eval₂_add]
    | mul_X u i h => rw [map_mul, map_mul, Polynomial.eval₂_mul, h]; cases i <;> simp [e2]
  have b : ∀ F, optionEquivLeft k σ (pderiv none F) = (optionEquivLeft k σ F).derivative := fun F => by
    induction F using MvPolynomial.induction_on with
    | C c => simp
    | add u v h1 h2 => simp only [map_add, h1, h2]
    | mul_X u i h => cases i <;> simp [h, mul_comm, add_comm]
  obtain ⟨F, rfl⟩ := (optionEquivLeft k σ).surjective P
  exact P0 (by rw [w044482 (p := p) δ _ (fun i j => h i j) (fun G hG => by rw [a, b, H _ ((a G).symm.trans hG)]) F
    ((a F).trans hP), map_zero])
end sep

open Polynomial
variable {S : Type} [CommRing S] [IsDomain S]

theorem w435807 {R D : Type} [CommRing R] [IsDomain R] [CommRing D] {f : R →+* S} (hf : f.Etale) (g : S →+* D) (u : D)
    {P : S[X]} (P0 : P ≠ 0) (hP : P.eval₂ g u = 0) : ∃ Q : R[X], Q ≠ 0 ∧ Q.eval₂ (g.comp f) u = 0 := by
  by_cases inj : Function.Injective f
  swap
  · obtain ⟨r, h⟩ := not_forall.1 (mt (injective_iff_map_eq_zero f).2 inj)
    obtain ⟨h1, h2⟩ := Classical.not_imp.1 h
    exact ⟨C r, C_ne_zero.2 h2, by simp [h1]⟩
  algebraize [f, g, g.comp f]
  haveI : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).2 inj
  letI := FractionRing.liftAlgebra R (FractionRing S)
  haveI := FractionRing.isScalarTower_liftAlgebra R (FractionRing S)
  haveI : Algebra.EssFiniteType S (FractionRing S) := .of_isLocalization _ (nonZeroDivisors S)
  haveI : Algebra.EssFiniteType R (FractionRing S) := .comp R S _
  haveI : Algebra.EssFiniteType (FractionRing R) (FractionRing S) := .of_comp R _ _
  haveI : Algebra.FormallyUnramified S (FractionRing S) := .of_isLocalization (nonZeroDivisors S)
  haveI : Algebra.FormallyUnramified R (FractionRing S) := .comp R S _
  haveI : Algebra.FormallyUnramified (FractionRing R) (FractionRing S) := .of_restrictScalars R _ _
  haveI := Algebra.FormallyUnramified.isSeparable (FractionRing R) (FractionRing S)
  haveI : Algebra.IsAlgebraic R (FractionRing S) :=
    (IsFractionRing.comap_isAlgebraic_iff (K := FractionRing R)).2 inferInstance
  haveI : Algebra.IsAlgebraic R S := .tower_bot_of_injective (IsFractionRing.injective S (FractionRing S))
  exact IsAlgebraic.restrictScalars R (S := S) (a := u) ⟨P, P0, hP⟩

theorem w641975 (q : Ideal S[X]) (r : S[X]) : aeval (Ideal.Quotient.mk q X) r = Ideal.Quotient.mk q r := by
  rw [← Ideal.Quotient.mkₐ_eq_mk S, aeval_algHom_apply, aeval_X_left_apply]

theorem w244899 {q : Ideal S[X]} [q.IsPrime] {P : S[X]} (P0 : P ≠ 0) (hP : P ∈ q) {b : S[X] ⧸ q} (hb : b ≠ 0) :
    ∃ c : S, c ≠ 0 ∧ b ∣ Ideal.Quotient.mk q (C c) := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b
  refine IsAlgebraic.exists_nonzero_dvd (R := S) ?_ (mem_nonZeroDivisors_of_ne_zero hb)
  rw [← w641975]
  exact Algebra.isAlgebraic_adjoin_singleton_iff.2 ⟨P, P0, by rwa [w641975, Ideal.Quotient.eq_zero_iff_mem]⟩ _
    (aeval_mem_adjoin_singleton S _)

theorem w131825 [IsNoetherianRing S] {P : S[X]} (P0 : P ≠ 0) :
    {q : Ideal S[X] | q.IsPrime ∧ P ∈ q ∧ ∀ c, C c ∈ q → c = 0}.Finite := by
  refine (Ideal.finite_minimalPrimes_of_isNoetherianRing _ (Ideal.span {P})).subset ?_
  rintro q ⟨h1, h2, h3⟩
  refine ⟨⟨h1, (Ideal.span_singleton_le_iff_mem _).2 h2⟩, fun q' ⟨_, h4⟩ h5 r hr => by_contra fun w911673 => ?_⟩
  obtain ⟨c, c0, b, hb⟩ := w244899 P0 ((Ideal.span_singleton_le_iff_mem _).1 h4) (mt Ideal.Quotient.eq_zero_iff_mem.1 w911673)
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, Ideal.Quotient.eq] at hb
  exact c0 (h3 c (by simpa using add_mem (h5 hb) (q.mul_mem_right b hr)))

theorem w892642 [CharZero S] {q : Ideal S[X]} (h : ∀ c, C c ∈ q → c = 0) {P : S[X]} (P0 : P ≠ 0) (hP : P ∈ q) :
    ∃ G ∈ q, derivative G ∉ q := by
  induction' hn : P.natDegree using Nat.strong_induction_on with n ih generalizing P
  by_cases z : P.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero z] at hP P0
    exact absurd (h _ hP) (C_ne_zero.1 P0)
  by_cases y : derivative P ∈ q
  · exact ih _ (hn ▸ natDegree_derivative_lt z) (mt derivative_eq_zero.1 z) y rfl
  · exact ⟨P, hP, y⟩

theorem w426472 [IsNoetherianRing S] {q : Ideal S[X]} [q.IsPrime] (h : ∀ c, C c ∈ q → c = 0) {G : S[X]} (h1 : G ∈ q)
    (h2 : derivative G ∉ q) : ∃ (T : Type) (_ : CommRing T) (_ : IsDomain T) (f : S →+* T) (y : T) (s : S), f.Etale ∧ s ≠ 0 ∧
      (∀ b : T, b ≠ 0 → ∃ a, a ≠ 0 ∧ b ∣ f a) ∧ ∀ (D : Type) [CommRing D] (g : S →+* D) (u : D), IsUnit (g s) →
        (∀ r ∈ q, r.eval₂ g u = 0) → ∃ g' : T →+* D, g'.comp f = g ∧ g' y = u := by
  have w400965 : G ≠ 0 := fun e => h2 (by simp [e])
  haveI : FaithfulSMul S (S[X] ⧸ q) := (faithfulSMul_iff_algebraMap_injective S _).2
    ((injective_iff_map_eq_zero _).2 fun c e => h c (Ideal.Quotient.eq_zero_iff_mem.1 e))
  haveI : Algebra.FinitePresentation S (S[X] ⧸ q) := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  haveI : Algebra.IsEtaleAt S (⊥ : Ideal (S[X] ⧸ q)) := by
    let K := FractionRing S
    let L := FractionRing (S[X] ⧸ q)
    letI : Algebra K L := FractionRing.liftAlgebra S L
    haveI : IsScalarTower S K L := FractionRing.isScalarTower_liftAlgebra S L
    let y : L := algebraMap (S[X] ⧸ q) L (Ideal.Quotient.mk q X)
    have ev : ∀ r : S[X], aeval y (r.map (algebraMap S K)) = algebraMap (S[X] ⧸ q) L (Ideal.Quotient.mk q r) := fun r => by
      rw [aeval_map_algebraMap, aeval_algebraMap_apply, w641975]
    have w733208 : ∀ r : S[X], aeval y (r.map (algebraMap S K)) = 0 ↔ r ∈ q := fun r => by
      rw [ev, map_eq_zero_iff _ (IsFractionRing.injective _ L), Ideal.Quotient.eq_zero_iff_mem]
    have hy : IsSeparable K y := by
      have i : IsIntegral K y := IsAlgebraic.isIntegral
        ⟨_, (Polynomial.map_ne_zero_iff (IsFractionRing.injective S K)).2 w400965, (w733208 G).2 h1⟩
      refine (separable_iff_derivative_ne_zero (minpoly.irreducible i)).2 fun e => h2 ((w733208 _).1 ?_)
      obtain ⟨r, hr⟩ := minpoly.dvd K y ((w733208 G).2 h1)
      rw [← derivative_map, hr, derivative_mul, e, zero_mul, zero_add, map_mul, minpoly.aeval, zero_mul]
    have m : ∀ a, algebraMap (S[X] ⧸ q) L a ∈ separableClosure K L := fun a => by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [← ev]
      exact (Algebra.adjoin_le (S := (separableClosure K L).toSubalgebra) (Set.singleton_subset_iff.2 hy))
        (aeval_mem_adjoin_singleton K y)
    haveI : Algebra.IsSeparable K L := ⟨fun x => by
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := S[X] ⧸ q) x
      exact div_mem (m a) (m b)⟩
    haveI : Algebra.FormallyEtale S K := .of_isLocalization (nonZeroDivisors S)
    haveI : Algebra.FormallyEtale K L := .of_isSeparable K L
    haveI : Algebra.FormallyEtale S L := .comp S K L
    haveI : IsLocalization (⊥ : Ideal (S[X] ⧸ q)).primeCompl L := by rw [Ideal.primeCompl_bot]; infer_instance
    exact .of_equiv ((IsLocalization.algEquiv (⊥ : Ideal (S[X] ⧸ q)).primeCompl L _).restrictScalars S)
  obtain ⟨v, v0, w573381⟩ := Algebra.exists_etale_of_isEtaleAt (R := S) (⊥ : Ideal (S[X] ⧸ q))
  replace v0 : v ≠ 0 := by simpa using v0
  obtain ⟨s, s0, hs⟩ := w244899 w400965 h1 v0
  haveI := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors v0)
  refine ⟨Localization.Away v, inferInstance, inferInstance, algebraMap S _, algebraMap (S[X] ⧸ q) _ (Ideal.Quotient.mk q X), s,
    RingHom.etale_algebraMap.2 w573381, s0, fun b w277002 => ?_, fun D _ g u hu hq => ?_⟩
  · obtain ⟨⟨x, w⟩, e⟩ := IsLocalization.surj (Submonoid.powers v) b
    obtain ⟨a, a0, ha⟩ := w244899 w400965 h1 (b := x) fun z =>
      mul_ne_zero w277002 (IsLocalization.map_units _ w).ne_zero (by rw [e, z, map_zero])
    exact ⟨a, a0, (Dvd.intro _ e).trans (map_dvd (algebraMap (S[X] ⧸ q) _) ha)⟩
  · let l := Ideal.Quotient.lift q (eval₂RingHom g u) hq
    have lc : ∀ c, l (Ideal.Quotient.mk q (C c)) = g c := fun c => eval₂_C g u
    have hl : IsUnit (l v) := isUnit_of_dvd_unit (map_dvd l hs) (lc s ▸ hu)
    exact ⟨IsLocalization.Away.lift v hl, RingHom.ext fun c => (IsLocalization.Away.lift_eq v hl _).trans (lc c),
      (IsLocalization.Away.lift_eq v hl _).trans (eval₂_X g u)⟩

end w581521.w556393.w442963
