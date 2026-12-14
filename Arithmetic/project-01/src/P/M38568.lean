import Mathlib
import P.M44476
import P.M62630
import P.M98656

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.X.w453161

open Polynomial

theorem w427753 {R : Type*} [CommRing R] (p : R[X]) (a : R) (n : ℕ) :
    (p.comp (C a * X)).coeff n = p.coeff n * a ^ n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp, hp, hq, add_mul]
  | monomial k b =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_monomial]
    split_ifs with h1 h2 h2
    · subst h1; rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem w626469 {w927159 w871030 : Type} [Field w927159] [CharZero w927159] [Field w871030]
    [Algebra w927159 w871030] {σ : w871030} (hK : FiniteDimensional (IntermediateField.adjoin w927159 {σ}) w871030)
    (A : Subalgebra w927159 w871030) (hA : A = Algebra.adjoin w927159 {σ})
    {w452652 : Type} [CommRing w452652] [IsDomain w452652] [UniqueFactorizationMonoid w452652]
    (ι : w452652 →+* A) (hι : Function.Injective ι)
    (Z : Submonoid w452652) (w512847 : ∀ d ∈ Z, d ≠ 0 → IsUnit (ι d))
    (hlift : ∀ a : A, ∃ d ∈ Z, d ≠ 0 ∧ ∃ x : w452652, ι x = ι d * a)
    (P : w452652[X]) (hP : Irreducible P) (w795580 : 1 ≤ P.natDegree) (φ : w871030)
    (hφ : aeval φ (P.map ι) = 0) (N : w452652)
    (hN : ∀ (v : AddValuation w871030 (WithTop ℤ)) (π : w871030), w733392.G.w932045 (κ := w927159) σ v π →
      0 < v ((ι N : A) : w871030) → 0 ≤ v φ) :
    ∃ x y d : w452652, d ∈ Z ∧ d ≠ 0 ∧ x * N + y * P.leadingCoeff = d := by
  classical
  have hsurj : Function.Surjective
      (aeval (⟨σ, hA ▸ Algebra.self_mem_adjoin_singleton w927159 σ⟩ : A) : w927159[X] →ₐ[w927159] A) := by
    rintro ⟨a, ha⟩
    have ha' : a ∈ Algebra.adjoin w927159 {σ} := hA ▸ ha
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha'
    obtain ⟨p, rfl⟩ := ha'
    exact ⟨p, Subtype.ext (by simp [Polynomial.aeval_subalgebra_coe])⟩
  have : IsPrincipalIdealRing A := IsPrincipalIdealRing.of_surjective _ hsurj
  have w886568 : ∀ d : w452652, d ≠ 0 → ι d ≠ 0 := fun d hd h => hd (hι (h.trans (map_zero ι).symm))
  have w911173 : ∀ f : A[X], ∃ d ∈ Z, d ≠ 0 ∧ ∃ F : w452652[X], F.map ι = C (ι d) * f := by
    intro f
    induction f using Polynomial.induction_on' with
    | add f g hf hg =>
      obtain ⟨d1, w664185, w110546, w459039, w203289⟩ := hf
      obtain ⟨d2, w162712, w469865, w367924, w392273⟩ := hg
      refine ⟨d1 * d2, Z.mul_mem w664185 w162712, mul_ne_zero w110546 w469865, C d2 * w459039 + C d1 * w367924, ?_⟩
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, w203289, w392273, map_mul]
      ring
    | monomial k a =>
      obtain ⟨d, w522437, hd, x, hx⟩ := hlift a
      exact ⟨d, w522437, hd, monomial k x, by rw [Polynomial.map_monomial, hx, C_mul_monomial]⟩
  have w055743 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hP.ne_zero
  have w451495 : ι P.leadingCoeff ≠ 0 := w886568 _ w055743
  have key : ∃ u w : A, u * ι N + w * ι P.leadingCoeff = 1 := by
    by_contra hnc
    have hI : Ideal.span {ι N, ι P.leadingCoeff} ≠ ⊤ := by
      intro h
      have h1 : (1 : A) ∈ Ideal.span {ι N, ι P.leadingCoeff} := h ▸ Submodule.mem_top
      obtain ⟨u, w, huw⟩ := Ideal.mem_span_pair.1 h1
      exact hnc ⟨u, w, huw⟩
    obtain ⟨𝔭, w233979, hle⟩ := Ideal.exists_le_maximal _ hI
    have w802723 : ∀ d ∈ Z, d ≠ 0 → ι d ∉ 𝔭 := fun d w522437 hd hmem =>
      w233979.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem (w512847 d w522437 hd))
    have w271322 : ι N ∈ 𝔭 := hle (Ideal.subset_span (by simp))
    have w851806 : ι P.leadingCoeff ∈ 𝔭 := hle (Ideal.subset_span (by simp))
    obtain ⟨π, w477261⟩ : ∃ π : A, Ideal.span {π} = 𝔭 :=
      ⟨Submodule.IsPrincipal.generator 𝔭, Ideal.span_singleton_generator 𝔭⟩
    have w999146 : ∀ x : A, x ∈ 𝔭 ↔ π ∣ x := fun x => by
      rw [← w477261, Ideal.mem_span_singleton]
    have w452736 : π ≠ 0 := by
      rintro h0
      have := (w999146 _).1 w851806
      rw [h0, zero_dvd_iff] at this
      exact w451495 this
    have w957098 : Prime π := (Ideal.span_singleton_prime w452736).1 (w477261 ▸ w233979.isPrime)
    have w930520 : π ∈ 𝔭 := (w999146 π).2 dvd_rfl
    have w859421 : (P.map ι).natDegree = P.natDegree := natDegree_map_eq_of_injective hι P
    have w294678 : (P.map ι).leadingCoeff = ι P.leadingCoeff := leadingCoeff_map_of_injective hι P
    have w012715 : IsIntegral A (((ι P.leadingCoeff : A) : w871030) * φ) := by
      have := isIntegral_leadingCoeff_smul (P.map ι) φ hφ
      rwa [w294678, Algebra.smul_def] at this
    obtain ⟨j, c, w684597, he⟩ := WfDvdMonoid.max_power_factor w451495 w957098.irreducible
    have hc0 : c ≠ 0 := by rintro rfl; exact w684597 (dvd_zero π)
    have w992655 : c ∉ 𝔭 := fun h => w684597 ((w999146 c).1 h)
    have hθ : IsIntegral A ((c : w871030) * φ) := by
      have h := w837771 hK (y := (c : w871030) * φ) (by
        intro v π' w573381
        have hAn : ∀ x : A, 0 ≤ v (x : w871030) := fun x =>
          w733392.G.w530636.w827728 v σ w573381.1 w573381.2.1 (hA ▸ x.2)
        by_cases w236690 : 0 < v (π : w871030)
        · have w974297 : 0 < v ((ι N : A) : w871030) := by
            obtain ⟨a, ha⟩ := (w999146 _).1 w271322
            rw [ha, Subalgebra.coe_mul, AddValuation.map_mul]
            exact lt_of_lt_of_le w236690 (le_add_of_nonneg_right (hAn a))
          rw [AddValuation.map_mul]
          exact add_nonneg (hAn c) (hN v π' w573381 w974297)
        · have w961853 : v (π : w871030) = 0 := le_antisymm (not_lt.1 w236690) (hAn π)
          have h1 := w733392.G.w530636.v474436 v A (fun x hx => hAn ⟨x, hx⟩) w012715
          rw [he, Subalgebra.coe_mul, Subalgebra.coe_pow, mul_assoc, AddValuation.map_mul,
            AddValuation.map_pow, w961853, smul_zero, zero_add] at h1
          exact h1)
      subst hA
      exact h
    have w254445 : aeval ((c : w871030) * φ) ((P.map ι).scaleRoots c) = 0 := by
      rw [aeval_def] at hφ ⊢
      exact scaleRoots_eval₂_eq_zero (algebraMap A w871030) hφ
    obtain ⟨q, hq⟩ := minpoly.isIntegrallyClosed_dvd hθ w254445
    have hm0 : minpoly A ((c : w871030) * φ) ≠ 0 := minpoly.ne_zero hθ
    have w258830 : 0 < (minpoly A ((c : w871030) * φ)).natDegree := minpoly.natDegree_pos hθ
    have w250597 : (minpoly A ((c : w871030) * φ)).Monic := minpoly.monic hθ
    have w190203 : q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hq
      have := natDegree_scaleRoots (P.map ι) c
      rw [hq, natDegree_zero, w859421] at this
      omega
    have hsum : (minpoly A ((c : w871030) * φ)).natDegree + q.natDegree = P.natDegree := by
      rw [← natDegree_mul hm0 w190203, ← hq, natDegree_scaleRoots, w859421]
    have hcomp : ((P.map ι).scaleRoots c).comp (C c * X) = C (c ^ P.natDegree) * P.map ι := by
      ext n
      rw [w427753, coeff_scaleRoots, coeff_C_mul, w859421]
      by_cases hn : n ≤ P.natDegree
      · rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hn, mul_comm]
      · have : (P.map ι).coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by rw [w859421]; omega)
        simp [this]
    have hfac : C (c ^ P.natDegree) * P.map ι =
        (minpoly A ((c : w871030) * φ)).comp (C c * X) * q.comp (C c * X) := by
      rw [← hcomp, hq, mul_comp]
    have w944188 : (C c * X : A[X]).natDegree = 1 := natDegree_C_mul_X c hc0
    obtain ⟨d1, w664185, w110546, M, hM⟩ := w911173 ((minpoly A ((c : w871030) * φ)).comp (C c * X))
    obtain ⟨d2, w162712, w469865, Q, hQ⟩ := w911173 (q.comp (C c * X))
    obtain ⟨d3, w797211, w999239, ch, hch⟩ := hlift c
    have heq : C (ch ^ P.natDegree * d1 * d2) * P = C (d3 ^ P.natDegree) * M * Q := by
      apply Polynomial.map_injective ι hι
      have e1 : (C (ch ^ P.natDegree * d1 * d2) * P).map ι =
          C (ι d3 ^ P.natDegree) * C (ι d1) * C (ι d2) * (C (c ^ P.natDegree) * P.map ι) := by
        rw [Polynomial.map_mul, Polynomial.map_C]
        simp only [map_mul, map_pow, hch, mul_pow, C_mul, C_pow]; ring
      have e2 : (C (d3 ^ P.natDegree) * M * Q).map ι = C (ι d3 ^ P.natDegree) *
          (C (ι d1) * (minpoly A ((c : w871030) * φ)).comp (C c * X)) *
          (C (ι d2) * q.comp (C c * X)) := by
        rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, map_pow, hM, hQ]
      rw [e1, e2, hfac]; ring
    have hPp : Prime P := hP.prime
    have w802968 : M.natDegree = (minpoly A ((c : w871030) * φ)).natDegree := by
      rw [← natDegree_map_eq_of_injective hι M, hM, natDegree_C_mul (w886568 d1 w110546),
        natDegree_comp, w944188, mul_one]
    have w382668 : Q.natDegree = q.natDegree := by
      rw [← natDegree_map_eq_of_injective hι Q, hQ, natDegree_C_mul (w886568 d2 w469865),
        natDegree_comp, w944188, mul_one]
    have hdvd : P ∣ C (d3 ^ P.natDegree) * M * Q := ⟨C (ch ^ P.natDegree * d1 * d2), by
      rw [← heq]; ring⟩
    have w577688 : q.natDegree = 0 := by
      rcases hPp.dvd_or_dvd hdvd with h | h
      · rcases hPp.dvd_or_dvd h with h' | h'
        · have := natDegree_le_of_dvd h' (C_ne_zero.2 (pow_ne_zero _ w999239))
          rw [natDegree_C] at this; omega
        · have w646646 : M ≠ 0 := by
            rintro rfl; rw [natDegree_zero] at w802968; omega
          have := natDegree_le_of_dvd h' w646646
          omega
      · have w307765 : Q ≠ 0 := by
          intro h0
          have h5 := congrArg (fun f => (f.map ι).coeff q.natDegree) h0
          simp only [hQ, Polynomial.map_zero, coeff_zero, coeff_C_mul, w427753] at h5
          exact mul_ne_zero (w886568 d2 w469865)
            (mul_ne_zero (leadingCoeff_ne_zero.2 w190203) (pow_ne_zero _ hc0)) h5
        have := natDegree_le_of_dvd h w307765
        omega
    have w075690 : q.coeff 0 = ι P.leadingCoeff := by
      have hlc := congrArg leadingCoeff hq
      rw [leadingCoeff_scaleRoots, w294678, eq_C_of_natDegree_eq_zero w577688, leadingCoeff_mul,
        w250597.leadingCoeff, one_mul, leadingCoeff_C] at hlc
      exact hlc.symm
    have w409325 : ∀ n, ι (P.coeff n) ∈ 𝔭 := by
      intro n
      have h1 := congrArg (fun f => f.coeff n) hq
      simp only [coeff_scaleRoots] at h1
      rw [eq_C_of_natDegree_eq_zero w577688, coeff_mul_C, w075690, coeff_map] at h1
      have h2 : ι (P.coeff n) * c ^ ((P.map ι).natDegree - n) ∈ 𝔭 := by
        rw [h1]; exact Ideal.mul_mem_left _ _ w851806
      rcases w233979.isPrime.mem_or_mem h2 with h3 | h3
      · exact h3
      · exact absurd (w233979.isPrime.mem_of_pow_mem _ h3) w992655
    obtain ⟨w485701, w191186, w780940, w873201, w401770⟩ := hlift π
    have w981135 : w873201 ≠ 0 := by
      rintro rfl
      rw [map_zero] at w401770
      exact mul_ne_zero (w886568 w485701 w780940) w452736 w401770.symm
    have w142924 : ι w873201 ∈ 𝔭 := by rw [w401770]; exact Ideal.mul_mem_left _ _ w930520
    have w606072 : ∀ x : w452652, x ≠ 0 → ι x ∈ 𝔭 → ∃ ρ : w452652, Prime ρ ∧ ρ ∣ x ∧ ι ρ ∈ 𝔭 := by
      intro x
      induction x using UniqueFactorizationMonoid.induction_on_prime with
      | h₁ => intro h; exact absurd rfl h
      | h₂ x hx =>
        intro _ hmem
        exact absurd (Ideal.eq_top_of_isUnit_mem _ hmem (hx.map ι)) w233979.ne_top
      | h₃ a p ha hp ih =>
        intro _ hmem
        rw [map_mul] at hmem
        rcases w233979.isPrime.mem_or_mem hmem with h | h
        · exact ⟨p, hp, dvd_mul_right p a, h⟩
        · obtain ⟨ρ, hρ, w538380, w820929⟩ := ih ha h
          exact ⟨ρ, hρ, dvd_mul_of_dvd_right w538380 p, w820929⟩
    obtain ⟨ρ, hρ, w718224, w820929⟩ := w606072 w873201 w981135 w142924
    have w265359 : ∀ n, ρ ∣ P.coeff n := by
      intro n
      obtain ⟨a, ha⟩ := (w999146 _).1 (w409325 n)
      obtain ⟨w807418, w062412, hdn, w106960, hxn⟩ := hlift a
      have h1 : w485701 * w807418 * P.coeff n = w873201 * w106960 := by
        apply hι
        rw [map_mul, map_mul, map_mul, ha, w401770, hxn]; ring
      have h2 : ρ ∣ (w485701 * w807418) * P.coeff n := h1 ▸ dvd_mul_of_dvd_left w718224 w106960
      rcases hρ.dvd_or_dvd h2 with h3 | h3
      · exfalso
        obtain ⟨y, hy⟩ := h3
        apply w802723 (w485701 * w807418) (Z.mul_mem w191186 w062412) (mul_ne_zero w780940 hdn)
        rw [hy, map_mul]
        exact Ideal.mul_mem_right _ _ w820929
      · exact h3
    obtain ⟨r, hr⟩ := (C_dvd_iff_dvd_coeff ρ P).2 w265359
    rcases hP.isUnit_or_isUnit hr with h | h
    · exact hρ.not_isUnit (Polynomial.isUnit_C.1 h)
    · have h1 := natDegree_eq_zero_of_isUnit h
      have h2 : P.natDegree = 0 := by
        rw [hr, natDegree_C_mul hρ.ne_zero, h1]
      omega
  obtain ⟨u, w, huw⟩ := key
  obtain ⟨du, w572236, hdu, w766109, hxu⟩ := hlift u
  obtain ⟨w080424, w165565, w959680, w482496, hxw⟩ := hlift w
  refine ⟨w766109 * w080424, w482496 * du, du * w080424, Z.mul_mem w572236 w165565, mul_ne_zero hdu w959680, ?_⟩
  apply hι
  simp only [map_add, map_mul, hxu, hxw]
  linear_combination (ι du * ι w080424) * huw

end w733392.X.w453161
