import P.M17593
import P.M43994

namespace E291425
open MvPolynomial Matrix
variable {k : Type} [Field k] {N : ℕ}

theorem w607573 {R S : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [CommRing S]
    (φ : R →+* S) {Q : S} (hQ : Prime Q) {A : R} (h0 : A ≠ 0) (h : Q ∣ φ A) : ∃ p, Prime p ∧ p ∣ A ∧ Q ∣ φ p := by
  induction A using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl h0
  | h₂ A hA => exact absurd (isUnit_of_dvd_unit h (hA.map φ)) hQ.not_unit
  | h₃ A p hA hp ih =>
    rw [map_mul] at h
    rcases hQ.dvd_or_dvd h with h | h
    · exact ⟨p, hp, dvd_mul_right _ _, h⟩
    · obtain ⟨q, hq, hd, h'⟩ := ih hA h
      exact ⟨q, hq, hd.mul_left _, h'⟩

theorem w819797 {R S : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [CommRing S] [IsDomain S]
    [UniqueFactorizationMonoid S] (φ : R →+* S) (hi : Function.Injective φ) (hint : φ.IsIntegral) {A B : R}
    (h : IsRelPrime A B) : IsRelPrime (φ A) (φ B) := by
  by_cases h0 : A = 0
  · subst h0
    rw [map_zero, isRelPrime_zero_left]
    exact (isRelPrime_zero_left.1 h).map φ
  refine (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors ((map_ne_zero_iff φ hi).2 h0)).2
    fun Q hA hB hQ => ?_
  letI := φ.toAlgebra
  haveI : Algebra.IsIntegral R S := ⟨hint⟩
  haveI : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).2 hi
  obtain ⟨p, hp, w840784, hQp⟩ := w607573 φ hQ h0 hA
  haveI : (Ideal.span {Q}).IsPrime := (Ideal.span_singleton_prime hQ.ne_zero).2 hQ
  haveI : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hp
  obtain ⟨P, hP, hPp, hlo⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := Ideal.span {p})
    (q := (Ideal.span {Q}).under R) (Ideal.span {Q})
    ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_span_singleton.2 hQp))
  have hmem : ∀ x : R, p ∣ x ↔ φ x ∈ P := fun x => Ideal.mem_span_singleton.symm.trans (by rw [hlo.over]; rfl)
  obtain ⟨Q', w498993, hQ'⟩ := hPp.exists_mem_prime_of_ne_bot fun e =>
    (map_ne_zero_iff φ hi).2 hp.ne_zero (by simpa [e] using (hmem p).1 dvd_rfl)
  have w979145 := hQ.associated_of_dvd hQ' (Ideal.mem_span_singleton.1 (hP w498993))
  exact hp.not_unit (h w840784 ((hmem B).2 (P.mem_of_dvd (w979145.symm.dvd.trans hB) w498993)))

theorem v201910 {σ Φ : Type} [Fintype σ] [CommRing Φ] [Algebra k Φ] (D : Derivation k Φ Φ) (y : σ → Φ)
    (A : MvPolynomial σ k) : D (aeval y A) = ∑ j, aeval y (pderiv j A) * D (y j) := by
  classical
  induction A using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, map_add, pderiv_X, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    congr 1
    simp [Pi.single_apply, apply_ite (aeval y)]

theorem w956203 {σ Φ : Type} [Fintype σ] [CommRing Φ] [Algebra k Φ] (y : σ → Φ) {A : MvPolynomial σ k} {n : ℕ}
    (h : A.IsHomogeneous n) : ∑ j, aeval y (pderiv j A) * y j = n * aeval y A := by
  have := congrArg (aeval y) h.sum_X_mul_pderiv
  simpa [mul_comm] using this

theorem w487983 {σ R S : Type} [Fintype σ] [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (r : R →ₐ[k] S)
    (a a' : σ → R) (h : ∀ i, r (a' i) = r (a i)) (A : MvPolynomial σ k) :
    ∃ m : σ → R, aeval a' A - aeval a A = ∑ j, m j * (a' j - a j) ∧ ∀ j, r (m j) = r (aeval a (pderiv j A)) := by
  classical
  induction A using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simp, by simp⟩
  | add p q hp hq =>
    obtain ⟨m, hm, hm'⟩ := hp
    obtain ⟨n, hn, hn'⟩ := hq
    refine ⟨m + n, ?_, fun j => by simp only [Pi.add_apply, map_add, hm', hn']⟩
    simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, ← hm, ← hn]
    ring
  | mul_X p i hp =>
    obtain ⟨m, hm, hm'⟩ := hp
    refine ⟨fun j => a' i * m j + if j = i then aeval a p else 0, ?_, fun j => ?_⟩
    · simp only [map_mul, aeval_X, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ← hm, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring
    · simp only [map_add, map_mul, h, hm', Derivation.leibniz, smul_eq_mul, aeval_X, pderiv_X, Pi.single_apply]
      by_cases hj : j = i
      · simp [hj, add_comm]
      · simp [hj, Ne.symm hj]

theorem v838904.w299076 (g : v838904 k N) {R S : Type} [CommRing R] [IsDomain R] [Algebra k R] [CommRing S] [IsDomain S]
    [Algebra k S] (r : R →ₐ[k] S) (a a' : Fin (N + 1) → R) (h : ∀ i, r (a' i) = r (a i)) {b : Fin (N + 1)}
    (hb : a b = 1) (hb' : a' b = 1) (w513829 : r (aeval a g.v511422) ≠ 0) {p q : R} (hp : p ≠ 0)
    (hpq : ∀ i, p * g.v987712 a' i = q * g.v987712 a i) : a' = a := by
  choose m hm hm' using fun i => w487983 r a a' h (g.F i)
  set M : Matrix (Fin (N + 1)) (Fin (N + 1)) R := Matrix.of m with hM
  set J : Matrix (Fin (N + 1)) (Fin (N + 1)) R := Matrix.of fun i j => aeval a (pderiv j (g.F i)) with w485398
  have w354958 : r.mapMatrix M = r.mapMatrix J := Matrix.ext fun i j => hm' i j
  have w557112 : J.det = aeval a g.v511422 := by rw [v838904.v511422, AlgHom.map_det]; rfl
  have w646646 : r M.det = r (aeval a g.v511422) := by rw [AlgHom.map_det, w354958, ← AlgHom.map_det, w557112]
  have h1 : M *ᵥ (p • (a' - a)) = (q - p) • g.v987712 a := funext fun i => by
    have e : (M *ᵥ (a' - a)) i = g.v987712 a' i - g.v987712 a i := (hm i).symm
    rw [mulVec_smul, Pi.smul_apply, e, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_sub, hpq, sub_mul]
  have h2 : M.det • p • (a' - a) = (q - p) • (M.adjugate *ᵥ g.v987712 a) := by
    rw [← mulVec_smul, ← h1, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  have h3 : J *ᵥ a = (g.d : R) • g.v987712 a := funext fun i => w956203 a (g.hom i)
  have h4 : (M.adjugate *ᵥ g.v987712 a) b ≠ 0 := fun e => w513829 <| by
    have e1 : (M.adjugate *ᵥ (J *ᵥ a)) b = 0 := by rw [h3, mulVec_smul, Pi.smul_apply, e, smul_zero]
    have e2 : (J.adjugate *ᵥ (J *ᵥ a)) b = aeval a g.v511422 := by
      rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply, hb, w557112, smul_eq_mul, mul_one]
    have w694113 : ∀ i j, r (J.adjugate i j) = r (M.adjugate i j) := fun i j => by
      have := (r.map_adjugate J).trans ((congrArg adjugate w354958.symm).trans (r.map_adjugate M).symm)
      exact congrFun (congrFun this i) j
    rw [← e2, ← map_zero r, ← e1]
    generalize J *ᵥ a = w
    simp only [mulVec, dotProduct, map_sum, map_mul, w694113]
  have h5 : q - p = 0 := by
    have := congrFun h2 b
    simp only [Pi.smul_apply, Pi.sub_apply, hb, hb', sub_self, smul_eq_mul, mul_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_right h4
  rw [h5, zero_smul, smul_eq_zero, smul_eq_zero, sub_eq_zero] at h2
  exact (h2.resolve_left fun e => w513829 (by rw [← w646646, e, map_zero])).resolve_left hp

theorem w816881 {n : ℕ} (a : Fin (n + 1) → k) (ha : a ≠ 0) : ∃ D : Finset (k × k), D.card ≤ n ∧
    ∀ τ : k × k, τ ≠ 0 → ∑ i, a i * (τ.2 ^ (i : ℕ) * τ.1 ^ (n - i)) = 0 → ∃ δ ∈ D, ∃ c : k, τ = c • δ := by
  classical
  set π : Polynomial k := ∑ i : Fin (n + 1), Polynomial.monomial i (a i) with hπ
  have w734129 : ∀ i : Fin (n + 1), π.coeff i = a i := fun i => by simp [hπ, Polynomial.coeff_monomial, Fin.val_inj]
  have h0 : π ≠ 0 := fun e => ha (funext fun i => by simpa [e] using (w734129 i).symm)
  have w795580 : π.natDegree ≤ n := Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 i.2)
  have hcard : (π.roots.toFinset.image fun t => ((1, t) : k × k)).card ≤ π.natDegree :=
    Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' π))
  have hfin : ∀ τ : k × k, τ.1 ≠ 0 → ∑ i, a i * (τ.2 ^ (i : ℕ) * τ.1 ^ (n - i)) = 0 →
      ∃ δ ∈ π.roots.toFinset.image fun t => ((1, t) : k × k), ∃ c : k, τ = c • δ := fun τ h1 h => by
    refine ⟨(1, τ.2 / τ.1), Finset.mem_image_of_mem _ ?_, τ.1, Prod.ext (by simp) (by simp [mul_div_cancel₀ _ h1])⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots h0, Polynomial.IsRoot]
    refine mul_right_cancel₀ (pow_ne_zero n h1) ?_
    rw [zero_mul, ← h, hπ, Polynomial.eval_finset_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : τ.1 ^ n = τ.1 ^ (i : ℕ) * τ.1 ^ (n - i) := by rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 i.2)]
    rw [Polynomial.eval_monomial, this, div_pow]
    field_simp
  by_cases hn : a (Fin.last n) = 0
  · have : π.natDegree ≠ n := fun e => Polynomial.leadingCoeff_ne_zero.2 h0 (by
      rw [Polynomial.leadingCoeff, e, ← hn]; exact w734129 (Fin.last n))
    refine ⟨insert (0, 1) _, (Finset.card_insert_le _ _).trans ((Nat.succ_le_succ hcard).trans (by omega)),
      fun τ _ h => ?_⟩
    by_cases h1 : τ.1 = 0
    · exact ⟨(0, 1), Finset.mem_insert_self _ _, τ.2, Prod.ext (by simp [h1]) (by simp)⟩
    · obtain ⟨δ, hδ, hc⟩ := hfin τ h1 h
      exact ⟨δ, Finset.mem_insert_of_mem hδ, hc⟩
  · refine ⟨_, hcard.trans w795580, fun τ hτ h => hfin τ (fun h1 => ?_) h⟩
    rw [Finset.sum_eq_single (Fin.last n) (fun i _ hi => by
      have := Fin.val_lt_last hi
      rw [h1, zero_pow (by omega), mul_zero, mul_zero]) (by simp)] at h
    have h2 : τ.2 = 0 := by
      simp only [Fin.val_last, Nat.sub_self, pow_zero, mul_one, mul_eq_zero, hn, false_or] at h
      exact pow_eq_zero_iff'.1 h |>.1
    exact hτ (Prod.ext h1 h2)

theorem w702779 {U : w704041 k 2} (hU : w042895 U) {p : Fin 3 → k} (hp : eval p U ≠ 0) (δ : Fin 3 → k) :
    ∃ Z : Finset (Fin 3 → k), Z.card ≤ U.totalDegree + 1 ∧
      ∀ s t : k, eval (s • p + t • δ) U = 0 → ∃ z ∈ Z, ∃ c : k, s • p + t • δ = c • z := by
  classical
  set π : Polynomial k := aeval (fun i => Polynomial.C (p i) + Polynomial.X * Polynomial.C (δ i)) U with hπ
  have w000881 : ∀ t : k, π.eval t = eval (p + t • δ) U := fun t => by
    rw [← Polynomial.coe_aeval_eq_eval, hπ, comp_aeval_apply, aeval_eq_eval]
    exact congrArg (fun y => eval y U) (funext fun i => by
      simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rfl)
  have h0 : π ≠ 0 := fun e => hp (by simpa [e] using (w000881 0).symm)
  have w795580 : π.natDegree ≤ U.totalDegree * 1 := aeval_natDegree_le U le_rfl _ fun i => by compute_degree
  refine ⟨insert δ (π.roots.toFinset.image fun t => p + t • δ), (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    (Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' π).trans (by omega))))),
    fun s t h => ?_⟩
  by_cases hs : s = 0
  · exact ⟨δ, Finset.mem_insert_self _ _, t, by simp [hs]⟩
  have e : s • p + t • δ = s • (p + (t / s) • δ) := by rw [smul_add, smul_smul, mul_div_cancel₀ _ hs]
  refine ⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ?_), s, e⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots h0, Polynomial.IsRoot, w000881]
  rw [e, ← aeval_eq_eval, w399216 hU.2, aeval_eq_eval] at h
  exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hs)

end E291425
