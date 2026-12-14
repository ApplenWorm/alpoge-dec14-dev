import P.M28426

noncomputable section
namespace w439130.D
open Polynomial Module

section
variable {K : Type} [Field K]

def w302350 (G : K[X][X]) (E : K[X]) (i : ℕ) : K[X][X] →ₗ[K] K[X] :=
  (modByMonicHom E).comp (((lcoeff K[X] i).comp (modByMonicHom G)).restrictScalars K)

theorem w949351 (G : K[X][X]) (E : K[X]) (i : ℕ) (x : K[X][X]) :
    w302350 G E i x = (x %ₘ G).coeff i %ₘ E := by
  simp [w302350]

def w711645 (G : K[X][X]) (E : K[X]) (N : ℕ) (x : K[X][X]) : K[X][X] :=
  ∑ i ∈ Finset.range N, monomial i (w302350 G E i x)

def w591071 (G : K[X][X]) (E : K[X]) (N : ℕ) (x : K[X][X]) : K[X][X] :=
  ∑ i ∈ Finset.range N, monomial i ((x %ₘ G).coeff i /ₘ E)

theorem w448782 {G : K[X][X]} (hG : G.Monic) {N : ℕ} (hN : G.natDegree = N) (w595136 : N ≠ 0)
    (E : K[X]) (x : K[X][X]) :
    x = G * (x /ₘ G) + C E * w591071 G E N x + w711645 G E N x := by
  have w417284 : G ≠ 1 := by
    rintro rfl
    rw [natDegree_one] at hN
    exact w595136 hN.symm
  have h2 : x %ₘ G = ∑ i ∈ Finset.range N, monomial i ((x %ₘ G).coeff i) :=
    as_sum_range' _ _ (by rw [← hN]; exact natDegree_modByMonic_lt x hG w417284)
  have h4 : x %ₘ G = C E * w591071 G E N x + w711645 G E N x := by
    conv_lhs => rw [h2]
    rw [w591071, w711645, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [w949351, C_mul_monomial, ← map_add, add_comm, modByMonic_add_div ((x %ₘ G).coeff i) E]
  linear_combination -(modByMonic_add_div x G) + h4

theorem w057971 (G : K[X][X]) (E : K[X]) (N : ℕ) (x : K[X][X]) (i : ℕ) :
    (w711645 G E N x).coeff i = if i < N then w302350 G E i x else 0 := by
  simp [w711645, coeff_monomial]

def w263987 (N M : ℕ) : (Fin N → degreeLT K M) →ₗ[K] K[X][X] :=
  ∑ i : Fin N, ((monomial (i : ℕ)).restrictScalars K).comp ((degreeLT K M).subtype.comp (LinearMap.proj i))

theorem w908690 (N M : ℕ) (v : Fin N → degreeLT K M) :
    w263987 N M v = ∑ i : Fin N, monomial (i : ℕ) (v i : K[X]) := by
  simp [w263987, LinearMap.sum_apply]

def w530982 (G : K[X][X]) (I : Ideal (AdjoinRoot G)) : K[X][X] →ₗ[K] AdjoinRoot G ⧸ I where
  toFun x := Ideal.Quotient.mk I (AdjoinRoot.mk G x)
  map_add' x y := by simp only [map_add]
  map_smul' r x := by
    have h : AdjoinRoot.mk G (algebraMap K K[X][X] r) = algebraMap K (AdjoinRoot G) r := by
      rw [Polynomial.algebraMap_apply, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq', RingHom.comp_apply]
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, h, Ideal.Quotient.mk_algebraMap]

theorem w086518 {ι D Q : Type} [Fintype ι] [AddCommGroup D] [Module K D]
    [FiniteDimensional K D] [AddCommGroup Q] [Module K Q] (ℓ : ι → D →ₗ[K] K) (φ : D →ₗ[K] Q)
    (h : Fintype.card ι < finrank K (LinearMap.range φ)) : ∃ v, (∀ j, ℓ j v = 0) ∧ φ v ≠ 0 := by
  by_contra hcon
  have hle : LinearMap.ker (LinearMap.pi ℓ) ≤ LinearMap.ker φ := by
    intro v w573381
    rw [LinearMap.mem_ker] at w573381 ⊢
    by_contra w713276
    exact hcon ⟨v, fun j => by simpa using congrFun w573381 j, w713276⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker (LinearMap.pi ℓ)
  have h2 := LinearMap.finrank_range_add_finrank_ker φ
  have h3 := Submodule.finrank_mono hle
  have h4 : finrank K (LinearMap.range (LinearMap.pi ℓ)) ≤ Fintype.card ι :=
    (Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card K).le
  omega

theorem w182887 {r : K[X]} {M T : ℕ} (hr : r.natDegree < M)
    (h : ∀ m < T, r.coeff (M - 1 - m) = 0) (hr0 : r ≠ 0) : r.natDegree + T ≤ M := by
  by_contra hlt
  have h' := h (M - 1 - r.natDegree) (by omega)
  rw [show M - 1 - (M - 1 - r.natDegree) = r.natDegree by omega, coeff_natDegree] at h'
  exact hr0 (leadingCoeff_eq_zero.1 h')

theorem w539003 (N k a q : ℕ) :
    Fintype.card ((Σ i : Fin N, Fin (k + a * i)) ⊕ (Σ i : Fin N, Fin (k + q + a * i))) =
      2 * (N * k) + N * q + a * (N * (N - 1)) := by
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
  simp only [Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun i => k + a * i) N,
    Fin.sum_univ_eq_sum_range (fun i => k + q + a * i) N, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, smul_eq_mul]
  rw [← Finset.sum_range_id_mul_two N, ← Finset.mul_sum]
  ring


theorem w477886 (G : K[X][X]) (I : Ideal (AdjoinRoot G)) (x : K[X][X]) :
    w530982 G I x = Ideal.Quotient.mk I (AdjoinRoot.mk G x) := rfl

theorem w137311 {Δ : K[X]} (h : Δ ≠ 0) (p : ℕ) :
    ∃ E : K[X], E.Monic ∧ E.natDegree = p * Δ.natDegree ∧ ∃ w : K, E = Δ ^ p * C w :=
  ⟨Δ ^ p * C (leadingCoeff (Δ ^ p))⁻¹, monic_mul_leadingCoeff_inv (pow_ne_zero _ h),
    by rw [natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.2 (pow_ne_zero _ h))), natDegree_pow], _, rfl⟩

end

theorem w401206 (hS1 : w003172) : w075576 := by
  intro K _ _ p _ _ a N G b c Δ hA hp
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have ha := hA.a1
  have hN := hA.N2
  have w595136 : N ≠ 0 := by omega
  have hδ : 0 < a * N * (N - 1) := Nat.mul_pos (Nat.mul_pos ha (by omega)) (by omega)
  have w647932 : Δ ≠ 0 := by
    intro h
    have h' := hA.w305798
    rw [h, natDegree_zero] at h'
    omega
  obtain ⟨E, w132949, w744559, w, w950536⟩ := w137311 w647932 p
  have hM : E.natDegree = p * (a * N * (N - 1)) := by rw [w744559, hA.w305798]
  have w400209 : E ≠ 1 := by
    rintro rfl
    rw [natDegree_one] at hM
    exact (Nat.mul_pos hp0 hδ).ne hM
  have : IsDomain (AdjoinRoot G) :=
    AdjoinRoot.isDomain_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hA.w403806)
  have w142122 : AdjoinRoot.mk G (C Δ) = AdjoinRoot.mk G b * AdjoinRoot.mk G (derivative G) := by
    rw [← map_mul]
    exact AdjoinRoot.mk_eq_mk.mpr hA.hb
  have w055743 : AdjoinRoot.mk G b ≠ 0 := by
    intro h0
    have h1 : G ∣ C Δ := by rw [← AdjoinRoot.mk_eq_zero, w142122, h0, zero_mul]
    have h2 := natDegree_le_of_dvd h1 (C_ne_zero.2 w647932)
    rw [natDegree_C, hA.deg] at h2
    omega
  set I := Ideal.span {AdjoinRoot.mk G (derivative G ^ p)} with hI
  have hCE : ∀ z, AdjoinRoot.mk G (C E * z) ∈ I := by
    intro z
    have h : AdjoinRoot.mk G (C E * z) = AdjoinRoot.mk G (derivative G ^ p) *
        (AdjoinRoot.mk G b ^ p * AdjoinRoot.mk G (C (C w)) * AdjoinRoot.mk G z) := by
      simp only [w950536, map_mul, map_pow, w142122]
      ring
    rw [h]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have : Module.Finite K (degreeLT K E.natDegree) := Module.Finite.equiv (degreeLTEquiv K E.natDegree).symm
  have hmem : ∀ i x, w302350 G E i x ∈ degreeLT K E.natDegree := fun i x => by
    rw [mem_degreeLT, w949351, ← degree_eq_natDegree w132949.ne_zero]
    exact degree_modByMonic_lt _ w132949
  have hlt : ∀ i x, (w302350 G E i x).natDegree < E.natDegree := fun i x => by
    rw [w949351]
    exact natDegree_modByMonic_lt _ w132949 w400209
  have hsurj : LinearMap.range ((w530982 G I).comp (w263987 N E.natDegree)) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, rfl⟩ := AdjoinRoot.mk_surjective y
    refine ⟨fun i => ⟨w302350 G E i x, hmem i x⟩, ?_⟩
    have h1 : w263987 N E.natDegree (fun i => ⟨w302350 G E i x, hmem i x⟩) = w711645 G E N x := by
      rw [w908690, w711645]
      exact Fin.sum_univ_eq_sum_range (fun i => monomial i (w302350 G E i x)) N
    rw [LinearMap.comp_apply, h1, w477886, Ideal.Quotient.eq, ← map_sub]
    have hx := w448782 hA.monic hA.deg w595136 E x
    have h2 : w711645 G E N x - x = -(C E * w591071 G E N x) - G * (x /ₘ G) := by linear_combination -hx
    rw [h2, map_sub, map_neg, map_mul (AdjoinRoot.mk G) G, AdjoinRoot.mk_self, zero_mul, sub_zero]
    exact neg_mem (hCE _)
  have hrank : p * (2 * N + 1) ≤ finrank K (LinearMap.range
      ((LinearMap.mulLeft K (Ideal.Quotient.mk I (AdjoinRoot.mk G (v409239 G ^ p)))).comp
        ((w530982 G I).comp (w263987 N E.natDegree)))) := by
    rw [LinearMap.range_comp_of_range_eq_top _ hsurj]
    exact hS1 K p a N G b c Δ hA hp
  obtain ⟨k, hk⟩ : ∃ k, k = w456038 p N + 2 * a * N := ⟨_, rfl⟩
  have hcard : Fintype.card ((Σ i : Fin N, Fin (k + a * i)) ⊕ (Σ i : Fin N, Fin (k + 2 * p + a * i))) <
      p * (2 * N + 1) := by
    rw [w539003]
    have w578897 : w456038 p N * (4 * N) + 1 ≤ p + 4 * N := by
      have h := Nat.div_mul_le_self (p + 4 * N - 1) (4 * N)
      change (p + 4 * N - 1) / (4 * N) * (4 * N) + 1 ≤ p + 4 * N
      generalize (p + 4 * N - 1) / (4 * N) * (4 * N) = Z at h ⊢
      omega
    have hT : a * (N * (N - 1)) ≤ a * (N * N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have w863424 : 4 * N ≤ 2 * (a * (N * N)) := by nlinarith
    have hp' : 12 * (a * (N * N)) < p := by nlinarith [hp]
    subst hk
    nlinarith
  obtain ⟨v, w573381, hφ⟩ := w086518
    (Sum.elim
      (fun j : Σ i : Fin N, Fin (k + a * i) => (lcoeff K (E.natDegree - 1 - j.2)).comp
        ((w302350 G E j.1).comp ((LinearMap.mulLeft K (-(b ^ p * c))).comp (w263987 N E.natDegree))))
      (fun j : Σ i : Fin N, Fin (k + 2 * p + a * i) => (lcoeff K (E.natDegree - 1 - j.2)).comp
        ((w302350 G E j.1).comp
          ((LinearMap.mulLeft K (-(b ^ p * v409239 G ^ p))).comp (w263987 N E.natDegree)))))
    ((LinearMap.mulLeft K (Ideal.Quotient.mk I (AdjoinRoot.mk G (v409239 G ^ p)))).comp
        ((w530982 G I).comp (w263987 N E.natDegree)))
    (hcard.trans_le hrank)
  obtain ⟨qs, hqs⟩ : ∃ qs, qs = w263987 N E.natDegree v := ⟨_, rfl⟩
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, w477886, ← hqs] at hφ
  have w206033 : ∀ i (hi : i < N), ∀ m < k + a * i,
      (w302350 G E i (-(b ^ p * c) * qs)).coeff (E.natDegree - 1 - m) = 0 := by
    intro i hi m hm
    have h := w573381 (Sum.inl ⟨⟨i, hi⟩, ⟨m, hm⟩⟩)
    simp only [Sum.elim_inl, LinearMap.comp_apply, lcoeff_apply, LinearMap.mulLeft_apply, ← hqs] at h
    exact h
  have w215883 : ∀ i (hi : i < N), ∀ m < k + 2 * p + a * i,
      (w302350 G E i (-(b ^ p * v409239 G ^ p) * qs)).coeff (E.natDegree - 1 - m) = 0 := by
    intro i hi m hm
    have h := w573381 (Sum.inr ⟨⟨i, hi⟩, ⟨m, hm⟩⟩)
    simp only [Sum.elim_inr, LinearMap.comp_apply, lcoeff_apply, LinearMap.mulLeft_apply, ← hqs] at h
    exact h
  have hx1 := w448782 hA.monic hA.deg w595136 E (-(b ^ p * c) * qs)
  have hx2 := w448782 hA.monic hA.deg w595136 E (-(b ^ p * v409239 G ^ p) * qs)
  have w904761 : C E = C (Δ ^ p) * C (C w) := by rw [w950536, map_mul]
  rw [w904761] at hx1 hx2
  obtain ⟨w020806, hqt⟩ : ∃ w020806, w020806 = -(C (C w) * w591071 G E N (-(b ^ p * v409239 G ^ p) * qs)) := ⟨_, rfl⟩
  obtain ⟨R', hR'⟩ : ∃ R', R' = w711645 G E N (-(b ^ p * v409239 G ^ p) * qs) := ⟨_, rfl⟩
  have w596742 : G ∣ C (Δ ^ p) * w020806 - b ^ p * v409239 G ^ p * qs - R' :=
    ⟨(-(b ^ p * v409239 G ^ p) * qs) /ₘ G, by rw [hqt, hR']; linear_combination hx2⟩
  refine ⟨-(C (C w) * w591071 G E N (-(b ^ p * c) * qs)), qs, w020806, w711645 G E N (-(b ^ p * c) * qs), R',
    ⟨⟨(-(b ^ p * c) * qs) /ₘ G, by linear_combination hx1⟩, w596742⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i hi
    rw [w057971] at hi ⊢
    split_ifs at hi ⊢ with w999028
    · have h := w182887 (hlt _ _) (w206033 i w999028) hi
      rw [hM, hk] at h
      have h' : (((w302350 G E i (-(b ^ p * c) * qs)).natDegree + (w456038 p N + 2 * a * N + a * i) : ℕ) : ℤ) ≤
          ((p * (a * N * (N - 1)) : ℕ) : ℤ) := by exact_mod_cast h
      push_cast at h' ⊢
      linarith
    · exact absurd rfl hi
  · intro i hi
    rw [hR', w057971] at hi
    rw [hR', w057971]
    split_ifs at hi ⊢ with w999028
    · have h := w182887 (hlt _ _) (w215883 i w999028) hi
      rw [hM, hk] at h
      have h' : (((w302350 G E i (-(b ^ p * v409239 G ^ p) * qs)).natDegree + (w456038 p N + 2 * a * N + 2 * p + a * i) :
          ℕ) : ℤ) ≤ ((p * (a * N * (N - 1)) : ℕ) : ℤ) := by exact_mod_cast h
      push_cast at h' ⊢
      linarith
    · exact absurd rfl hi
  · intro hdvd
    apply hφ
    have h3 : G ∣ C (Δ ^ p) * w020806 - b ^ p * v409239 G ^ p * qs := by
      have h := dvd_add w596742 hdvd
      rwa [sub_add_cancel] at h
    have h4 := AdjoinRoot.mk_eq_mk.mpr h3
    have h5 : AdjoinRoot.mk G (v409239 G ^ p * qs) = AdjoinRoot.mk G (derivative G ^ p) * AdjoinRoot.mk G w020806 := by
      apply mul_left_cancel₀ (pow_ne_zero p w055743)
      simp only [map_mul, map_pow, w142122] at h4 ⊢
      linear_combination -h4
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, h5]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

end w439130.D
