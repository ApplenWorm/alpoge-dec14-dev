import P.M51532

noncomputable section
namespace w403962.w897473
open Polynomial Module

section
variable {K : Type} [Field K]

private def w302350 (G : K[X][X]) (E : K[X]) (i : ℕ) : K[X][X] →ₗ[K] K[X] :=
  (modByMonicHom E).comp (((lcoeff K[X] i).comp (modByMonicHom G)).restrictScalars K)

private theorem w949351 (G : K[X][X]) (E : K[X]) (i : ℕ) (x : K[X][X]) :
    w302350 G E i x = (x %ₘ G).coeff i %ₘ E := by
  simp [w302350]

private def w711645 (G : K[X][X]) (E : K[X]) (N : ℕ) (x : K[X][X]) : K[X][X] :=
  ∑ i ∈ Finset.range N, monomial i (w302350 G E i x)

private def w591071 (G : K[X][X]) (E : K[X]) (N : ℕ) (x : K[X][X]) : K[X][X] :=
  ∑ i ∈ Finset.range N, monomial i ((x %ₘ G).coeff i /ₘ E)

private theorem w448782 {G : K[X][X]} (hG : G.Monic) {N : ℕ}
    (hN : G.natDegree = N) (w595136 : N ≠ 0) (E : K[X]) (x : K[X][X]) :
    x = G * (x /ₘ G) + C E * w591071 G E N x + w711645 G E N x := by
  have w417284 : G ≠ 1 := by
    rintro rfl
    exact w595136 (by simpa using hN.symm)
  have h : x %ₘ G = C E * w591071 G E N x + w711645 G E N x := by
    rw [as_sum_range' (x %ₘ G) N (hN ▸ natDegree_modByMonic_lt x hG w417284), w591071, w711645,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [w949351, C_mul_monomial, ← map_add, add_comm, modByMonic_add_div]
  linear_combination -(modByMonic_add_div x G) + h

private theorem w057971 (G : K[X][X]) (E : K[X]) (N : ℕ) (x : K[X][X]) (i : ℕ) :
    (w711645 G E N x).coeff i = if i < N then w302350 G E i x else 0 := by
  simp [w711645, coeff_monomial]

private def w263987 (N M : ℕ) : (Fin N → degreeLT K M) →ₗ[K] K[X][X] :=
  ∑ i : Fin N,
    ((monomial (i : ℕ)).restrictScalars K).comp ((degreeLT K M).subtype.comp (LinearMap.proj i))

private theorem w908690 (N M : ℕ) (v : Fin N → degreeLT K M) :
    w263987 N M v = ∑ i : Fin N, monomial (i : ℕ) (v i : K[X]) := by
  simp [w263987, LinearMap.sum_apply]

private def w530982 (G : K[X][X]) (I : Ideal (AdjoinRoot G)) : K[X][X] →ₗ[K] AdjoinRoot G ⧸ I where
  toFun x := Ideal.Quotient.mk I (AdjoinRoot.mk G x)
  map_add' x y := by simp only [map_add]
  map_smul' r x := by
    have h : AdjoinRoot.mk G (algebraMap K K[X][X] r) = algebraMap K (AdjoinRoot G) r := by
      rw [Polynomial.algebraMap_apply, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq',
        RingHom.comp_apply]
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, h,
      Ideal.Quotient.mk_algebraMap]

private theorem w477886 (G : K[X][X]) (I : Ideal (AdjoinRoot G)) (x : K[X][X]) :
    w530982 G I x = Ideal.Quotient.mk I (AdjoinRoot.mk G x) := rfl

private theorem w086518 {ι D Q : Type} [Fintype ι] [AddCommGroup D]
    [Module K D] [FiniteDimensional K D] [AddCommGroup Q] [Module K Q] (ℓ : ι → D →ₗ[K] K)
    (φ : D →ₗ[K] Q) (h : Fintype.card ι < finrank K (LinearMap.range φ)) :
    ∃ v, (∀ j, ℓ j v = 0) ∧ φ v ≠ 0 := by
  by_contra hcon
  have hle : LinearMap.ker (LinearMap.pi ℓ) ≤ LinearMap.ker φ := fun v w573381 => by
    rw [LinearMap.mem_ker] at w573381 ⊢
    by_contra w713276
    exact hcon ⟨v, fun j => by simpa using congrFun w573381 j, w713276⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker (LinearMap.pi ℓ)
  have h2 := LinearMap.finrank_range_add_finrank_ker φ
  have h3 := Submodule.finrank_mono hle
  have h4 : finrank K (LinearMap.range (LinearMap.pi ℓ)) ≤ Fintype.card ι :=
    (Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card K).le
  omega

private theorem w182887 {r : K[X]} {M T : ℕ} (hr : r.natDegree < M)
    (h : ∀ m < T, r.coeff (M - 1 - m) = 0) (hr0 : r ≠ 0) : r.natDegree + T ≤ M := by
  by_contra hlt
  have h' := h (M - 1 - r.natDegree) (by omega)
  rw [show M - 1 - (M - 1 - r.natDegree) = r.natDegree by omega, coeff_natDegree] at h'
  exact hr0 (leadingCoeff_eq_zero.1 h')

private theorem w539003 (N k a q : ℕ) :
    Fintype.card ((Σ i : Fin N, Fin (k + a * i)) ⊕ (Σ i : Fin N, Fin (k + q + a * i))) =
      2 * (N * k) + N * q + a * (N * (N - 1)) := by
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun i => k + a * i) N,
    Fin.sum_univ_eq_sum_range (fun i => k + q + a * i) N, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [← Finset.sum_range_id_mul_two N, ← Finset.mul_sum]
  ring

private theorem w731278 {p a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N)
    (hp : 12 * a * N ^ 2 < p) :
    2 * (N * (w845526 p N + 2 * a * N)) + N * (2 * p) + a * (N * (N - 1)) <
      p * (2 * N + 1) := by
  have hk : w845526 p N * (4 * N) + 1 ≤ p + 4 * N := by
    have h := Nat.div_mul_le_self (p + 4 * N - 1) (4 * N)
    unfold w845526
    omega
  have hT : a * (N * (N - 1)) ≤ a * (N * N) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have w863424 : 4 * N ≤ 2 * (a * (N * N)) := by nlinarith
  have hp' : 12 * (a * (N * N)) < p := by nlinarith
  nlinarith

end

theorem w890505 {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime]
    [CharP K p] {a N : ℕ}
    {G b c : K[X][X]} {Δ : K[X]} (hA : w193718 p a N G b c Δ) (hp : 12 * a * N ^ 2 < p) :
    ∃ q qs w020806 R R' : K[X][X], w660772 p G b c Δ q qs w020806 R R' ∧
      w532386 p a N ((w845526 p N + 2 * a * N : ℕ) : ℤ) R R' ∧ ¬ G
        ∣ R' := by
  have w595136 : N ≠ 0 := by have := hA.two_le; omega
  have hδ : 0 < p * (a * N * (N - 1)) := Nat.mul_pos (Fact.out : p.Prime).pos
    (Nat.mul_pos (Nat.mul_pos hA.one_le (by omega)) (by have := hA.two_le; omega))
  have w647932 : Δ ≠ 0 := by
    rintro rfl
    have h := hA.w060258
    rw [natDegree_zero] at h
    exact hδ.ne' (by rw [← h, mul_zero])
  set E := Δ ^ p * C (leadingCoeff (Δ ^ p))⁻¹ with hE
  set w := (leadingCoeff (Δ ^ p))⁻¹
  have w132949 : E.Monic := monic_mul_leadingCoeff_inv (pow_ne_zero _ w647932)
  have hM : E.natDegree = p * (a * N * (N - 1)) := by
    rw [hE, natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.2 (pow_ne_zero _ w647932))),
      natDegree_pow, hA.w060258]
  have w400209 : E ≠ 1 := by
    rintro h
    rw [h, natDegree_one] at hM
    exact hδ.ne hM
  have : IsDomain (AdjoinRoot G) :=
    AdjoinRoot.isDomain_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp
      hA.irreducible)
  have w142122 : AdjoinRoot.mk G (C Δ) = AdjoinRoot.mk G b * AdjoinRoot.mk G (derivative G) := by
    rw [← map_mul]
    exact AdjoinRoot.mk_eq_mk.mpr hA.w577594
  have w055743 : AdjoinRoot.mk G b ≠ 0 := by
    intro h0
    have h1 : G ∣ C Δ := by rw [← AdjoinRoot.mk_eq_zero, w142122, h0, zero_mul]
    have h2 := natDegree_le_of_dvd h1 (C_ne_zero.2 w647932)
    rw [natDegree_C, hA.natDegree_eq] at h2
    exact w595136 (Nat.le_zero.1 h2)
  set I := Ideal.span {AdjoinRoot.mk G (derivative G ^ p)}
  have hCE : ∀ z, AdjoinRoot.mk G (C E * z) ∈ I := fun z => by
    have h : AdjoinRoot.mk G (C E * z) = AdjoinRoot.mk G (derivative G ^ p) *
        (AdjoinRoot.mk G b ^ p * AdjoinRoot.mk G (C (C w)) * AdjoinRoot.mk G z) := by
      simp only [hE, map_mul, map_pow, w142122]
      ring
    rw [h]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have : Module.Finite K (degreeLT K E.natDegree) :=
    Module.Finite.equiv (degreeLTEquiv K E.natDegree).symm
  have hmem : ∀ i x, w302350 G E i x ∈ degreeLT K E.natDegree := fun i x => by
    rw [mem_degreeLT, w949351, ← degree_eq_natDegree w132949.ne_zero]
    exact degree_modByMonic_lt _ w132949
  have hlt : ∀ i x, (w302350 G E i x).natDegree < E.natDegree := fun i x => by
    rw [w949351]
    exact natDegree_modByMonic_lt _ w132949 w400209
  set S := w263987 N E.natDegree (K := K)
  have hsurj : LinearMap.range ((w530982 G I).comp S) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, rfl⟩ := AdjoinRoot.mk_surjective y
    refine ⟨fun i => ⟨w302350 G E i x, hmem i x⟩, ?_⟩
    have h1 : S (fun i => ⟨w302350 G E i x, hmem i x⟩) = w711645 G E N x := by
      rw [w908690, w711645]
      exact Fin.sum_univ_eq_sum_range (fun i => monomial i (w302350 G E i x)) N
    have hx := w448782 hA.monic hA.natDegree_eq w595136 E x
    rw [LinearMap.comp_apply, h1, w477886, Ideal.Quotient.eq, ← map_sub,
      show w711645 G E N x - x = -(C E * w591071 G E N x) - G * (x /ₘ G) by
        linear_combination -hx,
      map_sub, map_neg, map_mul (AdjoinRoot.mk G) G, AdjoinRoot.mk_self, zero_mul, sub_zero]
    exact neg_mem (hCE _)
  set φ := (LinearMap.mulLeft K (Ideal.Quotient.mk I (AdjoinRoot.mk G (w950630 G ^ p)))).comp
    ((w530982 G I).comp S)
  have hrank : p * (2 * N + 1) ≤ finrank K (LinearMap.range φ) := by
    rw [LinearMap.range_comp_of_range_eq_top _ hsurj]
    exact w940527 K p a N G b c Δ hA hp
  set k := w845526 p N + 2 * a * N
  set w625884 := fun j : Σ i : Fin N, Fin (k + a * i) => (lcoeff K (E.natDegree - 1 - j.2)).comp
    ((w302350 G E j.1).comp ((LinearMap.mulLeft K (-(b ^ p * c))).comp S))
  set w702705 := fun j : Σ i : Fin N, Fin (k + 2 * p + a * i) =>
    (lcoeff K (E.natDegree - 1 - j.2)).comp
      ((w302350 G E j.1).comp ((LinearMap.mulLeft K (-(b ^ p * w950630 G ^ p))).comp S))
  have hcard : Fintype.card ((Σ i : Fin N, Fin (k + a * i)) ⊕
      (Σ i : Fin N, Fin (k + 2 * p + a * i))) < p * (2 * N + 1) := by
    rw [w539003]
    exact w731278 hA.one_le hA.two_le hp
  obtain ⟨v, w573381, hφ⟩ :=
    w086518 (Sum.elim w625884 w702705) φ (hcard.trans_le hrank)
  set qs := S v
  have w206033 : ∀ i (hi : i < N), ∀ m < k + a * i,
      (w302350 G E i (-(b ^ p * c) * qs)).coeff (E.natDegree - 1 - m) = 0 :=
    fun i hi m hm => w573381 (Sum.inl ⟨⟨i, hi⟩, ⟨m, hm⟩⟩)
  have w215883 : ∀ i (hi : i < N), ∀ m < k + 2 * p + a * i,
      (w302350 G E i (-(b ^ p * w950630 G ^ p) * qs)).coeff (E.natDegree - 1 - m) = 0 :=
    fun i hi m hm => w573381 (Sum.inr ⟨⟨i, hi⟩, ⟨m, hm⟩⟩)
  have hx1 := w448782 hA.monic hA.natDegree_eq w595136 E (-(b ^ p * c) * qs)
  have hx2 := w448782 hA.monic hA.natDegree_eq w595136 E
    (-(b ^ p * w950630 G ^ p) * qs)
  have w375773 : C E = C (Δ ^ p) * C (C w) := by rw [hE, map_mul]
  rw [w375773] at hx1 hx2
  set w020806 := -(C (C w) * w591071 G E N (-(b ^ p * w950630 G ^ p) * qs))
  set R' := w711645 G E N (-(b ^ p * w950630 G ^ p) * qs)
  have w596742 : G ∣ C (Δ ^ p) * w020806 - b ^ p * w950630 G ^ p * qs - R' :=
    ⟨(-(b ^ p * w950630 G ^ p) * qs) /ₘ G, by linear_combination hx2⟩
  have w696798 : ∀ (x : K[X][X]) (j : ℕ),
      (∀ i (hi : i < N), ∀ m < k + j + a * i,
        (w302350 G E i x).coeff (E.natDegree - 1 - m) = 0) →
      w476273 a ((p * (a * N * (N - 1)) : ℕ) - (k : ℤ) - j) (w711645 G E N x) := by
    intro x j hc i hi
    rw [w057971] at hi ⊢
    split_ifs at hi ⊢ with w999028
    · have h := w182887 (hlt _ _) (hc i w999028) hi
      rw [hM] at h
      have h' : ((w302350 G E i x).natDegree + (k + j + a * i) : ℤ) ≤
          ((p * (a * N * (N - 1)) : ℕ) : ℤ) := by exact_mod_cast h
      linarith
    · exact absurd rfl hi
  refine ⟨-(C (C w) * w591071 G E N (-(b ^ p * c) * qs)), qs, w020806,
    w711645 G E N (-(b ^ p * c) * qs), R',
    ⟨⟨(-(b ^ p * c) * qs) /ₘ G, by linear_combination hx1⟩, w596742⟩,
    ⟨by simpa using w696798 _ 0 (by simpa using w206033),
      by simpa [R'] using w696798 _ (2 * p) w215883⟩, ?_⟩
  intro hdvd
  apply hφ
  have h4 := AdjoinRoot.mk_eq_mk.mpr (by simpa using dvd_add w596742 hdvd :
    G ∣ C (Δ ^ p) * w020806 - b ^ p * w950630 G ^ p * qs)
  have h5 : AdjoinRoot.mk G (w950630 G ^ p * qs) =
      AdjoinRoot.mk G (derivative G ^ p) * AdjoinRoot.mk G w020806 := by
    apply mul_left_cancel₀ (pow_ne_zero p w055743)
    simp only [map_mul, map_pow, w142122] at h4 ⊢
    linear_combination -h4
  simp only [φ, LinearMap.comp_apply, LinearMap.mulLeft_apply, w477886]
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, h5]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

end w403962.w897473
