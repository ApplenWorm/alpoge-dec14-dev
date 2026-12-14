import P.M98757

noncomputable section

namespace w439130.w893729.v287062

open w285463 AlgebraicGeometry Polynomial IntermediateField KaehlerDifferential
open scoped TensorProduct

namespace w380462

local notation "𝐗" => Polynomial.X

theorem w571375 : (Ideal.span {(5 : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by norm_num)).mpr (Int.prime_iff_natAbs_prime.mpr (by norm_num))

theorem w190736 : Ideal.span {(5 : ℤ)} ≠ ⊥ := by
  simp

def w269817 : IsDedekindDomain.HeightOneSpectrum ℤ :=
  IsDedekindDomain.HeightOneSpectrum.ofPrime (Ideal.prime_of_isPrime w190736 w571375)

def w045111 : ValuationSubring ℚ := IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime ℚ w269817

theorem w853126 : w269817.asIdeal = Ideal.span {(5 : ℤ)} :=
  IsDedekindDomain.HeightOneSpectrum.ofPrime_asIdeal _

instance w438340 : IsLocalization.AtPrime w045111 w269817.asIdeal := by
  open IsDedekindDomain.HeightOneSpectrum in
  exact instIsLocalizationPrimeComplAsIdealSubtypeMemValuationSubringValuationSubringAtPrime
    (K := ℚ) w269817

instance w195505 : IsDiscreteValuationRing w045111 :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ (w853126 ▸ w190736) w045111

theorem w905492 (n : ℤ) (h : ¬ (5 : ℤ) ∣ n) : IsUnit (algebraMap ℤ w045111 n) :=
  (IsLocalization.AtPrime.isUnit_to_map_iff w045111 w269817.asIdeal n).mpr
    (by simpa [Ideal.primeCompl, w853126, Ideal.mem_span_singleton] using h)

theorem w128266 : ¬ IsUnit (5 : w045111) := by
  have := (IsLocalization.AtPrime.isUnit_to_map_iff w045111 w269817.asIdeal 5).not.mpr
    (by simp [Ideal.primeCompl, w853126])
  simpa using this

theorem v254817 : w045111 ≠ ⊤ := by
  intro h
  apply w128266
  have hm : ((5 : ℚ))⁻¹ ∈ w045111 := h ▸ ValuationSubring.mem_top _
  have h5 : ((5 : w045111) : ℚ) = 5 := map_ofNat w045111.subtype 5
  refine ⟨⟨5, ⟨_, hm⟩, ?_, ?_⟩, rfl⟩ <;> ext <;> simp [h5]

theorem w217001 : IsUnit (2 : w045111) := by
  simpa using w905492 2 (by norm_num)

theorem w591228 : IsUnit (46128 : w045111) := by
  simpa using w905492 46128 (by norm_num)

def A : w045111[X] := 𝐗 ^ 8 - 5 * 𝐗 ^ 6 - 𝐗 ^ 2 + 5

def B : w045111[X] := 5 * 𝐗 ^ 8 - 𝐗 ^ 6 - 5 * 𝐗 ^ 2 + 1

theorem w581526 (R : Type) [CommRing R] :
    derivative (𝐗 ^ 8 - 5 * 𝐗 ^ 6 - 𝐗 ^ 2 + 5 : R[X]) = 8 * 𝐗 ^ 7 - 30 * 𝐗 ^ 5 - 2 * 𝐗 := by
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_ofNat]
  simp only [Nat.cast_ofNat, C_ofNat]
  ring

theorem w316289 (R : Type) [CommRing R] :
    derivative (5 * 𝐗 ^ 8 - 𝐗 ^ 6 - 5 * 𝐗 ^ 2 + 1 : R[X]) = 40 * 𝐗 ^ 7 - 6 * 𝐗 ^ 5 - 10 * 𝐗 := by
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_ofNat,
    derivative_one]
  simp only [Nat.cast_ofNat, C_ofNat]
  ring

theorem w764535 : derivative A = 8 * 𝐗 ^ 7 - 30 * 𝐗 ^ 5 - 2 * 𝐗 := w581526 _

theorem w772053 : derivative B = 40 * 𝐗 ^ 7 - 6 * 𝐗 ^ 5 - 10 * 𝐗 := w316289 _

theorem w796762 : A.natDegree = 8 := by
  simp only [A]
  compute_degree!

theorem w465936 : A.Monic := by
  simp only [A]
  monicity!

theorem w722952 : A.reverse = B := by
  rw [Polynomial.reverse, w796762, A, B]
  simp only [← C_ofNat, reflect_add, reflect_sub, reflect_C_mul_X_pow, reflect_monomial,
    reflect_C]
  rw [revAt_le (by norm_num), revAt_le (by norm_num), revAt_le (by norm_num)]
  simp
  ring

theorem w589840 : (-1016 * 𝐗 ^ 5 + 1210 * 𝐗 ^ 3 + 9150 * 𝐗) * A +
    (127 * 𝐗 ^ 6 - 310 * 𝐗 ^ 4 - 1550 * 𝐗 ^ 2 - 189) * derivative A = 46128 * 𝐗 := by
  rw [w764535, A]
  ring

theorem w983849 : (-189000 * 𝐗 ^ 6 - 21850 * 𝐗 ^ 4 - 4990 * 𝐗 ^ 2 + 46128) * B +
    (23625 * 𝐗 ^ 7 + 1550 * 𝐗 ^ 5 + 310 * 𝐗 ^ 3 - 23563 * 𝐗) * derivative B = 46128 := by
  rw [w772053, B]
  ring

theorem w947746 {R : Type*} [CommRing R] {f g u v w : R} (hw : IsUnit w)
    (h : u * f + v * g = w) : IsCoprime f g := by
  obtain ⟨w', hw'⟩ := hw.exists_left_inv
  exact ⟨w' * u, w' * v, by rw [← hw', ← h]; ring⟩

theorem w453561 : IsUnit (46128 : w045111[X]) := by
  rw [← C_ofNat]
  exact isUnit_C.mpr w591228

theorem w824919 : IsCoprime B (derivative B) := w947746 w453561 w983849

theorem w440640 : A.map w045111.subtype = 𝐗 ^ 8 - 5 * 𝐗 ^ 6 - 𝐗 ^ 2 + 5 := by
  simp [A]

theorem w551156 : (A.map w045111.subtype).Separable := by
  rw [Polynomial.Separable, w440640]
  refine w947746 (u := -1512 * 𝐗 ^ 6 + 590 * 𝐗 ^ 4 + 6050 * 𝐗 ^ 2 + 46128)
    (v := 189 * 𝐗 ^ 7 - 310 * 𝐗 ^ 5 - 1550 * 𝐗 ^ 3 - 7939 * 𝐗) (w := 230640)
    (by rw [← C_ofNat]; exact isUnit_C.mpr (by norm_num)) ?_
  rw [w581526]
  ring

theorem w147174 (p : w045111[X]) (n : ℕ) (hn : IsUnit (p.coeff n))
    (hp : Squarefree (p.map w045111.subtype)) : Squarefree p := by
  intro b hb
  have hinj : Function.Injective w045111.subtype := Subtype.val_injective
  have h1 : IsUnit (b.map w045111.subtype) := by
    apply hp
    simpa [Polynomial.map_mul] using Polynomial.map_dvd w045111.subtype hb
  have h2 : b.natDegree = 0 := by
    rw [← natDegree_map_eq_of_injective hinj]
    exact natDegree_eq_zero_of_isUnit h1
  rw [eq_C_of_natDegree_eq_zero h2] at hb ⊢
  rw [← C_mul, C_dvd_iff_dvd_coeff] at hb
  exact isUnit_C.mpr (isUnit_of_mul_isUnit_left (isUnit_of_dvd_unit (hb n) hn))

theorem w868551 : A.coeff 8 = 1 := by
  have := w465936
  rw [Monic, leadingCoeff, w796762] at this
  exact this

theorem w995974 : B.coeff 0 = 1 := by
  rw [← w722952, coeff_zero_reverse]
  exact w465936

theorem w386520 : A.coeff 0 = 5 := by
  simp [A, coeff_X_pow]

theorem w763953 : A.coeff 1 = 0 := by
  simp [A, coeff_X_pow]

theorem w598701 : (𝐗 : w045111[X]) ∈ Ideal.span {A, derivative A} := by
  obtain ⟨w, hw⟩ := w453561.exists_left_inv
  rw [Ideal.mem_span_pair]
  refine ⟨w * (-1016 * 𝐗 ^ 5 + 1210 * 𝐗 ^ 3 + 9150 * 𝐗),
    w * (127 * 𝐗 ^ 6 - 310 * 𝐗 ^ 4 - 1550 * 𝐗 ^ 2 - 189), ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, w589840, ← mul_assoc, hw, one_mul]

theorem w595605 : Algebra.FormallyUnramified w045111 (w045111[X] ⧸ Ideal.span {A, derivative A}) := by
  refine Algebra.FormallyUnramified.of_surjective (Algebra.ofId w045111 _) ?_
  intro z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨p.coeff 0, ?_⟩
  rw [Algebra.ofId_apply, ← Ideal.Quotient.mk_algebraMap, Polynomial.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply]
  rw [Ideal.Quotient.eq]
  obtain ⟨r, hr⟩ := X_dvd_iff.mpr (show (C (p.coeff 0) - p).coeff 0 = 0 by simp)
  rw [hr]
  exact Ideal.mul_mem_right _ _ w598701

theorem v852754 (k : Type) [Field k] [Algebra w045111 k] (c : k) (ha : aeval c A = 0)
    (hd : aeval c (derivative A) = 0) : c = 0 := by
  have h := congrArg (aeval c) w589840
  simp only [map_add, map_mul, ha, hd, mul_zero, add_zero, aeval_X] at h
  have hu : IsUnit (aeval c (46128 : w045111[X])) := w453561.map _
  exact (hu.mul_right_eq_zero).mp h.symm

end w380462

theorem w380462 : w719277 := by
  refine ⟨w380462.w045111, inferInstance, w380462.A, w380462.v254817, w380462.w217001, w380462.w465936,
    w380462.w796762, w380462.w551156.squarefree,
    w380462.w147174 _ 8 (by rw [w380462.w868551]; exact isUnit_one)
      w380462.w551156.squarefree, ?_, w380462.w595605, ?_, w380462.v852754, ?_, ?_⟩
  · rw [w380462.w722952]
    exact (Polynomial.Separable.squarefree w380462.w824919)
  · rw [w380462.w722952]
    exact w380462.w824919
  · rw [w380462.w386520]
    exact w380462.w128266
  · rw [w380462.w763953]
    exact not_isUnit_zero

end w439130.w893729.v287062
