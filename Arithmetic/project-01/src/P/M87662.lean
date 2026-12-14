module
public import P.M90199

@[expose] public section

noncomputable section
namespace w439130.w611278.w808686.w801425
open MvPolynomial w439130.w364882

def w328574 (A : Type*) [CommRing A] : Submonoid A := (nonZeroDivisors ℤ).map (Int.castRingHom A)

theorem w786410 {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    (w328574 A).map f = w328574 B := by
  ext x
  simp only [w328574, Submonoid.mem_map]
  constructor
  · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
    exact ⟨n, hn, by simp⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨n, ⟨n, hn, rfl⟩, by simp⟩

theorem w619092 {A T : Type*} [CommRing A] [CommRing T] [Algebra A T]
    (hinj : Function.Injective (algebraMap A T)) (hunit : ∀ n : ℤ, n ≠ 0 → IsUnit (n : T))
    (hsurj : ∀ x : T, ∃ (p : A) (n : ℤ), n ≠ 0 ∧ x * n = algebraMap A T p) :
    IsLocalization (w328574 A) T := by
  rw [isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, hn, rfl⟩
    simpa using hunit n (nonZeroDivisors.ne_zero hn)
  · intro x
    obtain ⟨p, n, hn, h⟩ := hsurj x
    exact ⟨(p, ⟨(n : A), n, mem_nonZeroDivisors_of_ne_zero hn, by simp⟩), by simpa using h⟩
  · intro x y h
    exact ⟨1, by simpa using hinj h⟩

theorem w999827 {ι T : Type*} [CommRing T] {f f' : MvPolynomial ι ℤ →+* T}
    (h : ∀ i, f (X i) = f' (X i)) : f = f' :=
  MvPolynomial.ringHom_ext (fun n => RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n) h

theorem w104209 {ι T T' : Type*} [CommRing T] [CommRing T'] (f : T →+* T') (x : ι → T)
    (p : MvPolynomial ι ℤ) : f (aeval x p) = aeval (fun i => f (x i)) p := by
  induction p using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

section
variable {K σ ι : Type} [Field K]

theorem w713358 {S : Type} [SetLike S K] [SubringClass S K] (T : S) {v : σ → K} (h : ∀ s, v s ∈ T)
    (p : MvPolynomial σ ℤ) : aeval v p ∈ T := by
  induction p using MvPolynomial.induction_on with
  | C n =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    exact intCast_mem _ n
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p s hp => rw [map_mul, aeval_X]; exact mul_mem hp (h s)

theorem w175161 [CharZero K] (w : ι → K) {q : K} (hq : q ∈ w978860 w) :
    ∃ (p : MvPolynomial ι ℤ) (n : ℤ), n ≠ 0 ∧ q * n = aeval w p := by
  induction hq using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨X i, 1, one_ne_zero, by simp⟩
  | algebraMap r =>
    refine ⟨C r.num, r.den, by exact_mod_cast r.den_ne_zero, ?_⟩
    rw [aeval_C, algebraMap_int_eq, eq_intCast, eq_ratCast]
    push_cast
    rw [Rat.cast_def]
    field_simp
  | add x y _ _ hx hy =>
    obtain ⟨p, n, hn, h⟩ := hx
    obtain ⟨p', n', hn', h'⟩ := hy
    refine ⟨p * C n' + p' * C n, n * n', mul_ne_zero hn hn', ?_⟩
    simp only [map_add, map_mul, eq_intCast, map_intCast, ← h, ← h']
    push_cast
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨p, n, hn, h⟩ := hx
    obtain ⟨p', n', hn', h'⟩ := hy
    refine ⟨p * p', n * n', mul_ne_zero hn hn', ?_⟩
    rw [map_mul, ← h, ← h']
    push_cast
    ring

theorem w833272 (w : ι → K) (a : ℤ) : (a : K)⁻¹ ∈ w116803 a.natAbs w := by
  have h1 : ((a.natAbs : ℕ) : K)⁻¹ ∈ w116803 a.natAbs w := Subring.subset_closure (Set.mem_insert _ _)
  rcases Int.natAbs_eq a with h | h
  · have : (a : K) = ((a.natAbs : ℕ) : K) := by rw [h]; simp
    rw [this]
    exact h1
  · have : (a : K) = -((a.natAbs : ℕ) : K) := by rw [h]; simp
    rw [this, inv_neg]
    exact neg_mem h1

theorem w621049 (w : ι → K) (a : ℤ) {r : K} (hr : r ∈ w116803 a.natAbs w) :
    ∃ (p : MvPolynomial ι ℤ) (k : ℕ), r * (a : K) ^ k = aeval w p := by
  induction hr using Subring.closure_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨i, rfl⟩
    · refine ⟨C (a.natAbs : ℤ), 2, ?_⟩
      have hsq : (a : K) ^ 2 = ((a.natAbs : ℕ) : K) ^ 2 := by
        rw [← Int.cast_natCast, ← Int.cast_pow, ← Int.cast_pow, Int.natAbs_sq]
      rw [aeval_C, algebraMap_int_eq, eq_intCast, hsq, Int.cast_natCast]
      by_cases h0 : ((a.natAbs : ℕ) : K) = 0
      · simp [h0]
      · field_simp
    · exact ⟨X i, 0, by simp⟩
  | zero => exact ⟨0, 0, by simp⟩
  | one => exact ⟨1, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, k, h⟩ := hx
    obtain ⟨p', k', h'⟩ := hy
    refine ⟨p * C (a ^ k') + p' * C (a ^ k), k + k', ?_⟩
    simp only [map_add, map_mul, map_pow, eq_intCast, map_intCast, ← h, ← h']
    ring
  | neg x _ hx =>
    obtain ⟨p, k, h⟩ := hx
    exact ⟨-p, k, by rw [map_neg, ← h]; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p, k, h⟩ := hx
    obtain ⟨p', k', h'⟩ := hy
    refine ⟨p * p', k + k', ?_⟩
    rw [map_mul, ← h, ← h']
    ring

theorem w178808 [CharZero K] (w : ι → K) (n : ℕ) : w116803 n w ≤ (w978860 w).toSubring := by
  refine Subring.closure_le.2 ?_
  rintro x (rfl | ⟨i, rfl⟩)
  · have : ((n : K))⁻¹ = algebraMap ℚ K ((n : ℚ)⁻¹) := by simp
    rw [this]
    exact (w978860 w).algebraMap_mem _
  · exact Algebra.subset_adjoin ⟨i, rfl⟩

end

section w192698
variable {K σ ι : Type} [Field K] (v : σ → K) (e : ι → σ)

abbrev w083519 (t : MvPolynomial σ ℤ) : Option σ → K := fun o => o.elim (aeval v t)⁻¹ v

abbrev w826027 (t : MvPolynomial σ ℤ) (n : ℕ) : Subalgebra (w116803 n (v ∘ e)) K :=
  Algebra.adjoin (w116803 n (v ∘ e)) (Set.range (w083519 v t))

variable (t : MvPolynomial σ ℤ)

theorem w220394 (n : ℕ) (s : σ) : v s ∈ w826027 v e t n :=
  Algebra.subset_adjoin ⟨some s, rfl⟩

theorem w950461 (n : ℕ) (p : MvPolynomial σ ℤ) : aeval v p ∈ w826027 v e t n :=
  w713358 _ (w220394 v e t n) p

theorem w141674 (n : ℕ) {r : K} (hr : r ∈ w116803 n (v ∘ e)) : r ∈ w826027 v e t n :=
  (w826027 v e t n).algebraMap_mem (⟨r, hr⟩ : w116803 n (v ∘ e))

theorem w324263 (a : ℤ) (hu : aeval v t ≠ 0) {b : K} (hb : b ∈ w826027 v e t a.natAbs) :
    ∃ (p : MvPolynomial σ ℤ) (k : ℕ), b * ((a : K) * aeval v t) ^ k = aeval v p := by
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨o, rfl⟩ := hx
    cases o with
    | none =>
      refine ⟨C a, 1, ?_⟩
      simp only [w083519, Option.elim_none, pow_one, eq_intCast, map_intCast]
      field_simp
    | some s => exact ⟨X s, 0, by simp⟩
  | algebraMap r =>
    obtain ⟨q, k, h⟩ := w621049 (v ∘ e) a r.2
    refine ⟨rename e q * t ^ k, k, ?_⟩
    change (r : K) * _ = _
    rw [map_mul, map_pow, aeval_rename, ← h, mul_pow]
    ring
  | add x y _ _ hx hy =>
    obtain ⟨p, k, h⟩ := hx
    obtain ⟨p', k', h'⟩ := hy
    refine ⟨p * (C a * t) ^ k' + p' * (C a * t) ^ k, k + k', ?_⟩
    simp only [map_add, map_mul, map_pow, eq_intCast, map_intCast, ← h, ← h']
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨p, k, h⟩ := hx
    obtain ⟨p', k', h'⟩ := hy
    refine ⟨p * p', k + k', ?_⟩
    rw [map_mul, ← h, ← h']
    ring

variable (I : Ideal (MvPolynomial σ ℤ)) (hI : ∀ p, p ∈ I ↔ aeval v p = 0)

def w265369 : MvPolynomial σ ℤ ⧸ I →+* K :=
  Ideal.Quotient.lift I (aeval v).toRingHom fun p hp => (hI p).1 hp

theorem w488992 (p : MvPolynomial σ ℤ) : w265369 v I hI (Ideal.Quotient.mk I p) = aeval v p := by
  simp [w265369]

theorem w130878 : Function.Injective (w265369 v I hI) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [w488992] at hx
  exact Ideal.Quotient.eq_zero_iff_mem.2 ((hI p).2 hx)

include hI in
theorem w867373 [CharZero K] (a : ℤ) (ha : a ≠ 0) (hu : aeval v t ≠ 0) :
    ∃ φ : Localization.Away (Ideal.Quotient.mk I (C a * t)) ≃+* w826027 v e t a.natAbs,
      ∀ p, (φ (algebraMap _ _ (Ideal.Quotient.mk I p)) : K) = aeval v p := by
  have hmem : ∀ x, w265369 v I hI x ∈ w826027 v e t a.natAbs := by
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [w488992]
    exact w950461 v e t _ p
  let ψ : MvPolynomial σ ℤ ⧸ I →+* w826027 v e t a.natAbs := (w265369 v I hI).codRestrict _ hmem
  have hψ : ∀ p, (ψ (Ideal.Quotient.mk I p) : K) = aeval v p := fun p => w488992 v I hI p
  let _ : Algebra (MvPolynomial σ ℤ ⧸ I) (w826027 v e t a.natAbs) := ψ.toAlgebra
  have ha' : (a : K) ≠ 0 := Int.cast_ne_zero.2 ha
  have hloc : IsLocalization (Submonoid.powers (Ideal.Quotient.mk I (C a * t))) (w826027 v e t a.natAbs) := by
    rw [isLocalization_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, k, rfl⟩
      change IsUnit (ψ (_ ^ k))
      rw [map_pow]
      refine IsUnit.pow k (isUnit_iff_exists_inv.2 ⟨⟨(a : K)⁻¹ * (aeval v t)⁻¹, mul_mem
        (w141674 v e t _ (w833272 _ a)) (Algebra.subset_adjoin ⟨none, rfl⟩)⟩,
        Subtype.ext ?_⟩)
      simp only [Subalgebra.coe_mul, Subalgebra.coe_one, hψ, map_mul, eq_intCast, map_intCast]
      push_cast
      field_simp
    · intro x
      obtain ⟨p, k, h⟩ := w324263 v e t a hu x.2
      refine ⟨(Ideal.Quotient.mk I p, ⟨Ideal.Quotient.mk I (C a * t) ^ k, k, rfl⟩), Subtype.ext ?_⟩
      change (x : K) * (ψ (Ideal.Quotient.mk I (C a * t) ^ k) : K) = ψ (Ideal.Quotient.mk I p)
      rw [map_pow, Subalgebra.coe_pow, hψ, hψ, ← h]
      simp
    · intro x y h
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul]
      exact w130878 v I hI (congrArg Subtype.val h)
  refine ⟨(IsLocalization.algEquiv (Submonoid.powers (Ideal.Quotient.mk I (C a * t)))
    (Localization.Away (Ideal.Quotient.mk I (C a * t))) (w826027 v e t a.natAbs)).toRingEquiv, fun p => ?_⟩
  rw [AlgEquiv.coe_ringEquiv, AlgEquiv.commutes]
  exact hψ p

def w220883 (n : ℕ) : MvPolynomial ι ℤ →+* w826027 v e t n :=
  (aeval fun i => (⟨v (e i), w220394 v e t n (e i)⟩ : w826027 v e t n)).toRingHom

theorem w426519 (n : ℕ) (p : MvPolynomial ι ℤ) : (w220883 v e t n p : K) = aeval (v ∘ e) p :=
  w104209 (w826027 v e t n).val.toRingHom _ p

include hI in
theorem w685362 [CharZero K] (a : ℤ) (ha : a ≠ 0) (hu : aeval v t ≠ 0) :
    (aeval fun i => algebraMap (MvPolynomial σ ℤ ⧸ I) (Localization.Away (Ideal.Quotient.mk I (C a * t)))
      (Ideal.Quotient.mk I (X (e i))) : MvPolynomial ι ℤ →ₐ[ℤ] _).toRingHom.Etale ↔
      (w220883 v e t a.natAbs).Etale := by
  obtain ⟨φ, hφ⟩ := w867373 v e t I hI a ha hu
  set Φ := (aeval fun i => algebraMap (MvPolynomial σ ℤ ⧸ I) (Localization.Away (Ideal.Quotient.mk I (C a * t)))
      (Ideal.Quotient.mk I (X (e i))) : MvPolynomial ι ℤ →ₐ[ℤ] _).toRingHom with hΦ
  have h : φ.toRingHom.comp Φ = w220883 v e t a.natAbs := by
    refine w999827 fun i => Subtype.ext ?_
    rw [w426519]
    simp [Φ, hφ]
  constructor
  · intro hE
    rw [← h]
    exact RingHom.Etale.respectsIso.1 Φ φ hE
  · intro hE
    have h' : Φ = φ.symm.toRingHom.comp (φ.toRingHom.comp Φ) := RingHom.ext fun x => by simp
    rw [h', h]
    exact RingHom.Etale.respectsIso.1 _ φ.symm hE

theorem w727479 (n : ℕ) (hE : (w220883 v e t n).Etale) :
    Function.Injective (aeval (v ∘ e) : MvPolynomial ι ℤ →ₐ[ℤ] K) := by
  let _ : Algebra (MvPolynomial ι ℤ) (w826027 v e t n) := (w220883 v e t n).toAlgebra
  have : Algebra.Etale (MvPolynomial ι ℤ) (w826027 v e t n) := RingHom.etale_algebraMap.1 hE
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra w713276
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := w826027 v e t n)
    (mem_nonZeroDivisors_of_ne_zero w713276)
  have h1 : p • (1 : w826027 v e t n) = p • (0 : w826027 v e t n) := by
    rw [smul_zero, Algebra.smul_def, mul_one]
    apply Subtype.ext
    change (w220883 v e t n p : K) = 0
    rw [w426519]
    exact hp
  exact one_ne_zero (hreg h1)

def w511740 (n : ℕ) : MvPolynomial ι ℤ →+* w116803 n (v ∘ e) :=
  (aeval fun i => (⟨v (e i), Subring.subset_closure (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩ :
    w116803 n (v ∘ e))).toRingHom

theorem w731971 (n : ℕ) (p : MvPolynomial ι ℤ) : (w511740 v e n p : K) = aeval (v ∘ e) p :=
  w104209 (w116803 n (v ∘ e)).subtype _ p

theorem w567238 [CharZero K] (a : ℤ) (ha : a ≠ 0)
    (hinj : Function.Injective (aeval (v ∘ e) : MvPolynomial ι ℤ →ₐ[ℤ] K)) :
    (w511740 v e a.natAbs).Etale := by
  let _ : Algebra (MvPolynomial ι ℤ) (w116803 a.natAbs (v ∘ e)) := (w511740 v e a.natAbs).toAlgebra
  have ha' : (a : K) ≠ 0 := Int.cast_ne_zero.2 ha
  have : IsLocalization.Away (C a : MvPolynomial ι ℤ) (w116803 a.natAbs (v ∘ e)) := by
    rw [IsLocalization.Away, isLocalization_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, k, rfl⟩
      change IsUnit (w511740 v e a.natAbs (_ ^ k))
      rw [map_pow]
      refine IsUnit.pow k (isUnit_iff_exists_inv.2 ⟨⟨(a : K)⁻¹, w833272 _ a⟩, Subtype.ext ?_⟩)
      change (w511740 v e a.natAbs (C a) : K) * (a : K)⁻¹ = 1
      rw [w731971, aeval_C, algebraMap_int_eq, eq_intCast]
      field_simp
    · intro x
      obtain ⟨p, k, h⟩ := w621049 (v ∘ e) a x.2
      refine ⟨(p, ⟨C a ^ k, k, rfl⟩), Subtype.ext ?_⟩
      change (x : K) * (w511740 v e a.natAbs (C a ^ k) : K) = w511740 v e a.natAbs p
      rw [w731971, w731971, map_pow, aeval_C, algebraMap_int_eq, eq_intCast, h]
    · intro x y h
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul]
      apply hinj
      have h' := congrArg Subtype.val h
      change (w511740 v e a.natAbs x : K) = w511740 v e a.natAbs y at h'
      rwa [w731971, w731971] at h'
  exact RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway (C a))

end w192698

section Rational
variable {K σ ι : Type} [Field K] [CharZero K] (v : σ → K) (e : ι → σ) (t : MvPolynomial σ ℤ)

abbrev w778813 : Subalgebra (w978860 (v ∘ e)) K := Algebra.adjoin (w978860 (v ∘ e)) (Set.range (w083519 v t))

theorem w138083 (n : ℕ) {x : K} (hx : x ∈ w826027 v e t n) : x ∈ w778813 v e t := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap r => exact (w778813 v e t).algebraMap_mem (⟨r, w178808 _ n r.2⟩ : w978860 (v ∘ e))
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem w033177 (n : ℕ) {b : K} (hb : b ∈ w778813 v e t) :
    ∃ c ∈ w826027 v e t n, ∃ m : ℤ, m ≠ 0 ∧ b * m = c := by
  induction hb using Algebra.adjoin_induction with
  | mem x hx => exact ⟨x, Algebra.subset_adjoin hx, 1, one_ne_zero, by simp⟩
  | algebraMap q =>
    obtain ⟨p, m, hm, h⟩ := w175161 (v ∘ e) q.2
    exact ⟨aeval (v ∘ e) p, w713358 _ (fun i => w220394 v e t n (e i)) p, m, hm, h⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, m, hm, h⟩ := hx
    obtain ⟨c', hc', m', hm', h'⟩ := hy
    refine ⟨c * m' + c' * m, add_mem (mul_mem hc (intCast_mem _ _)) (mul_mem hc' (intCast_mem _ _)), m * m',
      mul_ne_zero hm hm', ?_⟩
    rw [← h, ← h']
    push_cast
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨c, hc, m, hm, h⟩ := hx
    obtain ⟨c', hc', m', hm', h'⟩ := hy
    refine ⟨c * c', mul_mem hc hc', m * m', mul_ne_zero hm hm', ?_⟩
    rw [← h, ← h']
    push_cast
    ring

theorem w208252 {S : Type} [SetLike S K] [SubringClass S K] (T : S) (h : ∀ n : ℤ, (n : K)⁻¹ ∈ T)
    (n : ℤ) (hn : n ≠ 0) : IsUnit (n : T) :=
  isUnit_iff_exists_inv.2 ⟨⟨(n : K)⁻¹, h n⟩, Subtype.ext (by
    push_cast
    exact mul_inv_cancel₀ (Int.cast_ne_zero.2 hn))⟩

theorem w721108 (n : ℤ) : (n : K)⁻¹ ∈ w978860 (v ∘ e) := by
  have : (n : K)⁻¹ = algebraMap ℚ K ((n : ℚ)⁻¹) := by simp
  rw [this]
  exact (w978860 (v ∘ e)).algebraMap_mem _

theorem w588878 (n : ℤ) : (n : K)⁻¹ ∈ w778813 v e t :=
  (w778813 v e t).algebraMap_mem (⟨_, w721108 v e n⟩ : w978860 (v ∘ e))

def w950550 : MvPolynomial ι ℤ →+* w978860 (v ∘ e) :=
  (aeval fun i => (⟨v (e i), Algebra.subset_adjoin ⟨i, rfl⟩⟩ : w978860 (v ∘ e))).toRingHom

theorem w662600 (p : MvPolynomial ι ℤ) : (w950550 v e p : K) = aeval (v ∘ e) p :=
  w104209 (w978860 (v ∘ e)).val.toRingHom _ p

def w525335 (n : ℕ) : w826027 v e t n →+* w778813 v e t :=
  (w826027 v e t n).val.toRingHom.codRestrict (w778813 v e t) fun x => w138083 v e t n x.2

def w992393 (n : ℕ) : w116803 n (v ∘ e) →+* w978860 (v ∘ e) :=
  (w116803 n (v ∘ e)).subtype.codRestrict (w978860 (v ∘ e)) fun x => w178808 _ n x.2

theorem w777851 (n : ℕ) (x : w826027 v e t n) : (w525335 v e t n x : K) = x := by
  rw [w525335, RingHom.codRestrict_apply]
  rfl

theorem w123884 (n : ℕ) (x : w116803 n (v ∘ e)) : (w992393 v e n x : K) = x := by
  rw [w992393, RingHom.codRestrict_apply]
  rfl

theorem w434873 (q : w978860 (v ∘ e)) :
    ((algebraMap (w978860 (v ∘ e)) (w778813 v e t) q : w778813 v e t) : K) = q := by
  rw [Subalgebra.coe_algebraMap]
  rfl

omit [CharZero K] in
theorem w227602 (n : ℕ) (r : w116803 n (v ∘ e)) :
    ((algebraMap (w116803 n (v ∘ e)) (w826027 v e t n) r : w826027 v e t n) : K) = r := by
  rw [Subalgebra.coe_algebraMap]
  rfl

@[instance_reducible] def w335470 (n : ℕ) : Algebra (MvPolynomial ι ℤ) (w826027 v e t n) :=
  (w220883 v e t n).toAlgebra
@[instance_reducible] def w207005 : Algebra (MvPolynomial ι ℤ) (w978860 (v ∘ e)) := (w950550 v e).toAlgebra
@[instance_reducible] def w603032 (n : ℕ) : Algebra (w826027 v e t n) (w778813 v e t) :=
  (w525335 v e t n).toAlgebra
@[instance_reducible] def w014625 : Algebra (MvPolynomial ι ℤ) (w778813 v e t) :=
  ((algebraMap (w978860 (v ∘ e)) (w778813 v e t)).comp (w950550 v e)).toAlgebra

@[instance_reducible] def w911900 (n : ℕ) : Algebra (w116803 n (v ∘ e)) (w978860 (v ∘ e)) :=
  (w992393 v e n).toAlgebra
@[instance_reducible] def w295378 (n : ℕ) : Algebra (w116803 n (v ∘ e)) (w778813 v e t) :=
  ((algebraMap (w978860 (v ∘ e)) (w778813 v e t)).comp (w992393 v e n)).toAlgebra

theorem w913401 (n : ℕ) (x : w116803 n (v ∘ e)) :
    @algebraMap _ _ _ _ (w911900 v e n) x = w992393 v e n x := rfl
theorem w601770 (n : ℕ) (x : w116803 n (v ∘ e)) :
    @algebraMap _ _ _ _ (w295378 v e t n) x =
      algebraMap (w978860 (v ∘ e)) (w778813 v e t) (w992393 v e n x) :=
  rfl
omit [CharZero K] in
theorem w594688 (n : ℕ) (p : MvPolynomial ι ℤ) :
    @algebraMap _ _ _ _ (w335470 v e t n) p = w220883 v e t n p := rfl
theorem w327874 (p : MvPolynomial ι ℤ) : @algebraMap _ _ _ _ (w207005 v e) p = w950550 v e p := rfl
theorem w550205 (n : ℕ) (x : w826027 v e t n) :
    @algebraMap _ _ _ _ (w603032 v e t n) x = w525335 v e t n x := rfl
theorem w482661 (p : MvPolynomial ι ℤ) :
    @algebraMap _ _ _ _ (w014625 v e t) p = algebraMap (w978860 (v ∘ e)) (w778813 v e t) (w950550 v e p) := rfl

theorem w992959 (n : ℕ) (hE : (w220883 v e t n).Etale)
    (hinj : Function.Injective (aeval (v ∘ e) : MvPolynomial ι ℤ →ₐ[ℤ] K)) :
    Algebra.FormallyEtale (w978860 (v ∘ e)) (w778813 v e t) := by
  let _ := w335470 v e t n
  let _ := w207005 v e
  let _ := w603032 v e t n
  let _ := w014625 v e t
  have : IsScalarTower (MvPolynomial ι ℤ) (w978860 (v ∘ e)) (w778813 v e t) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower (MvPolynomial ι ℤ) (w826027 v e t n) (w778813 v e t) :=
    IsScalarTower.of_algebraMap_eq fun p => by
      rw [w482661, w594688, w550205]
      apply Subtype.ext
      rw [w434873, w777851, w426519, w662600]
  have : Algebra.Etale (MvPolynomial ι ℤ) (w826027 v e t n) := RingHom.etale_algebraMap.1 hE
  have : IsLocalization (w328574 (MvPolynomial ι ℤ)) (w978860 (v ∘ e)) := by
    refine w619092 (fun p q h => hinj ?_) (w208252 _ (w721108 v e)) fun x => ?_
    · rw [w327874, w327874] at h
      have h' := congrArg Subtype.val h
      rwa [w662600, w662600] at h'
    · obtain ⟨p, m, hm, h⟩ := w175161 (v ∘ e) x.2
      refine ⟨p, m, hm, ?_⟩
      rw [w327874]
      apply Subtype.ext
      rw [w662600, ← h]
      push_cast
      rfl
  have : IsLocalization ((w328574 (MvPolynomial ι ℤ)).map (algebraMap (MvPolynomial ι ℤ) (w826027 v e t n)))
      (w778813 v e t) := by
    rw [w786410]
    refine w619092 (fun x y h => ?_) (w208252 _ (w588878 v e t)) fun x => ?_
    · rw [w550205, w550205] at h
      have h' := congrArg Subtype.val h
      rw [w777851, w777851] at h'
      exact Subtype.ext h'
    · obtain ⟨c, hc, m, hm, h⟩ := w033177 v e t n x.2
      refine ⟨⟨c, hc⟩, m, hm, ?_⟩
      rw [w550205]
      apply Subtype.ext
      rw [w777851]
      push_cast
      exact h
  exact Algebra.FormallyEtale.localization_map (S := w826027 v e t n) (w328574 (MvPolynomial ι ℤ))

theorem w142116 (n : ℕ)
    [Algebra.FormallySmooth (w116803 n (v ∘ e)) (w826027 v e t n)]
    [Algebra.FormallyUnramified (w978860 (v ∘ e)) (w778813 v e t)] :
    Algebra.FormallyUnramified (w116803 n (v ∘ e)) (w826027 v e t n) := by
  let _ := w911900 v e n
  let _ := w603032 v e t n
  let _ := w295378 v e t n
  have : IsScalarTower (w116803 n (v ∘ e)) (w978860 (v ∘ e)) (w778813 v e t) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower (w116803 n (v ∘ e)) (w826027 v e t n) (w778813 v e t) :=
    IsScalarTower.of_algebraMap_eq fun p => by
      rw [w601770, w550205]
      apply Subtype.ext
      rw [w434873, w777851, w123884, w227602]
  have : IsLocalization (w328574 (w116803 n (v ∘ e))) (w978860 (v ∘ e)) := by
    refine w619092 (fun x y h => ?_) (w208252 _ (w721108 v e)) fun x => ?_
    · rw [w913401, w913401] at h
      have h' := congrArg Subtype.val h
      rw [w123884, w123884] at h'
      exact Subtype.ext h'
    obtain ⟨p, m, hm, h⟩ := w175161 (v ∘ e) x.2
    refine ⟨(⟨aeval (v ∘ e) p, w713358 (w116803 n (v ∘ e))
      (fun i => Subring.subset_closure (Set.mem_insert_of_mem _ ⟨i, rfl⟩)) p⟩ : w116803 n (v ∘ e)),
      m, hm, ?_⟩
    rw [w913401]
    apply Subtype.ext
    rw [w123884]
    push_cast
    exact h
  have : IsLocalization (Algebra.algebraMapSubmonoid (w826027 v e t n) (w328574 (w116803 n (v ∘ e))))
      (w778813 v e t) := by
    change IsLocalization ((w328574 (w116803 n (v ∘ e))).map (algebraMap (w116803 n (v ∘ e)) (w826027 v e t n)))
      (w778813 v e t)
    rw [w786410]
    refine w619092 (fun x y h => ?_) (w208252 _ (w588878 v e t)) fun x => ?_
    · rw [w550205, w550205] at h
      have h' := congrArg Subtype.val h
      rw [w777851, w777851] at h'
      exact Subtype.ext h'
    obtain ⟨c, hc, m, hm, h⟩ := w033177 v e t n x.2
    refine ⟨⟨c, hc⟩, m, hm, ?_⟩
    rw [w550205]
    apply Subtype.ext
    rw [w777851]
    push_cast
    exact h
  have hloc : IsLocalizedModule (w328574 (w116803 n (v ∘ e)))
      ((KaehlerDifferential.map (w116803 n (v ∘ e)) (w978860 (v ∘ e)) (w826027 v e t n)
        (w778813 v e t)).restrictScalars (w116803 n (v ∘ e))) := inferInstance
  suffices h : ∀ x : Ω[w826027 v e t n⁄w116803 n (v ∘ e)], x = 0 from
    ⟨⟨fun x y => (h x).trans (h y).symm⟩⟩
  intro x
  obtain ⟨c, hc⟩ := hloc.exists_of_eq (x₁ := x) (x₂ := 0)
    (@Subsingleton.elim _ Algebra.FormallyUnramified.subsingleton_kaehlerDifferential _ _)
  obtain ⟨_, m, hm, rfl⟩ := c
  have hm0 : m ≠ 0 := nonZeroDivisors.ne_zero hm
  have hz : m • x = 0 := by
    rw [smul_zero] at hc
    have hc' : (Int.castRingHom (w116803 n (v ∘ e)) m) • x = 0 := hc
    rwa [eq_intCast, Int.cast_smul_eq_zsmul] at hc'
  have hS : ((m : w826027 v e t n)) ∈ nonZeroDivisors (w826027 v e t n) := by
    refine mem_nonZeroDivisors_of_ne_zero fun h => hm0 ?_
    have := congrArg Subtype.val h
    push_cast at this
    exact_mod_cast this
  refine Module.Flat.isSMulRegular_of_nonZeroDivisors hS ?_
  change (m : w826027 v e t n) • x = (m : w826027 v e t n) • 0
  rw [smul_zero, Int.cast_smul_eq_zsmul]
  exact hz

end Rational


end w439130.w611278.w808686.w801425
