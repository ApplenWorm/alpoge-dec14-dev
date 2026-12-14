module
public import P.M61427
public import P.M15246
public import P.M80859

@[expose] public section

open UpperHalfPlane Polynomial ModularForm w243448 w387988
open scoped MatrixGroups

namespace w461327.G
noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S] {l : ℕ}

def w595371 (l : ℕ) (x y z : R) (w : ℕ → R) : R[X] :=
  (C (x ^ (l * l - 1)) * X - C z) * ∏ b ∈ Finset.range l, (X - C (w b)) -
    (C (x ^ (l * l - 1)) * X - C (y ^ l)) * (X ^ l - C y)

theorem w187794 (φ : R →+* S) (x y z : R) (w : ℕ → R) (k : ℕ) :
    φ ((w595371 l x y z w).coeff k) = (w595371 l (φ x) (φ y) (φ z) fun b ↦ φ (w b)).coeff k := by
  rw [← coeff_map]
  simp [w595371, Polynomial.map_prod]

theorem w169054 (hl : l.Prime) (Y : PowerSeries (ZMod l)) :
    w595371 l PowerSeries.X (PowerSeries.expand l hl.ne_zero Y)
      (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero Y)) (fun _ ↦ Y) = 0 := by
  have := Fact.mk hl
  have : ExpChar (ZMod l) l := ExpChar.prime hl
  have frob (f : PowerSeries (ZMod l)) : PowerSeries.expand l hl.ne_zero f = f ^ l := by
    simpa [ZMod.frobenius_zmod] using PowerSeries.map_frobenius_expand l hl.ne_zero (f := f)
  have : CharP (PowerSeries (ZMod l)) l :=
    charP_of_injective_algebraMap (algebraMap (ZMod l) (PowerSeries (ZMod l))).injective l
  unfold w595371
  rw [Finset.prod_const, Finset.card_range, sub_pow_char, ← C_pow, frob, frob, sub_self]

def w597981 (hl : l.Prime) (c : ℕ → ℤ) (ζ : R) (k : ℕ) : PowerSeries R :=
  (w595371 l PowerSeries.X (PowerSeries.expand l hl.ne_zero (w053375 R c))
    (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero (w053375 R c)))
    (fun b ↦ w917991 c ζ l b)).coeff k

theorem w729892 (hl : l.Prime) (c : ℕ → ℤ) (ζ : R) (k : ℕ) (φ : R →+* S) :
    PowerSeries.map φ (w597981 hl c ζ k) = w597981 hl c (φ ζ) k := by
  simp only [w597981, w187794, PowerSeries.map_expand, PowerSeries.map_X, w959397, w745435]

theorem w464351 (hl : l.Prime) (c : ℕ → ℤ) {ζ : integralClosure ℤ ℂ}
    (hζ : (ζ : ℂ) = Complex.exp (2 * Real.pi * Complex.I / l)) (k n : ℕ) :
    PowerSeries.coeff n (w597981 hl c ζ k) ∈ Ideal.span {1 - ζ} := by
  set I := Ideal.span {1 - ζ}
  set π := Ideal.Quotient.mk I
  have w877052 : π ζ = 1 := by
    rw [← map_one π]
    exact (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)).symm
  have w633280 : (l : integralClosure ℤ ℂ ⧸ I) = 0 := by
    have hsum : ∑ i ∈ Finset.range l, ζ ^ i = 0 := Subtype.ext <| by
      push_cast [hζ]
      exact (Complex.isPrimitiveRoot_exp l hl.ne_zero).geom_sum_eq_zero hl.one_lt
    simpa [π, w877052] using congrArg π hsum
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← PowerSeries.coeff_map]
  rcases subsingleton_or_nontrivial (integralClosure ℤ ℂ ⧸ I) with hR | hR
  · exact Subsingleton.elim _ _
  have := Fact.mk hl
  have : CharP (integralClosure ℤ ℂ ⧸ I) l := (CharP.charP_iff_prime_eq_zero hl).mpr w633280
  let ι : ZMod l →+* integralClosure ℤ ℂ ⧸ I := ZMod.castHom (dvd_refl l) _
  have h0 : w597981 hl c (1 : ZMod l) k = 0 := by
    simp only [w597981, w032627, w169054 hl, coeff_zero]
  rw [w729892, w877052, ← map_one ι, ← w729892, h0, map_zero, map_zero]

theorem w069192 (hl : l.Prime) {c : ℕ → ℤ} (h0 : c 0 = 1) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ l) (k : ℕ) :
    PowerSeries.coeff 0 (w597981 hl c ζ k) = 0 := by
  have h1 : IsPrimitiveRoot (ζ ^ (l - 1)) l := by
    refine hζ.pow_of_coprime _ ?_
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := Nat.exists_eq_add_one.mpr hl.pos
    simp
  have h2 := X_pow_sub_C_eq_prod h1 hl.pos (one_pow l)
  have e (f : PowerSeries ℂ) : PowerSeries.constantCoeff (PowerSeries.expand l hl.ne_zero f) =
      PowerSeries.constantCoeff f := by
    simp
  have w513829 : PowerSeries.constantCoeff (w053375 ℂ c) = 1 := by
    simp [w053375, h0]
  have hW (b : ℕ) : PowerSeries.constantCoeff (w917991 c ζ l b) = (ζ ^ (l - 1)) ^ b * 1 := by
    simp [w917991, h0, ← pow_mul, mul_comm]
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, w597981, w187794]
  simp only [e, w513829, hW, w595371, ← h2, one_pow, sub_self, coeff_zero]

def w342001 (l : ℕ) (τ : ℍ) : ℂ[X] :=
  w875505 l τ - (X - C (w695924 τ ^ l)) * (X ^ l - C (w695924 τ))

theorem w537254 (hl : l.Prime) {c : ℕ → ℤ}
    (hc : ∀ τ : ℍ, HasSum (fun n ↦ (c n : ℂ) * Function.Periodic.qParam 1 τ ^ n)
      (Function.Periodic.qParam 1 τ * w695924 τ)) (τ : ℍ) (k : ℕ) :
    ∃ h, HasSum (fun n ↦ PowerSeries.coeff n (w597981 hl c (Complex.exp (2 * Real.pi * Complex.I / l)) k) *
          Function.Periodic.qParam l τ ^ n) h ∧ h * Function.Periodic.qParam l τ ^ k =
      Function.Periodic.qParam l τ ^ (l * l + l) * (w342001 l τ).coeff k := by
  have w308160 := hl.ne_zero
  have hprim := Complex.isPrimitiveRoot_exp l w308160
  set ζ := Complex.exp (2 * Real.pi * Complex.I / l)
  set T := Function.Periodic.qParam l τ with w954161
  have w448414 : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr w308160
  have hT : ‖T‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one (by exact_mod_cast hl.pos) τ.im_pos
  have w513829 : w053375 ℂ c ∈ w714972 := w154199 fun τ ↦ (hc τ).summable
  have hE := w655292 w308160 w513829
  have w004449 := w655292 w308160 hE
  have hW (b : ℕ) : w917991 c ζ l b ∈ w714972 :=
    w965412 w513829 fun n ↦ by
      simp [w917991, w053375, hprim.norm'_eq_one w308160]
  let w305071 : w714972 := (w595371 l ⟨_, w101948⟩ ⟨_, hE⟩ ⟨_, w004449⟩
    fun b ↦ ⟨_, hW b⟩).coeff k
  have w825365 := w187794 (l := l) w714972.subtype ⟨_, w101948⟩
    ⟨_, hE⟩ ⟨_, w004449⟩ (fun b ↦ ⟨_, hW b⟩) k
  simp only [Subring.subtype_apply] at w825365
  refine ⟨w586126 T hT w305071, by rw [w597981, ← w825365]; exact w629420 hT w305071, ?_⟩
  have w857003 : ((l, 0, 1) : ℕ × ℕ × ℕ) ∈ w579006 l :=
    w231995.mpr ⟨mul_one l, w308160, zero_lt_one⟩
  have w597214 {b : ℕ} (hb : b < l) : ((1, b, l) : ℕ × ℕ × ℕ) ∈ w579006 l :=
    w231995.mpr ⟨one_mul l, w308160, hb⟩
  have w094685 : Function.Periodic.qParam 1 τ = T ^ l := by
    simp only [w954161, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have w017274 : Function.Periodic.qParam 1 (w476284 (l, 0, 1) τ) = (T ^ l) ^ l := by
    simp only [w954161, Function.Periodic.qParam, w038588 w857003, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
    simp
  have w713750 (b : ℕ) (hb : b < l) :
      Function.Periodic.qParam 1 (w476284 (1, b, l) τ) = ζ ^ b * T := by
    simp only [w954161, ζ, Function.Periodic.qParam, w038588 (w597214 hb),
      ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have w543558 : w586126 T hT ⟨_, w101948⟩ = T :=
    (w629420 hT _).unique w620962
  have w694725 : w586126 T hT ⟨_, hE⟩ = T ^ l * w695924 τ :=
    (w629420 hT _).unique <| w330082 w308160 <| by
      simpa [w053375, w094685] using hc τ
  have w968608 : w586126 T hT ⟨_, w004449⟩ = (T ^ l) ^ l * w695924 (w476284 (l, 0, 1) τ) :=
    (w629420 hT _).unique <| w330082 w308160 <| w330082 w308160 <| by
      simpa [w053375, w017274] using hc (w476284 (l, 0, 1) τ)
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := Nat.exists_eq_add_one.mpr hl.pos
  have w484984 (b : ℕ) (hb : b < m + 1) :
      w586126 T hT ⟨_, hW b⟩ = T * w695924 (w476284 (1, b, m + 1) τ) := by
    refine (w629420 hT _).unique ?_
    have := (hc (w476284 (1, b, m + 1) τ)).mul_left (ζ ^ (b * m))
    rw [w713750 b hb] at this
    convert this using 1
    · funext n
      have e : n + (m + 1) - 1 = n + m := by omega
      simp only [w917991, PowerSeries.coeff_mk, e]
      ring
    · rw [show ζ ^ (b * m) * (ζ ^ b * T * w695924 (w476284 (1, b, m + 1) τ)) =
          (ζ ^ (m + 1)) ^ b * (T * w695924 (w476284 (1, b, m + 1) τ)) by ring,
        hprim.pow_eq_one, one_pow, one_mul]
  rw [w187794, w543558, w694725, w968608, ← comp_C_mul_X_coeff, ← coeff_C_mul]
  refine congrArg (fun P : ℂ[X] ↦ P.coeff k) (Polynomial.funext fun z ↦ ?_)
  have e : (m + 1) * (m + 1) - 1 = m * (m + 2) := by
    rw [show (m + 1) * (m + 1) = m * (m + 2) + 1 by ring, Nat.add_sub_cancel]
  simp only [w595371, w342001, w875505, eval_comp, eval_mul, eval_sub, eval_C, eval_X, eval_pow, eval_prod, e]
  rw [w025816 hl]
  have w728137 : ∏ b ∈ Finset.range (m + 1), (T * z - w586126 T hT ⟨_, hW b⟩) =
      T ^ (m + 1) * ∏ b ∈ Finset.range (m + 1), (z - w695924 (w476284 (1, b, m + 1) τ)) := by
    calc _ = ∏ b ∈ Finset.range (m + 1), T * (z - w695924 (w476284 (1, b, m + 1) τ)) :=
          Finset.prod_congr rfl fun b hb ↦ by rw [w484984 b (Finset.mem_range.mp hb)]; ring
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [w728137]
  ring

theorem w752993 (hl : l.Prime) {k : ℕ} (hk : k ≤ l) : ∃ e : ℕ → ℤ, (k = l → e l = 0) ∧
    ∀ τ, (w342001 l τ).coeff k = l * ∑ i ∈ Finset.range (l + 1), (e i : ℂ) * w695924 τ ^ i := by
  obtain ⟨c, c0, -, hc⟩ := w054570
  have hprim := Complex.isPrimitiveRoot_exp l hl.ne_zero
  let ζ : integralClosure ℤ ℂ := ⟨_, hprim.isIntegral hl.pos⟩
  let D : ℤ[X] := w093415 l k - ((X - C (X ^ l)) * (X ^ l - C X) : ℤ[X][X]).coeff k
  have hD (τ : ℍ) : (w342001 l τ).coeff k = (D.map (Int.castRingHom ℂ)).eval (w695924 τ) := by
    simp only [w342001, D, coeff_sub, Polynomial.map_sub, eval_sub, w506849]
    congr 1
    rw [eval_map, ← coe_eval₂RingHom, ← coeff_map]
    simp
  have w079641 := hl.two_le
  have w166225 : 0 < l * l := by positivity
  obtain ⟨a, ha⟩ : ∃ a, l * l + l = a + 1 + k := ⟨l * l + l - 1 - k, by omega⟩
  have hE : w747391 l a (fun n ↦ PowerSeries.coeff (n + 1) (w597981 hl c ζ k))
      fun τ ↦ (w342001 l τ).coeff k := by
    intro τ
    obtain ⟨h, h1, h2⟩ := w537254 hl hc τ k
    have hT : Function.Periodic.qParam l τ ≠ 0 := Complex.exp_ne_zero _
    set T := Function.Periodic.qParam l τ
    have h3 := ((hasSum_nat_add_iff' 1).2 h1).div_const T
    rw [Finset.sum_range_one, w069192 hl c0 hprim] at h3
    convert h3 using 1
    · funext n
      rw [← PowerSeries.coeff_map, w729892, pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hT]
      rfl
    · rw [ha, pow_add, mul_right_comm] at h2
      rw [mul_right_cancel₀ (pow_ne_zero k hT) h2]
      field_simp
      ring
  obtain ⟨P, w047994, w260135, w645496⟩ := w700155 (Ideal.span {1 - ζ}) hl.pos
    (fun γ τ ↦ by simp only [hD, w280800]) (fun n ↦ w464351 hl c rfl k _) hE
  have hP : D.map (Int.castRingHom ℂ) = P.map (algebraMap _ ℂ) :=
    w358098 fun τ ↦ by rw [← hD, w645496, eval_map_algebraMap]
  have hc' (i : ℕ) : ((D.coeff i : ℤ) : integralClosure ℤ ℂ) = P.coeff i := Subtype.ext <| by
    simpa using congrArg (coeff · i) hP
  have hdvd (i : ℕ) : (l : ℤ) ∣ D.coeff i := w300145 hl (ζ := ζ) rfl (hc' i ▸ w260135 i)
  choose e he using hdvd
  refine ⟨e, fun h ↦ ?_, fun τ ↦ ?_⟩
  · have : P.natDegree < l := w047994.trans_lt (Nat.div_lt_of_lt_mul (by omega))
    have h1 := hc' l
    rw [coeff_eq_zero_of_natDegree_lt this, he, Int.cast_eq_zero] at h1
    simpa [hl.ne_zero] using h1
  · have : P.natDegree < l + 1 := w047994.trans_lt (Nat.div_lt_of_lt_mul (by rw [mul_add]; omega))
    rw [w645496, aeval_eq_sum_range' this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hc', he, Algebra.smul_def]
    simp [mul_assoc]

theorem w297130 (hl : l.Prime) (g : ℍ → ℂ) (τ : ℍ) :
    ∏ B, g (w932128 l B τ) = ∏ x ∈ w579006 l, g (w476284 x τ) := by
  rw [w025816 hl, Fintype.prod_option, Finset.prod_range]
  simp [w932128, w476284]

theorem w842422 (hl : l.Prime) (τ : ℍ) : (w342001 l τ).natDegree < l + 1 := by
  have hc : (w579006 l).card = l + 1 := by
    have := w025816 hl fun _ ↦ 2
    rw [Finset.prod_const, Finset.prod_const, Finset.card_range, ← pow_succ'] at this
    exact Nat.pow_right_injective (le_refl 2) (by exact_mod_cast this)
  have m1 := w691879 l τ
  have w066881 := (monic_X_sub_C (w695924 τ ^ l)).mul (monic_X_pow_sub_C (w695924 τ) hl.ne_zero)
  have d1 : (w875505 l τ).degree = (l + 1 : ℕ) := by
    rw [degree_eq_natDegree m1.ne_zero, w252229, hc]
  have := degree_sub_lt_left (q := (X - C (w695924 τ ^ l)) * (X ^ l - C (w695924 τ)))
    (by rw [d1, degree_mul, degree_X_sub_C, degree_X_pow_sub_C hl.pos]; push_cast; rw [add_comm]) m1.ne_zero
    (by rw [m1, w066881])
  rw [d1] at this
  by_cases h : w342001 l τ = 0
  · simp [h]
  · exact (natDegree_lt_iff_degree_lt h).2 this

theorem v054334 : w389865 := by
  intro l hl
  choose! e e1 e2 using fun k (hk : k ≤ l) ↦ w752993 hl hk
  let Ψ : MvPolynomial (Fin 2) ℤ := ∑ k ∈ Finset.range (l + 1), ∑ i ∈ Finset.range (l + 1),
    MvPolynomial.monomial (Finsupp.single 0 i + Finsupp.single 1 k) (e k i)
  have hs : ∀ m ∈ Ψ.support, m 0 ≤ l ∧ m 1 ≤ l ∧ m 0 + m 1 < 2 * l := by
    intro m hm
    obtain ⟨k, hk, hm⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hm)
    obtain ⟨i, hi, hm⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hm)
    rw [MvPolynomial.support_monomial] at hm
    split_ifs at hm with h
    · simp at hm
    rw [Finset.mem_singleton] at hm
    rw [Finset.mem_range] at hk hi
    have : ¬(k = l ∧ i = l) := by
      rintro ⟨rfl, rfl⟩
      exact h (e1 _ le_rfl rfl)
    subst hm
    simp
    omega
  refine ⟨Ψ, fun k ↦ MvPolynomial.degreeOf_le_iff.2 fun m hm ↦ ?_, ?_, fun τ z ↦ ?_⟩
  · fin_cases k
    exacts [(hs m hm).1, (hs m hm).2.1]
  · rw [MvPolynomial.totalDegree, Finset.sup_lt_iff (by simpa using hl.pos)]
    intro m hm
    rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl, Fin.sum_univ_two]
    exact (hs m hm).2.2
  · have h := eval_eq_sum_range' (w842422 hl τ) z
    rw [w297130 hl fun t ↦ z - w949631 t]
    simp only [w342001, w875505, eval_mul, eval_sub, eval_C, eval_X, eval_pow, eval_prod] at h
    rw [sub_eq_iff_eq_add'] at h
    refine h.trans ?_
    congr 1
    simp only [Ψ, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have := e2 k (by simpa [Nat.lt_succ_iff] using hk) τ
    simp only [w342001, w875505] at this
    rw [this, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp [mul_assoc, w949631, w695924]

end
end w461327.G
