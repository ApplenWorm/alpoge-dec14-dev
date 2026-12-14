module

public import P.M76318

@[expose] public section

noncomputable section

namespace w387988.w703637

open Polynomial Finset

private theorem w840867 {R : Type*} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) :
    MvPolynomial.finSuccEquiv R n (MvPolynomial.rename Fin.succ p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.rename_C, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
      Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp, MvPolynomial.finSuccEquiv_X_succ]

private theorem w121137 {n : ℕ} (F : MvPolynomial (Fin (n + 1)) ℤ) :
    MvPolynomial.finSuccEquiv ℚ n (F.map (Int.castRingHom ℚ)) =
      (MvPolynomial.finSuccEquiv ℤ n F).map (MvPolynomial.map (Int.castRingHom ℚ)) := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
      ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, Polynomial.algebraMap_apply,
      Polynomial.algebraMap_apply, Polynomial.map_C, MvPolynomial.algebraMap_eq,
      MvPolynomial.algebraMap_eq, MvPolynomial.map_C]
  | add p q hp hq => simp [hp, hq, Polynomial.map_add]
  | mul_X p j hp =>
    cases j using Fin.cases with
    | zero => simp [hp, Polynomial.map_mul, MvPolynomial.finSuccEquiv_X_zero]
    | succ j => simp [hp, Polynomial.map_mul, MvPolynomial.finSuccEquiv_X_succ]

private theorem w052499 {R L : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [Field L] [Algebra R L] [IsFractionRing R L] {H : R[X]}
    (hprim : H.IsPrimitive) (hsq : Squarefree H) : Squarefree (H.map (algebraMap R L)) := by
  classical
  let : NormalizedGCDMonoid R := Classical.choice inferInstance
  have hinj := IsFractionRing.injective R L
  intro h hh
  have w152520 : H.map (algebraMap R L) ≠ 0 :=
    (Polynomial.map_ne_zero_iff hinj).2 hprim.ne_zero
  have h0 : h ≠ 0 := by
    rintro rfl
    exact w152520 (by simpa using hh)
  obtain ⟨b, w774095, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) h
  set g := IsLocalization.integerNormalization (nonZeroDivisors R) h
  have hg0 : g ≠ 0 := fun hg =>
    h0 ((IsLocalization.integerNormalization_eq_zero_iff le_rfl h).1 hg)
  have hc : g.content ≠ 0 := (Polynomial.content_eq_zero_iff).not.2 hg0
  have hu1 : IsUnit (Polynomial.C (algebraMap R L g.content)) :=
    Polynomial.isUnit_C.2 (IsUnit.mk0 _ ((map_ne_zero_iff _ hinj).2 hc))
  have hu2 : IsUnit (Polynomial.C (algebraMap R L b)) :=
    Polynomial.isUnit_C.2 (IsUnit.mk0 _ ((map_ne_zero_iff _ hinj).2
      (nonZeroDivisors.ne_zero w774095)))
  have hph : g.primPart.map (algebraMap R L) * Polynomial.C (algebraMap R L g.content) =
      Polynomial.C (algebraMap R L b) * h := by
    rw [mul_comm, ← Polynomial.map_C, ← Polynomial.map_mul, ← g.eq_C_content_mul_primPart, hb,
      Algebra.smul_def, Polynomial.algebraMap_apply]
  have w812489 : Associated (g.primPart.map (algebraMap R L)) h := by
    refine (associated_mul_unit_right _ _ hu1).trans ?_
    rw [hph]
    exact associated_unit_mul_left _ _ hu2
  have hp := g.isPrimitive_primPart
  have hpp : g.primPart.map (algebraMap R L) * g.primPart.map (algebraMap R L) ∣
      H.map (algebraMap R L) :=
    (w812489.mul_mul w812489).dvd_iff_dvd_left.2 hh
  obtain ⟨Q, hQ⟩ := hp.dvd_of_fraction_map_dvd_fraction_map (K := L)
    (dvd_trans (dvd_mul_right _ _) hpp)
  have hpQ : g.primPart ∣ Q := by
    apply hp.dvd_of_fraction_map_dvd_fraction_map (K := L)
    rw [hQ, Polynomial.map_mul] at hpp
    exact (mul_dvd_mul_iff_left ((Polynomial.map_ne_zero_iff hinj).2 hp.ne_zero)).1 hpp
  have hunit : IsUnit g.primPart := hsq _ (hQ ▸ mul_dvd_mul_left _ hpQ)
  exact w812489.isUnit (hunit.map (Polynomial.mapRingHom (algebraMap R L)))

private theorem w273948 {A B K L : Type*} [CommRing A]
    [CommRing B] [Field K] [Field L] [Algebra A K] [IsFractionRing A K]
    [Algebra B L] [IsFractionRing B L] (φ : A →+* B) (hφ : Function.Injective φ) (G : A[X])
    (h : ((G.map φ).map (algebraMap B L)).Separable) : (G.map (algebraMap A K)).Separable := by
  have hg : Function.Injective ((algebraMap B L).comp φ) :=
    (IsFractionRing.injective B L).comp hφ
  have hψ : (IsFractionRing.lift (K := K) hg).comp (algebraMap A K) = (algebraMap B L).comp φ :=
    RingHom.ext (IsFractionRing.lift_algebraMap hg)
  apply (Polynomial.separable_map (IsFractionRing.lift (K := K) hg)).1
  rwa [Polynomial.map_map, hψ, ← Polynomial.map_map]

private theorem w062090 {n : ℕ} (F₁ : MvPolynomial (Fin (n + 1)) ℤ)
    (hsq : Squarefree (F₁.map (Int.castRingHom ℚ)))
    (hprim : ∀ q : MvPolynomial (Fin n) ℚ,
      MvPolynomial.rename Fin.succ q ∣ F₁.map (Int.castRingHom ℚ) → IsUnit q) :
    ((MvPolynomial.finSuccEquiv ℤ n F₁).map (algebraMap (MvPolynomial (Fin n) ℤ)
      (FractionRing (MvPolynomial (Fin n) ℤ)))).Separable := by
  have w744314 : Squarefree (MvPolynomial.finSuccEquiv ℚ n (F₁.map (Int.castRingHom ℚ))) :=
    fun x hx => by
      have hx' := map_dvd (MvPolynomial.finSuccEquiv ℚ n).symm hx
      rw [map_mul, AlgEquiv.symm_apply_apply] at hx'
      simpa using (hsq _ hx').map (MvPolynomial.finSuccEquiv ℚ n)
  have w346426 : (MvPolynomial.finSuccEquiv ℚ n (F₁.map (Int.castRingHom ℚ))).IsPrimitive :=
    fun r hr => by
      apply hprim
      have := map_dvd (MvPolynomial.finSuccEquiv ℚ n).symm hr
      rwa [← w840867 r, AlgEquiv.symm_apply_apply,
        AlgEquiv.symm_apply_apply] at this
  have : CharZero (FractionRing (MvPolynomial (Fin n) ℚ)) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective (MvPolynomial (Fin n) ℚ) _)
  have w513618 : ((MvPolynomial.finSuccEquiv ℚ n (F₁.map (Int.castRingHom ℚ))).map
      (algebraMap (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ)))).Separable :=
    PerfectField.separable_iff_squarefree.2 (w052499 w346426 w744314)
  rw [w121137] at w513618
  exact w273948 _
    (MvPolynomial.map_injective _ (Int.castRingHom ℚ).injective_int) _ w513618

private theorem w307313 {n : ℕ} (F₁ : MvPolynomial (Fin (n + 1)) ℤ)
    (c : MvPolynomial (Fin n) ℤ) (hc : c ≠ 0)
    (hprim : ∀ q : MvPolynomial (Fin n) ℚ,
      MvPolynomial.rename Fin.succ q ∣ F₁.map (Int.castRingHom ℚ) → IsUnit q) :
    w456105 ![MvPolynomial.rename Fin.succ c, F₁] := by
  intro q hq
  have h0 := hq 0
  have h1 := hq 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  rw [MvPolynomial.map_rename] at h0
  have hc' : c.map (Int.castRingHom ℚ) ≠ 0 := by
    intro h
    apply hc
    apply MvPolynomial.map_injective _ (Int.castRingHom ℚ).injective_int
    rw [h, map_zero]
  obtain ⟨r, hr⟩ : MvPolynomial.finSuccEquiv ℚ n q ∣
      Polynomial.C (c.map (Int.castRingHom ℚ)) := by
    simpa [w840867] using map_dvd (MvPolynomial.finSuccEquiv ℚ n) h0
  have w713276 : MvPolynomial.finSuccEquiv ℚ n q * r ≠ 0 := by
    rw [← hr]
    exact Polynomial.C_ne_zero.2 hc'
  have w795580 : (MvPolynomial.finSuccEquiv ℚ n q).natDegree = 0 := by
    have := congrArg Polynomial.natDegree hr
    rw [Polynomial.natDegree_C, Polynomial.natDegree_mul (left_ne_zero_of_mul w713276)
      (right_ne_zero_of_mul w713276)] at this
    omega
  have hq' : q = MvPolynomial.rename Fin.succ ((MvPolynomial.finSuccEquiv ℚ n q).coeff 0) := by
    apply (MvPolynomial.finSuccEquiv ℚ n).injective
    rw [w840867, ← Polynomial.eq_C_of_natDegree_eq_zero w795580]
  rw [hq'] at h1 ⊢
  exact (hprim _ h1).map _

private theorem w549794 {n e e' H H' : ℕ} {P : MvPolynomial (Fin n) ℤ} (h : w841495 e H P)
    (he : e ≤ e') (hH : H ≤ H') : w841495 e' H' P :=
  ⟨h.1.trans he, fun s => (h.2 s).trans (by exact_mod_cast hH)⟩

private theorem w918700 {n : ℕ} (e H : ℕ) : w841495 e H (0 : MvPolynomial (Fin n) ℤ) :=
  ⟨by simp, fun s => by simp⟩

private theorem w490431 {n e K : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) ℤ) (hf : ∀ i ∈ s, w841495 e K (f i)) :
    w841495 e (#s * K) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w918700 (n := n) e 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine ⟨(MvPolynomial.totalDegree_add _ _).trans (max_le h1.1 h2.1), fun m => ?_⟩
    rw [show (f a + ∑ i ∈ s, f i).coeff m = (f a).coeff m + (∑ i ∈ s, f i).coeff m by simp]
    refine (abs_add_le _ _).trans ?_
    have := add_le_add (h1.2 m) (h2.2 m)
    push_cast at this ⊢
    linarith

private theorem w261779 {n e K : ℕ} (u : ℤˣ) {P : MvPolynomial (Fin n) ℤ}
    (h : w841495 e K P) : w841495 e K (u • P) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using h
  · refine ⟨?_, fun m => ?_⟩
    · simpa [MvPolynomial.totalDegree_neg] using h.1
    · simpa using h.2 m

private theorem w197565 (w728137 : w063681) {n e K : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) ℤ) (hf : ∀ i ∈ s, w841495 e K (f i)) :
    w841495 (#s * e) (((e + 1) ^ n * K) ^ #s) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, fun m => ?_⟩
    rw [Finset.prod_empty, MvPolynomial.coeff_one]
    split_ifs <;> simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have h := w728137 n _ _ _ _ _ _ (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
    refine w549794 h (le_of_eq (by ring)) (le_of_eq (by ring))

private theorem w572703 (w728137 : w063681) {n e K N : ℕ}
    (M : Matrix (Fin N) (Fin N) (MvPolynomial (Fin n) ℤ)) (hM : ∀ i j, w841495 e K (M i j)) :
    w841495 (N * e) (N.factorial * ((e + 1) ^ n * K) ^ N) M.det := by
  rw [Matrix.det_apply]
  have h := w490431 (Finset.univ : Finset (Equiv.Perm (Fin N)))
    (fun σ => Equiv.Perm.sign σ • ∏ i, M (σ i) i) (e := N * e)
    (K := ((e + 1) ^ n * K) ^ N) (fun σ _ => by
      have := w197565 w728137 (Finset.univ : Finset (Fin N)) (fun i => M (σ i) i)
        (fun i _ => hM _ _)
      simpa using w261779 (Equiv.Perm.sign σ) this)
  simpa [Finset.card_univ, Fintype.card_perm] using h

private theorem w279324 {n e H : ℕ} {F : MvPolynomial (Fin (n + 1)) ℤ}
    (hF : w841495 e H F) (j : ℕ) : w841495 e H ((MvPolynomial.finSuccEquiv ℤ n F).coeff j) := by
  refine ⟨?_, fun m => ?_⟩
  · by_cases hj : (MvPolynomial.finSuccEquiv ℤ n F).coeff j = 0
    · simp [hj]
    · have := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le F j hj
      have := hF.1
      omega
  · rw [MvPolynomial.finSuccEquiv_coeff_coeff]
    exact hF.2 _

private theorem w310517 {n e H : ℕ} {F : MvPolynomial (Fin (n + 1)) ℤ}
    (hF : w841495 e H F) : (MvPolynomial.finSuccEquiv ℤ n F).natDegree ≤ e := by
  rw [MvPolynomial.natDegree_finSuccEquiv]
  exact (MvPolynomial.degreeOf_le_totalDegree F 0).trans hF.1

private theorem w588654 {n e H : ℕ} {F : MvPolynomial (Fin (n + 1)) ℤ}
    (hF : w841495 e H F) (j : ℕ) :
    w841495 e ((e + 1) * H) ((derivative (MvPolynomial.finSuccEquiv ℤ n F)).coeff j) := by
  set P := MvPolynomial.finSuccEquiv ℤ n F
  rw [Polynomial.coeff_derivative]
  by_cases hj : P.coeff (j + 1) = 0
  · rw [hj, zero_mul]
    exact w918700 _ _
  have w862095 : j + 1 ≤ e := (Polynomial.le_natDegree_of_ne_zero hj).trans
    (w310517 hF)
  have hc : w841495 e H (P.coeff (j + 1)) := w279324 hF (j + 1)
  have heq : P.coeff (j + 1) * ((j : MvPolynomial (Fin n) ℤ) + 1) = (j + 1) • P.coeff (j + 1) := by
    rw [nsmul_eq_mul]
    push_cast
    ring
  rw [heq]
  refine ⟨(MvPolynomial.totalDegree_smul_le _ _).trans hc.1, fun m => ?_⟩
  rw [MvPolynomial.coeff_smul, nsmul_eq_mul, abs_mul]
  have h1 := hc.2 m
  have h2 : |((j + 1 : ℕ) : ℤ)| ≤ ((e + 1 : ℕ) : ℤ) := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (by omega : j + 1 ≤ e + 1)
  push_cast at h1 h2 ⊢
  exact mul_le_mul h2 h1 (abs_nonneg _) (by positivity)

private theorem w112239 {n e K : ℕ} (f g : (MvPolynomial (Fin n) ℤ)[X]) (a b : ℕ)
    (hf : ∀ k, w841495 e K (f.coeff k)) (hg : ∀ k, w841495 e K (g.coeff k))
    (i j : Fin (a + b)) : w841495 e K (sylvester f g a b i j) := by
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact hg _
    · exact w918700 _ _
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact hf _
    · exact w918700 _ _

private theorem w643313 {n e H N : ℕ} (hN : N ≤ 2 * e)
    (hH : 1 ≤ H) :
    N.factorial * ((e + 1) ^ n * ((e + 1) * H)) ^ N ≤ w760634 n e H := by
  unfold w760634
  have h1 : N.factorial ≤ (2 * e + 1) ^ N :=
    (Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left (by omega) N)
  have h2 : (e + 1) ^ n ≤ (2 * e * e + 1) ^ n :=
    Nat.pow_le_pow_left (by nlinarith [Nat.le_mul_self e]) n
  have hB : 1 ≤ (2 * e + 1) * (2 * e * e + 1) ^ n * (e + 1) * H := by
    have : 1 ≤ (2 * e * e + 1) ^ n := Nat.one_le_pow _ _ (by omega)
    have : 1 ≤ (2 * e + 1) * (2 * e * e + 1) ^ n := Nat.one_le_iff_ne_zero.2 (by positivity)
    have : 1 ≤ (2 * e + 1) * (2 * e * e + 1) ^ n * (e + 1) := Nat.one_le_iff_ne_zero.2
      (by positivity)
    exact Nat.one_le_iff_ne_zero.2 (by positivity)
  calc N.factorial * ((e + 1) ^ n * ((e + 1) * H)) ^ N
      ≤ (2 * e + 1) ^ N * ((2 * e * e + 1) ^ n * ((e + 1) * H)) ^ N := by
        gcongr
    _ = ((2 * e + 1) * (2 * e * e + 1) ^ n * (e + 1) * H) ^ N := by
        rw [← mul_pow]
        ring
    _ ≤ ((2 * e + 1) * (2 * e * e + 1) ^ n * (e + 1) * H) ^ (2 * e + 1) :=
        Nat.pow_le_pow_right hB (by omega)

private theorem w004188 (w728137 : w063681) {n e H : ℕ}
    (F₁ : MvPolynomial (Fin (n + 1)) ℤ) (hsq : Squarefree (F₁.map (Int.castRingHom ℚ)))
    (hprim : ∀ q : MvPolynomial (Fin n) ℚ,
      MvPolynomial.rename Fin.succ q ∣ F₁.map (Int.castRingHom ℚ) → IsUnit q)
    (hF : w841495 e H F₁) :
    ∃ (U V : Polynomial (MvPolynomial (Fin n) ℤ)) (D : MvPolynomial (Fin n) ℤ), D ≠ 0 ∧
      U * MvPolynomial.finSuccEquiv ℤ n F₁ + V * derivative (MvPolynomial.finSuccEquiv ℤ n F₁) =
        Polynomial.C D ∧ w841495 (w133703 e) (w760634 n e H) D := by
  set P := MvPolynomial.finSuccEquiv ℤ n F₁ with w799076
  have hF0 : F₁ ≠ 0 := by
    rintro rfl
    exact hsq.ne_zero (map_zero _)
  have hP0 : P ≠ 0 := by simpa [w799076] using hF0
  have hH : 1 ≤ H := by
    obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.1 hF0
    have h1 := hF.2 s
    have h2 : 1 ≤ |F₁.coeff s| := Int.one_le_abs hs
    exact_mod_cast h2.trans h1
  have w497733 : H ≤ w760634 n e H := by
    unfold w760634
    have hB : H ≤ (2 * e + 1) * (2 * e * e + 1) ^ n * (e + 1) * H :=
      Nat.le_mul_of_pos_left H (by positivity)
    exact hB.trans (Nat.le_self_pow (by omega) _)
  have w795580 := w310517 hF
  by_cases hd : P.natDegree = 0
  · refine ⟨1, 0, P.coeff 0, ?_, ?_, ?_⟩
    · intro h0
      apply hP0
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd, h0, map_zero]
    · rw [one_mul, zero_mul, add_zero]
      exact Polynomial.eq_C_of_natDegree_eq_zero hd
    · exact w549794 (w279324 hF 0)
        (by unfold w133703; nlinarith) w497733
  · obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant P (derivative P)
      (le_refl P.natDegree) (le_refl (derivative P).natDegree) (Or.inl hd)
    refine ⟨p, q, P.resultant (derivative P), ?_, by rw [← hpq]; ring, ?_⟩
    · set φ := algebraMap (MvPolynomial (Fin n) ℤ) (FractionRing (MvPolynomial (Fin n) ℤ))
      have hφ : Function.Injective φ := IsFractionRing.injective _ _
      have hsep := w062090 F₁ hsq hprim
      rw [← w799076] at hsep
      have w428092 : resultant (P.map φ) (derivative (P.map φ)) = φ (resultant P (derivative P)) := by
        rw [← resultant_map_map, Polynomial.derivative_map,
          Polynomial.natDegree_map_eq_of_injective hφ,
          Polynomial.natDegree_map_eq_of_injective hφ]
      intro h0
      have hz : resultant (P.map φ) (derivative (P.map φ)) = 0 := by
        rw [w428092, h0, map_zero]
      exact (resultant_eq_zero_iff.1 hz).2 hsep
    · have hN : P.natDegree + (derivative P).natDegree ≤ 2 * e := by
        have := Polynomial.natDegree_derivative_le P
        have w237745 : P.natDegree ≤ e := w795580
        omega
      have w023342 : ∀ i j, w841495 e ((e + 1) * H)
          (sylvester P (derivative P) P.natDegree (derivative P).natDegree i j) :=
        w112239 _ _ _ _
          (fun k => w549794 (w279324 hF k) le_rfl
            (Nat.le_mul_of_pos_left H (by omega)))
          (fun k => w588654 hF k)
      have w557112 := w572703 w728137 _ w023342
      refine w549794 w557112 ?_ (w643313 hN hH)
      unfold w133703
      nlinarith

theorem w360548 : w830505 := by
  intro w728137 n F₁ e H hsq hprim hF
  obtain ⟨U, V, D, hD, hUV, hsize⟩ := w004188 w728137 F₁ hsq hprim hF
  have hF0 : F₁ ≠ 0 := by
    rintro rfl
    exact hsq.ne_zero (map_zero _)
  have hG : MvPolynomial.finSuccEquiv ℤ n F₁ ≠ 0 := by
    simpa using hF0
  refine ⟨U, V, D, hD, hUV, w307313 F₁ _
    (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hG) hD) hprim, ?_⟩
  have hlc := w279324 hF (MvPolynomial.finSuccEquiv ℤ n F₁).natDegree
  have h := w728137 n _ _ _ _ _ _ hlc hsize
  unfold w700048 w140487
  exact w549794 h (le_of_eq (add_comm _ _)) le_rfl

end w387988.w703637
