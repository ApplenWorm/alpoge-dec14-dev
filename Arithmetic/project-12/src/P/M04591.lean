import P.M03121

noncomputable section

namespace w439130.w559789.Field

open Classical MvPolynomial w439130.w469703 w439130.w057554 w439130.w559789.w451509 IntermediateField NumberField Height Module
open IsDedekindDomain w208215

namespace w321270

def w691968 (Ψ : MvPolynomial (Fin 2) ℤ) : Polynomial (Polynomial ℤ) :=
  MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X] Ψ

def w913682 (Ψ : MvPolynomial (Fin 2) ℤ) : Polynomial ℤ :=
  (w691968 Ψ).resultant (Polynomial.derivative (w691968 Ψ))

def w671616 (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4) : Polynomial ℤ :=
  if c i 2 = 0 then Polynomial.C (c i 0) + Polynomial.C (c i 1) * Polynomial.X
  else ∑ m ∈ Ψ.support, Polynomial.C (Ψ.coeff m) * Polynomial.X ^ (m 0) *
    (-(Polynomial.C (c i 0) + Polynomial.C (c i 1) * Polynomial.X)) ^ (m 1) *
    Polynomial.C (c i 2) ^ (Ψ.totalDegree - m 1)

def w198312 (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) : Polynomial ℤ :=
  w913682 Ψ * ∏ i, w671616 Ψ c i

def v596482 (p : Polynomial ℤ) : ℤ := ∑ i ∈ p.support, |p.coeff i|

theorem w271042 (p : Polynomial ℤ) : 0 ≤ v596482 p :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem w188039 (p : Polynomial ℤ) (s : Finset ℕ) (h : p.support ⊆ s) :
    v596482 p = ∑ i ∈ s, |p.coeff i| :=
  Finset.sum_subset h fun i _ hi => by rw [Polynomial.notMem_support_iff.mp hi, abs_zero]

theorem w195403 (p q : Polynomial ℤ) : v596482 (p + q) ≤ v596482 p + v596482 q := by
  rw [w188039 (p + q) _ Polynomial.support_add,
    w188039 p (p.support ∪ q.support) Finset.subset_union_left,
    w188039 q (p.support ∪ q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [Polynomial.coeff_add]; exact abs_add_le _ _

theorem w455110 (n : ℕ) (a : ℤ) : v596482 (Polynomial.monomial n a) = |a| := by
  by_cases ha : a = 0
  · subst ha; simp [v596482]
  · simp [v596482, Polynomial.support_monomial n ha]

theorem w043888 {ι : Type*} (s : Finset ι) (g : ι → Polynomial ℤ) :
    v596482 (∑ i ∈ s, g i) ≤ ∑ i ∈ s, v596482 (g i) :=
  Finset.le_sum_of_subadditive v596482 (by simp [v596482]) w195403 s g

theorem w964272 (p q : Polynomial ℤ) :
    v596482 (p + q) ≤ v596482 p + v596482 q ∧ v596482 (p * q) ≤ v596482 p * v596482 q ∧ v596482 (-p) = v596482 p := by
  refine ⟨w195403 p q, ?_, ?_⟩
  · rw [Polynomial.mul_eq_sum_sum]
    refine (w043888 _ _).trans ?_
    simp_rw [Polynomial.sum_def]
    refine (Finset.sum_le_sum fun i _ => w043888 _ _).trans ?_
    simp_rw [w455110, abs_mul]
    rw [v596482, v596482, Finset.sum_mul_sum]
  · simp [v596482, Polynomial.support_neg, Polynomial.coeff_neg, abs_neg]

theorem w113547 {ι : Type} (s : Finset ι) (f : ι → Polynomial ℤ) :
    v596482 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, v596482 (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [v596482]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have := (w964272 (f a) (∑ i ∈ s, f i)).1
    linarith

theorem w152953 {ι : Type} (s : Finset ι) (f : ι → Polynomial ℤ) (B : ℤ)
    (h : ∀ i ∈ s, v596482 (f i) ≤ B) : v596482 (∏ i ∈ s, f i) ≤ B ^ s.card := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero]
    rw [v596482, ← Polynomial.C_1, Polynomial.support_C one_ne_zero]
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    have h1 := (w964272 (f a) (∏ i ∈ s, f i)).2.1
    have ha' := h a (Finset.mem_insert_self a s)
    have ih' := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h0 := w271042 (f a)
    have h2 := w271042 (∏ i ∈ s, f i)
    have hB : 0 ≤ B := h0.trans ha'
    calc v596482 (f a * ∏ i ∈ s, f i) ≤ v596482 (f a) * v596482 (∏ i ∈ s, f i) := h1
      _ ≤ B * B ^ s.card := mul_le_mul ha' ih' h2 hB
      _ = B ^ s.card * B := mul_comm _ _

theorem w414524 (u : ℤˣ) (p : Polynomial ℤ) : v596482 (u • p) = v596482 p := by
  rcases Int.units_eq_one_or u with hu | hu <;> subst hu
  · simp
  · rw [Units.neg_smul, one_smul]
    exact (w964272 p p).2.2

theorem w727562 (k B e : ℕ) (M : Matrix (Fin k) (Fin k) (Polynomial ℤ))
    (h : ∀ i j, v596482 (M i j) ≤ B ∧ (M i j).natDegree ≤ e) :
    v596482 M.det ≤ ((k.factorial * B ^ k : ℕ) : ℤ) ∧ M.det.natDegree ≤ k * e := by
  constructor
  · rw [Matrix.det_apply]
    refine (w113547 _ _).trans ?_
    have w220495 : ∀ σ : Equiv.Perm (Fin k),
        v596482 (Equiv.Perm.sign σ • ∏ i, M (σ i) i) ≤ (B : ℤ) ^ k := by
      intro σ
      rw [w414524]
      have := w152953 Finset.univ (fun i => M (σ i) i) (B : ℤ)
        (fun i _ => (h (σ i) i).1)
      simpa using this
    refine (Finset.sum_le_sum fun σ _ => w220495 σ).trans ?_
    simp [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  · rw [Matrix.det_apply]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
    refine (Polynomial.natDegree_smul_le _ _).trans ?_
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => (h (σ i) i).2).trans ?_
    simp

theorem w753180 (f H : Polynomial ℤ) (hd : f ∣ H) (hH : H ≠ 0) (i : ℕ) :
    |f.coeff i| ≤ 2 ^ f.natDegree * v596482 H := by
  obtain ⟨q, rfl⟩ := hd
  have hq : q ≠ 0 := right_ne_zero_of_mul hH
  have hinj : Function.Injective (Int.castRingHom ℂ) := RingHom.injective_int _
  have h1 := Polynomial.norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure i
    (f.map (Int.castRingHom ℂ)) (q.map (Int.castRingHom ℂ))
    (Polynomial.one_le_mahlerMeasure_of_ne_zero hq)
  rw [← Polynomial.map_mul, Polynomial.natDegree_map_eq_of_injective hinj,
    Polynomial.coeff_map] at h1
  have h2 := Polynomial.mahlerMeasure_le_sum_norm_coeff ((f * q).map (Int.castRingHom ℂ))
  have h3 : ((f * q).map (Int.castRingHom ℂ)).sum (fun _ a => ‖a‖) =
      ((v596482 (f * q) : ℤ) : ℝ) := by
    rw [Polynomial.sum_def, Polynomial.support_map_of_injective _ hinj, v596482]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.coeff_map, eq_intCast, Complex.norm_intCast]
  have hch : ((f.natDegree.choose i : ℕ) : ℝ) ≤ 2 ^ f.natDegree := by
    exact_mod_cast Nat.choose_le_two_pow _ _
  have w646646 := Polynomial.mahlerMeasure_nonneg ((f * q).map (Int.castRingHom ℂ))
  have hc : ‖(Int.castRingHom ℂ) (f.coeff i)‖ = ((|f.coeff i| : ℤ) : ℝ) := by
    rw [eq_intCast, Complex.norm_intCast, Int.cast_abs]
  have key : ((|f.coeff i| : ℤ) : ℝ) ≤ ((2 ^ f.natDegree * v596482 (f * q) : ℤ) : ℝ) := by
    calc ((|f.coeff i| : ℤ) : ℝ) = ‖(Int.castRingHom ℂ) (f.coeff i)‖ := hc.symm
      _ ≤ _ := h1
      _ ≤ 2 ^ f.natDegree * ((f * q).map (Int.castRingHom ℂ)).mahlerMeasure :=
        mul_le_mul_of_nonneg_right hch w646646
      _ ≤ 2 ^ f.natDegree * ((v596482 (f * q) : ℤ) : ℝ) :=
        mul_le_mul_of_nonneg_left (h2.trans h3.le) (by positivity)
      _ = ((2 ^ f.natDegree * v596482 (f * q) : ℤ) : ℝ) := by push_cast; ring
  exact_mod_cast key

theorem w766581 (H : Polynomial ℤ) (hH : H ≠ 0) : ∃ f : Polynomial ℤ,
    (f.map (Int.castRingHom ℚ)).Separable ∧ f ∣ H ∧
      ∀ x : ℂ, Polynomial.aeval x H = 0 → Polynomial.aeval x f = 0 := by
  have e : algebraMap ℤ ℚ = Int.castRingHom ℚ := RingHom.ext_int _ _
  have w285364 : H.map (Int.castRingHom ℚ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (RingHom.injective_int (Int.castRingHom ℚ))).mpr hH
  have hrs : (UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ))).Separable :=
    PerfectField.separable_iff_squarefree.mpr UniqueFactorizationMonoid.squarefree_radical
  have w993752 : UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)) ∣
      H.map (Int.castRingHom ℚ) := UniqueFactorizationMonoid.radical_dvd_self
  obtain ⟨b, hb, hg⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ)
    (UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)))
  have w055743 : (b : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hb
  have w822889 : (IsLocalization.integerNormalization (nonZeroDivisors ℤ)
      (UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)))).map (Int.castRingHom ℚ) =
      Polynomial.C (b : ℚ) * UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)) := by
    rw [e] at hg
    rw [hg, Algebra.smul_def, Polynomial.algebraMap_apply, e]
    rfl
  have hr0 : UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)) ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at w993752
    exact w285364 w993752
  have hg0 : IsLocalization.integerNormalization (nonZeroDivisors ℤ)
      (UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ))) ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at w822889
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr w055743) hr0 w822889.symm
  refine ⟨(IsLocalization.integerNormalization (nonZeroDivisors ℤ)
    (UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)))).primPart, ?_, ?_, ?_⟩
  · refine Polynomial.Separable.of_dvd ?_ (Polynomial.map_dvd _ (Polynomial.primPart_dvd _))
    rw [w822889]
    exact Polynomial.Separable.unit_mul (Polynomial.isUnit_C.mpr (IsUnit.mk0 _ w055743)) hrs
  · refine (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _
      (Polynomial.isPrimitive_primPart _)).mpr ?_
    have hu : Polynomial.C (b : ℚ) * H.map (Int.castRingHom ℚ) ∣ H.map (Int.castRingHom ℚ) :=
      ⟨Polynomial.C (b : ℚ)⁻¹, by
        rw [mul_right_comm, ← Polynomial.C_mul, mul_inv_cancel₀ w055743, Polynomial.C_1, one_mul]⟩
    refine ((Polynomial.map_dvd _ (Polynomial.primPart_dvd _)).trans ?_).trans hu
    rw [w822889]
    exact mul_dvd_mul_left _ w993752
  · intro x hx
    have hxq : Polynomial.aeval x (H.map (Int.castRingHom ℚ)) = 0 := by
      rw [← e, Polynomial.aeval_map_algebraMap]
      exact hx
    have hint : IsIntegral ℚ x := (show IsAlgebraic ℚ x from ⟨_, w285364, hxq⟩).isIntegral
    have hm : minpoly ℚ x ∣ UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)) :=
      (UniqueFactorizationMonoid.dvd_radical_iff_of_irreducible (minpoly.irreducible hint)
        w285364).mpr (minpoly.dvd ℚ x hxq)
    have hrx : Polynomial.aeval x
        (UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ))) = 0 := by
      obtain ⟨q, hq⟩ := hm
      rw [hq, map_mul, minpoly.aeval, zero_mul]
    have hgx := IsLocalization.integerNormalization_aeval_eq_zero (nonZeroDivisors ℤ) _ hrx
    rw [Polynomial.eq_C_content_mul_primPart (IsLocalization.integerNormalization
      (nonZeroDivisors ℤ) (UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)))),
      map_mul, Polynomial.aeval_C] at hgx
    have hc0 := (Polynomial.content_eq_zero_iff).not.mpr hg0
    rcases mul_eq_zero.mp hgx with h | h
    · exact absurd (by simpa using h) hc0
    · exact h

theorem w173964 (K : Type) [CommRing K] (Φ : MvPolynomial (Fin 2) ℤ) (x y : K) :
    MvPolynomial.aeval ![x, y] Φ =
        (w691968 Φ).eval₂ (Polynomial.eval₂RingHom (Int.castRingHom K) x) y ∧
      w691968 (pderiv 1 Φ) = Polynomial.derivative (w691968 Φ) := by
  refine ⟨?_, ?_⟩
  · induction Φ using MvPolynomial.induction_on with
    | C a =>
      simp only [w691968, eq_intCast]
      rw [map_intCast, map_intCast]
      exact (map_intCast
        (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Int.castRingHom K) x) y) a).symm
    | add p q hp hq => simp only [map_add, w691968, Polynomial.eval₂_add] at *; rw [hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, w691968, Polynomial.eval₂_mul] at *
      rw [hp]
      fin_cases i <;> simp
  · induction Φ using MvPolynomial.induction_on with
    | C a => simp [w691968]
    | add p q hp hq => simp only [map_add, w691968] at *; rw [hp, hq]
    | mul_X p i hp =>
      rw [Derivation.leibniz]
      simp only [map_add, map_mul, smul_eq_mul, w691968, Polynomial.derivative_mul] at *
      rw [hp]
      fin_cases i <;> simp [pderiv_X] <;> ring

theorem w054120 (P : MvPolynomial (Fin 2) ℤ) (k : ℕ) :
    (w691968 P).coeff k = ∑ m ∈ P.support,
      if m 1 = k then Polynomial.monomial (m 0) (P.coeff m) else 0 := by
  conv_lhs => rw [w691968, P.as_sum, map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, eq_intCast]
  rw [← Polynomial.C_eq_intCast, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
    Polynomial.coeff_C_mul_X_pow, ← Polynomial.C_eq_intCast, Int.cast_id,
    Polynomial.C_mul_X_pow_eq_monomial]
  simp only [eq_comm]

theorem w113006 (P : MvPolynomial (Fin 2) ℤ) (k : ℕ) :
    (MvPolynomial.aeval ![(1 : Polynomial ℚ), Polynomial.X] P).coeff k =
      ∑ m ∈ P.support, if m 1 = k then (P.coeff m : ℚ) else 0 := by
  conv_lhs => rw [P.as_sum, map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul, eq_intCast]
  rw [← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul_X_pow]
  simp only [eq_comm]

theorem w216317 (P : MvPolynomial (Fin 2) ℤ) (m : Fin 2 →₀ ℕ) (hm : m ∈ P.support) :
    m 0 + m 1 ≤ P.totalDegree := by
  have := MvPolynomial.le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this

theorem w724651 (m : Fin 2 →₀ ℕ) (D : ℕ) (h1 : m 1 = D) (h : m 0 + m 1 ≤ D) :
    m = Finsupp.single 1 D := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Finsupp.single_apply, Fin.one_eq_zero_iff]
    simp
    omega
  · simp [h1]

theorem w399844 (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) {κ : Type} [Field κ]
    (s : Fin 4 → κ) (b x₀ y₀ : κ) (h : w439130.w559789.Field.Frame n Ψ c s b x₀ y₀) :
    1 ≤ Ψ.totalDegree ∧ Ψ.totalDegree ≤ n ∧ (w691968 Ψ).natDegree = Ψ.totalDegree ∧
      Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) ≠ 0 ∧
      (w691968 Ψ).leadingCoeff = Polynomial.C (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree)) := by
  have hirr := h.w403806
  have hinf := h.inf.1
  have hD1 : 1 ≤ Ψ.totalDegree := by
    rcases Nat.eq_zero_or_pos Ψ.totalDegree with h0 | h0
    · exfalso
      have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
      rw [hC, MvPolynomial.map_C] at hirr
      by_cases hq : (Int.castRingHom ℚ) (Ψ.coeff 0) = 0
      · rw [hq, map_zero] at hirr
        exact hirr.ne_zero rfl
      · exact hirr.not_isUnit ((Ne.isUnit hq).map MvPolynomial.C)
    · exact h0
  have htop : (top Ψ).coeff Ψ.totalDegree = (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : ℚ) := by
    unfold top
    rw [w113006, Finset.sum_eq_single (Finsupp.single 1 Ψ.totalDegree)]
    · rw [if_pos (by simp), MvPolynomial.coeff_homogeneousComponent, if_pos (by simp)]
    · intro m hm w713276
      rw [if_neg]
      intro h1
      apply w713276
      apply w724651 m _ h1
      apply w216317
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      rw [MvPolynomial.coeff_homogeneousComponent] at hm
      intro h0
      apply hm
      simp [h0]
    · intro hnot
      rw [MvPolynomial.notMem_support_iff.mp hnot]
      simp
  have w173639 : (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : ℚ) ≠ 0 := by
    rw [← htop]
    have w713276 : top Ψ ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hinf
      omega
    have := Polynomial.leadingCoeff_ne_zero.mpr w713276
    rwa [Polynomial.leadingCoeff, hinf] at this
  have hc : Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) ≠ 0 := by exact_mod_cast w173639
  have w492350 : (w691968 Ψ).coeff Ψ.totalDegree =
      Polynomial.C (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree)) := by
    rw [w054120, Finset.sum_eq_single (Finsupp.single 1 Ψ.totalDegree)]
    · rw [if_pos (by simp)]
      simp
    · intro m hm w713276
      rw [if_neg]
      intro h1
      exact w713276 (w724651 m _ h1 (w216317 Ψ m hm))
    · intro hnot
      rw [MvPolynomial.notMem_support_iff.mp hnot]
      simp
  have hyk : ∀ k, Ψ.totalDegree < k → (w691968 Ψ).coeff k = 0 := by
    intro k hk
    rw [w054120]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [if_neg]
    have := w216317 Ψ m hm
    omega
  have w083233 : (w691968 Ψ).natDegree = Ψ.totalDegree := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hyk
    · rw [w492350]
      exact Polynomial.C_ne_zero.mpr hc
  refine ⟨hD1, h.size.1.1, w083233, hc, ?_⟩
  rw [Polynomial.leadingCoeff, w083233, w492350]

theorem w964943 (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4)
    (x y : ℂ) (hΨ : MvPolynomial.aeval ![x, y] Ψ = 0) (hl : v957874 c 1 x y i = 0) :
    Polynomial.aeval x (w671616 Ψ c i) = 0 := by
  have hl' : ((c i 0 : ℤ) : ℂ) + (c i 1 : ℂ) * x +
      (c i 2 : ℂ) * y = 0 := by
    simpa [v957874] using hl
  unfold w671616
  split_ifs with h2
  · simp only [map_add, map_mul, Polynomial.aeval_X, eq_intCast, map_intCast]
    simpa [h2] using hl'
  · have hy : -((c i 0 : ℂ) + (c i 1 : ℂ) * x) =
        (c i 2 : ℂ) * y := by linear_combination -hl'
    rw [map_sum]
    have key : ∀ m ∈ Ψ.support, Polynomial.aeval x (Polynomial.C (Ψ.coeff m) *
        Polynomial.X ^ (m 0) * (-(Polynomial.C (c i 0) + Polynomial.C (c i 1) * Polynomial.X)) ^
          (m 1) * Polynomial.C (c i 2) ^ (Ψ.totalDegree - m 1)) =
        (c i 2 : ℂ) ^ Ψ.totalDegree *
          ((Ψ.coeff m : ℂ) * (x ^ (m 0) * y ^ (m 1))) := by
      intro m hm
      have hle : m 1 ≤ Ψ.totalDegree := by
        have := MvPolynomial.le_totalDegree hm
        rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at this
        omega
      simp only [map_mul, map_pow, map_neg, map_add, Polynomial.aeval_X, eq_intCast,
        map_intCast]
      rw [hy, mul_pow]
      conv_rhs => rw [← Nat.sub_add_cancel hle, pow_add]
      ring
    rw [Finset.sum_congr rfl key, ← Finset.mul_sum]
    have he : MvPolynomial.aeval ![x, y] Ψ = ∑ m ∈ Ψ.support,
        (Ψ.coeff m : ℂ) * (x ^ (m 0) * y ^ (m 1)) := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
      simp [Fin.prod_univ_two]
    rw [← he, hΨ, mul_zero]

theorem w111746 : ∃ e : MvPolynomial (Fin 2) ℚ ≃+* Polynomial (Polynomial ℚ),
    ∀ p, e p = (MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X] :
      MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial (Polynomial ℚ)) p := by
  let f : MvPolynomial (Fin 2) ℚ →+* Polynomial (Polynomial ℚ) :=
    (MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X] :
      MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial (Polynomial ℚ)).toRingHom
  let g : Polynomial (Polynomial ℚ) →+* MvPolynomial (Fin 2) ℚ :=
    Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (X 0)) (X 1)
  have hgf : g.comp f = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [f, g, Polynomial.eval₂_C]
    · intro i; fin_cases i <;> simp [f, g]
  have hfg : f.comp g = RingHom.id _ := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · exact RingHom.ext_rat _ _
      · simp [f, g]
    · simp [f, g]
  exact ⟨RingEquiv.ofRingHom f g hfg hgf, fun p => rfl⟩

theorem w066617 (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) {κ : Type} [Field κ]
    (s : Fin 4 → κ) (b x₀ y₀ : κ) (h : w439130.w559789.Field.Frame n Ψ c s b x₀ y₀) : w913682 Ψ ≠ 0 := by
  obtain ⟨-, -, -, hc0, hlc⟩ := w399844 n Ψ c s b x₀ y₀ h
  obtain ⟨e, he⟩ := w111746
  let φ : Polynomial ℤ →+* Polynomial ℚ := Polynomial.mapRingHom (Int.castRingHom ℚ)
  have hφ : Function.Injective φ := Polynomial.map_injective _ Int.cast_injective
  have hPQ : (w691968 Ψ).map φ = e (MvPolynomial.map (Int.castRingHom ℚ) Ψ) := by
    rw [he]
    have key : (Polynomial.mapRingHom φ).comp
        (MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X] :
          MvPolynomial (Fin 2) ℤ →ₐ[ℤ] Polynomial (Polynomial ℤ)).toRingHom =
        (MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X] :
          MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial (Polynomial ℚ)).toRingHom.comp
          (MvPolynomial.map (Int.castRingHom ℚ)) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [φ]
      · intro i; fin_cases i <;> simp [φ]
    exact congrArg (fun F => F Ψ) key
  have hirr : Irreducible ((w691968 Ψ).map φ) := by
    rw [hPQ]; exact (MulEquiv.irreducible_iff e).2 h.w403806
  have hprim : ((w691968 Ψ).map φ).IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    have h1 := (Polynomial.C_dvd_iff_dvd_coeff r _).1 hr ((w691968 Ψ).map φ).natDegree
    rw [Polynomial.coeff_natDegree, Polynomial.leadingCoeff_map_of_injective hφ, hlc] at h1
    refine isUnit_of_dvd_unit h1 ?_
    simp only [φ, Polynomial.coe_mapRingHom, Polynomial.map_C]
    have hq : ((Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 hc0
    exact Polynomial.isUnit_C.2 hq.isUnit
  have w768943 := (hprim.irreducible_iff_irreducible_map_fraction_map (K := RatFunc ℚ)).1 hirr
  let ι : Polynomial ℤ →+* RatFunc ℚ := (algebraMap (Polynomial ℚ) (RatFunc ℚ)).comp φ
  have hι : Function.Injective ι :=
    (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ)).comp hφ
  rw [Polynomial.map_map] at w768943
  have hsep : ((w691968 Ψ).map ι).Separable := w768943.separable
  have w713276 := Polynomial.resultant_ne_zero _ _ hsep
  rw [Polynomial.derivative_map, Polynomial.natDegree_map_eq_of_injective hι,
    Polynomial.natDegree_map_eq_of_injective hι, Polynomial.resultant_map_map] at w713276
  intro h0
  apply w713276
  unfold w913682 at h0
  rw [h0, map_zero]

theorem w890137 (u v : ℤ) (a b k : ℕ) (hk : a + b ≤ k) :
    (Polynomial.X ^ a * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ b).coeff k =
      if a + b = k then u ^ b else 0 := by
  rw [Polynomial.coeff_X_pow_mul', if_pos (by omega)]
  have hd : (Polynomial.C u * Polynomial.X + Polynomial.C v).natDegree ≤ 1 :=
    Polynomial.natDegree_linear_le
  split_ifs with h
  · have e : k - a = b * 1 := by omega
    rw [e, Polynomial.coeff_pow_of_natDegree_le hd, Polynomial.coeff_add,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    simp
  · apply Polynomial.coeff_eq_zero_of_natDegree_lt
    calc _ ≤ b * 1 := Polynomial.natDegree_pow_le_of_le b hd
      _ < k - a := by omega

theorem w713867 (Ψ : MvPolynomial (Fin 2) ℤ) (m : Fin 2 →₀ ℕ) (hm : m ∈ Ψ.support) :
    m 0 + m 1 ≤ Ψ.totalDegree := by
  have := MvPolynomial.le_totalDegree hm
  simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using this

theorem w131006 (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4)
    (w009678 : c i 2 ≠ 0) :
    (w671616 Ψ c i).coeff Ψ.totalDegree = ∑ m ∈ Ψ.support,
      Ψ.coeff m * c i 2 ^ (Ψ.totalDegree - m 1) *
        (if m 0 + m 1 = Ψ.totalDegree then (-c i 1) ^ m 1 else 0) := by
  unfold w671616
  rw [if_neg w009678, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m hm => ?_
  have e : Polynomial.C (Ψ.coeff m) * Polynomial.X ^ (m 0) *
      (-(Polynomial.C (c i 0) + Polynomial.C (c i 1) * Polynomial.X)) ^ (m 1) *
      Polynomial.C (c i 2) ^ (Ψ.totalDegree - m 1) =
      Polynomial.C (Ψ.coeff m * c i 2 ^ (Ψ.totalDegree - m 1)) *
        (Polynomial.X ^ (m 0) *
          (Polynomial.C (-c i 1) * Polynomial.X + Polynomial.C (-c i 0)) ^ (m 1)) := by
    simp only [map_mul, map_pow, map_neg]; ring
  rw [e, Polynomial.coeff_C_mul, w890137 _ _ _ _ _ (w713867 Ψ m hm)]

theorem w840903 (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4)
    (w009678 : c i 2 ≠ 0) :
    (((w671616 Ψ c i).coeff Ψ.totalDegree : ℤ) : ℚ) =
      (c i 2 : ℚ) ^ Ψ.totalDegree * (top Ψ).eval (-(c i 1 : ℚ) / c i 2) := by
  have w197862 : (c i 2 : ℚ) ≠ 0 := by exact_mod_cast w009678
  rw [w131006 Ψ c i w009678]
  unfold top
  rw [homogeneousComponent_apply, map_sum, Polynomial.eval_finsetSum, Finset.sum_filter,
    Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle := w713867 Ψ m hm
  have w795580 : m.degree = m 0 + m 1 := by rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
  rw [w795580, aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  split_ifs with w413249
  · obtain ⟨k, hk⟩ : ∃ k, Ψ.totalDegree = k + m 1 := ⟨Ψ.totalDegree - m 1, by omega⟩
    simp
    rw [hk, Nat.add_sub_cancel, pow_add, div_pow]
    field_simp
  · simp

theorem w115953 (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) {κ : Type} [Field κ]
    (s : Fin 4 → κ) (b x₀ y₀ : κ) (h : w439130.w559789.Field.Frame n Ψ c s b x₀ y₀) (i : Fin 4) :
    w671616 Ψ c i ≠ 0 := by
  obtain ⟨hD1, -, -, -, -⟩ := w399844 n Ψ c s b x₀ y₀ h
  have hcop := h.inf.2.2 i
  have htop := h.inf.1
  by_cases w009678 : c i 2 = 0
  · have hc1 : c i 1 ≠ 0 := by
      intro hc1
      have h0 : v957874 c (0 : Polynomial ℚ) 1 Polynomial.X i = 0 := by
        simp [v957874, hc1, w009678]
      rw [h0, isCoprime_zero_right] at hcop
      have := Polynomial.natDegree_eq_zero_of_isUnit hcop
      omega
    unfold w671616
    rw [if_pos w009678]
    intro h0
    have := congrArg (fun p => Polynomial.coeff p 1) h0
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at this
    simp at this
    exact hc1 this
  · have w197862 : (c i 2 : ℚ) ≠ 0 := by exact_mod_cast w009678
    have w745081 : (v957874 c (0 : Polynomial ℚ) 1 Polynomial.X i).eval (-(c i 1 : ℚ) / c i 2) = 0 := by
      simp [v957874]
      field_simp
      ring
    have w592256 : (top Ψ).eval (-(c i 1 : ℚ) / c i 2) ≠ 0 := by
      obtain ⟨u, v, huv⟩ := hcop
      intro h0
      have := congrArg (Polynomial.eval   (-(c i 1 : ℚ) / c i 2)) huv
      simp only [Polynomial.eval_add, Polynomial.eval_mul, h0, w745081, mul_zero, add_zero,
        Polynomial.eval_one] at this
      exact zero_ne_one this
    have w639332 := w840903 Ψ c i         w009678
    intro h0
    rw [h0, Polynomial.coeff_zero, Int.cast_zero] at w639332
    exact (mul_ne_zero (pow_ne_zero _ w197862) w592256) w639332.symm

theorem w833592 (p : Polynomial ℤ) (S : Finset ℕ) (hS : p.support ⊆ S) :
    v596482 p = ∑ i ∈ S, |p.coeff i| := by
  unfold v596482
  refine Finset.sum_subset hS fun i _ hi => ?_
  rw [Polynomial.notMem_support_iff.mp hi, abs_zero]

theorem w036349 (k : ℕ) (a : ℤ) : v596482 (Polynomial.monomial k a) = |a| := by
  rw [w833592 _ {k} (Polynomial.support_monomial_subset k a)]
  simp

theorem w360784 (Ψ : MvPolynomial (Fin 2) ℤ) :
    w691968 Ψ = ∑ m ∈ Ψ.support,
      Polynomial.C (Polynomial.monomial (m 0) (Ψ.coeff m)) * Polynomial.X ^ (m 1) := by
  unfold w691968
  conv_lhs => rw [Ψ.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Fin.prod_univ_two, ← Polynomial.C_mul_X_pow_eq_monomial]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_pow]
  rw [← mul_assoc]
  congr 2

theorem w109700 (Ψ : MvPolynomial (Fin 2) ℤ) (j : ℕ) :
    (w691968 Ψ).coeff j = ∑ m ∈ Ψ.support,
      if j = m 1 then Polynomial.monomial (m 0) (Ψ.coeff m) else 0 := by
  rw [w360784, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]

theorem w402791 (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (hb : v992012 n Ψ)
    (j : ℕ) : v596482 ((w691968 Ψ).coeff j) ≤ 2 ^ n ∧ ((w691968 Ψ).coeff j).natDegree ≤ n := by
  rw [w109700]
  constructor
  · refine (Finset.le_sum_of_subadditive v596482 (by simp [v596482]) (fun p q => (w964272 p q).1)
      _ _).trans ?_
    calc ∑ m ∈ Ψ.support,
          v596482 (if j = m 1 then Polynomial.monomial (m 0) (Ψ.coeff m) else 0)
        ≤ ∑ m ∈ Ψ.support, ((Ψ.coeff m).natAbs : ℤ) := Finset.sum_le_sum fun m _ => by
          split_ifs
          · rw [w036349, Int.abs_eq_natAbs]
          · simp [v596482]
      _ ≤ 2 ^ n := by exact_mod_cast hb.2
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    split_ifs
    · refine (Polynomial.natDegree_monomial_le _).trans (le_trans ?_ hb.1)
      have := MvPolynomial.le_totalDegree hm
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
      omega
    · simp

theorem w465932 (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (hb : v992012 n Ψ)
    (hd : (w691968 Ψ).natDegree ≤ n) (j : ℕ) :
    v596482 ((Polynomial.derivative (w691968 Ψ)).coeff j) ≤ ((n * 2 ^ n : ℕ) : ℤ) ∧
      ((Polynomial.derivative (w691968 Ψ)).coeff j).natDegree ≤ n := by
  rw [Polynomial.coeff_derivative]
  obtain ⟨h1, h2⟩ := w402791 n Ψ hb (j + 1)
  by_cases hj : j + 1 ≤ n
  · have e : ((j : Polynomial ℤ) + 1) = Polynomial.monomial 0 ((j + 1 : ℕ) : ℤ) := by
      rw [Polynomial.monomial_zero_left]; simp
    rw [e]
    constructor
    · refine ((w964272 _ _).2.1).trans ?_
      rw [w036349, abs_of_nonneg (by positivity)]
      have : ((j + 1 : ℕ) : ℤ) ≤ n := by exact_mod_cast hj
      push_cast
      nlinarith [w271042 ((w691968 Ψ).coeff (j + 1))]
    · rw [Polynomial.monomial_zero_left]
      exact (Polynomial.natDegree_mul_C_le _ _).trans h2
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    simp [v596482]

theorem w341412 (f g : Polynomial (Polynomial ℤ)) (m k : ℕ)
    (i j : Fin (m + k)) :
    Polynomial.sylvester f g m k i j = 0 ∨ (∃ t, Polynomial.sylvester f g m k i j = f.coeff t) ∨
      ∃ t, Polynomial.sylvester f g m k i j = g.coeff t := by
  unfold Polynomial.sylvester
  rw [Matrix.of_apply]
  induction j using Fin.addCases with
  | left j₁ =>
    rw [Fin.addCases_left]
    split_ifs
    · exact Or.inr (Or.inr ⟨_, rfl⟩)
    · exact Or.inl rfl
  | right j₁ =>
    rw [Fin.addCases_right]
    split_ifs
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
    · exact Or.inl rfl

theorem w504277 (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ 2 * n) :
    k.factorial * (n * 2 ^ n) ^ k ≤ 2 ^ (6 * n ^ 2 + 2 * n) := by
  have hn2 : n ≤ 2 ^ n := (Nat.lt_pow_self (by norm_num)).le
  have h1 : k.factorial ≤ (2 * n) ^ (2 * n) :=
    (Nat.factorial_le_pow k).trans
      ((Nat.pow_le_pow_left hk k).trans (Nat.pow_le_pow_right (by omega) hk))
  have h2 : (n * 2 ^ n) ^ k ≤ (n * 2 ^ n) ^ (2 * n) :=
    Nat.pow_le_pow_right (by positivity) hk
  have h3 : (2 * n) ^ (2 * n) ≤ (2 ^ (n + 1)) ^ (2 * n) :=
    Nat.pow_le_pow_left (by rw [pow_succ]; omega) _
  have h4 : (n * 2 ^ n) ^ (2 * n) ≤ (2 ^ n * 2 ^ n) ^ (2 * n) :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hn2) _
  calc k.factorial * (n * 2 ^ n) ^ k
      ≤ (2 ^ (n + 1)) ^ (2 * n) * (2 ^ n * 2 ^ n) ^ (2 * n) :=
        Nat.mul_le_mul (h1.trans h3) (h2.trans h4)
    _ = 2 ^ (6 * n ^ 2 + 2 * n) := by
        rw [← pow_add, ← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        ring

theorem w961178 (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) {κ : Type} [Field κ]
    (s : Fin 4 → κ) (b x₀ y₀ : κ) (h : w439130.w559789.Field.Frame n Ψ c s b x₀ y₀) :
    (w913682 Ψ).natDegree ≤ 2 * n ^ 2 ∧ v596482 (w913682 Ψ) ≤ 2 ^ (6 * n ^ 2 + 2 * n) := by
  obtain ⟨hD1, w547519, w795580, -, -⟩ := w399844 n Ψ c s b x₀ y₀ h
  have hb := h.size.1
  have hn : 1 ≤ n := hD1.trans w547519
  have w513159 : (w691968 Ψ).natDegree ≤ n := w795580 ▸ w547519
  have w308868 := Polynomial.natDegree_derivative_le (w691968 Ψ)
  have w023342 : ∀ i j, v596482 (Polynomial.sylvester (w691968 Ψ) (Polynomial.derivative (w691968 Ψ))
      (w691968 Ψ).natDegree (Polynomial.derivative (w691968 Ψ)).natDegree i j) ≤ n * 2 ^ n ∧
      (Polynomial.sylvester (w691968 Ψ) (Polynomial.derivative (w691968 Ψ))
      (w691968 Ψ).natDegree (Polynomial.derivative (w691968 Ψ)).natDegree i j).natDegree ≤ n := by
    intro i j
    rcases w341412 (w691968 Ψ) (Polynomial.derivative (w691968 Ψ)) _ _ i j
      with e | ⟨t, e⟩ | ⟨t, e⟩ <;> rw [e]
    · simp [v596482]
    · obtain ⟨h1, h2⟩ := w402791 n Ψ hb t
      refine ⟨h1.trans ?_, h2⟩
      exact_mod_cast Nat.le_mul_of_pos_left _ hn
    · exact_mod_cast w465932 n Ψ hb w513159 t
  obtain ⟨w460799, w263493⟩ := w727562 _ (n * 2 ^ n) n _ w023342
  have hk : (w691968 Ψ).natDegree + (Polynomial.derivative (w691968 Ψ)).natDegree ≤ 2 * n := by
    omega
  unfold w913682 Polynomial.resultant
  constructor
  · refine w263493.trans ?_
    calc _ ≤ 2 * n * n := Nat.mul_le_mul_right _ hk
      _ = 2 * n ^ 2 := by ring
  · refine w460799.trans ?_
    exact_mod_cast w504277 n _ hn hk

theorem w932211 (p : Polynomial ℤ) (t : Finset ℕ) (ht : p.support ⊆ t) :
    v596482 p = ∑ j ∈ t, |p.coeff j| := by
  unfold v596482
  refine Finset.sum_subset ht fun x _ hx => ?_
  rw [Polynomial.notMem_support_iff.mp hx, abs_zero]

theorem w389574 (a : ℤ) : v596482 (Polynomial.C a) = |a| := by
  rw [w932211 _ {0} (Polynomial.support_C_subset a)]
  simp

theorem w642176 (k : ℕ) : v596482 ((Polynomial.X : Polynomial ℤ) ^ k) = 1 := by
  rw [w932211 _ {k} (Polynomial.support_X_pow k).le]
  simp

theorem w340482 (p q : Polynomial ℤ) (B C : ℤ) (hp : v596482 p ≤ B) (hq : v596482 q ≤ C) :
    v596482 (p * q) ≤ B * C :=
  (w964272 p q).2.1.trans (mul_le_mul hp hq (w271042 q) ((w271042 p).trans hp))

theorem w756579 (p : Polynomial ℤ) (k : ℕ) : v596482 (p ^ k) ≤ v596482 p ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, ← Polynomial.C_1, w389574, abs_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact w340482 _ _ _ _ ih le_rfl

theorem w128276 (n D m : ℕ) (hm : m ≤ D) (hD : D ≤ n) :
    (n + 1) * m + n * (D - m) ≤ n ^ 2 + n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have : n * (m + k) ≤ n * n := Nat.mul_le_mul_left n hD
  rw [Nat.add_sub_cancel_left]
  nlinarith

theorem w701467 (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) {κ : Type} [Field κ]
    (s : Fin 4 → κ) (b x₀ y₀ : κ) (h : w439130.w559789.Field.Frame n Ψ c s b x₀ y₀) (i : Fin 4) :
    (w671616 Ψ c i).natDegree ≤ n ∧ v596482 (w671616 Ψ c i) ≤ 2 ^ (n ^ 2 + 2 * n) := by
  obtain ⟨hD1, w547519, -, -, -⟩ := w399844 n Ψ c s b x₀ y₀ h
  have hc : ∀ j, |c i j| ≤ 2 ^ n := fun j => by
    have := h.size.2 i j
    rw [Int.abs_eq_natAbs]
    exact_mod_cast this
  have w745081 : v596482 (Polynomial.C (c i 0) + Polynomial.C (c i 1) * Polynomial.X) ≤ 2 ^ (n + 1) := by
    calc _ ≤ v596482 (Polynomial.C (c i 0)) + v596482 (Polynomial.C (c i 1) * Polynomial.X) :=
          (w964272 _ _).1
      _ ≤ 2 ^ n + 2 ^ n * 1 := by
          refine add_le_add ((w389574 _).le.trans (hc 0)) (w340482 _ _ _ _
            ((w389574 _).le.trans (hc 1)) ?_)
          rw [← pow_one (Polynomial.X : Polynomial ℤ), w642176]
      _ = 2 ^ (n + 1) := by ring
  have hdl : (Polynomial.C (c i 0) + Polynomial.C (c i 1) * Polynomial.X).natDegree ≤ 1 := by
    rw [add_comm]
    exact Polynomial.natDegree_linear_le
  unfold w671616
  split_ifs with h2
  · refine ⟨hdl.trans hD1 |>.trans w547519, w745081.trans ?_⟩
    exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
  · refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_, ?_⟩
    · have hm' := MvPolynomial.le_totalDegree hm
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hm'
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [← Polynomial.C_pow, Polynomial.natDegree_C, add_zero]
      refine Polynomial.natDegree_mul_le.trans ?_
      refine (add_le_add (Polynomial.natDegree_mul_le.trans (add_le_add
        (Polynomial.natDegree_C _).le (Polynomial.natDegree_X_pow_le _)))
        (Polynomial.natDegree_pow_le)).trans ?_
      rw [Polynomial.natDegree_neg]
      have := Nat.mul_le_mul_left (m 1) hdl
      omega
    · have w240261 : ∑ m ∈ Ψ.support, |Ψ.coeff m| ≤ 2 ^ n := by
        have := h.size.1.2
        simp only [Int.abs_eq_natAbs]
        exact_mod_cast this
      calc _ ≤ ∑ m ∈ Ψ.support, v596482 (Polynomial.C (Ψ.coeff m) * Polynomial.X ^ (m 0) *
              (-(Polynomial.C (c i 0) + Polynomial.C (c i 1) * Polynomial.X)) ^ (m 1) *
              Polynomial.C (c i 2) ^ (Ψ.totalDegree - m 1)) :=
            Finset.le_sum_of_subadditive v596482 (by simp [v596482]) (fun p q => (w964272 p q).1) _ _
        _ ≤ ∑ m ∈ Ψ.support, |Ψ.coeff m| * 2 ^ (n ^ 2 + n) := Finset.sum_le_sum fun m hm => ?_
        _ = (∑ m ∈ Ψ.support, |Ψ.coeff m|) * 2 ^ (n ^ 2 + n) := (Finset.sum_mul _ _ _).symm
        _ ≤ 2 ^ n * 2 ^ (n ^ 2 + n) := mul_le_mul_of_nonneg_right w240261 (by positivity)
        _ = 2 ^ (n ^ 2 + 2 * n) := by rw [← pow_add]; ring_nf
      have hm' := MvPolynomial.le_totalDegree hm
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hm'
      have hL : v596482 (-(Polynomial.C (c i 0) + Polynomial.C (c i 1) * Polynomial.X)) ≤
          2 ^ (n + 1) := by
        rw [(w964272 _ 0).2.2]
        exact w745081
      have ht := w340482 _ _ _ _ (w340482 _ _ _ _
        (w340482 _ _ _ _ (w389574 (Ψ.coeff m)).le (w642176 (m 0)).le)
        ((w756579 _ (m 1)).trans (pow_le_pow_left₀ (w271042 _) hL (m 1))))
        ((w756579 _ (Ψ.totalDegree - m 1)).trans
          (pow_le_pow_left₀ (w271042 _) ((w389574 _).le.trans (hc 2)) _))
      refine ht.trans ?_
      rw [mul_one, mul_assoc, ← pow_mul, ← pow_mul, ← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
        (by have := w128276 n Ψ.totalDegree (m 1) (by omega) w547519; linarith))
        (abs_nonneg _)

theorem w937108 {K : Type} [CommRing K] (φ : Polynomial ℤ →+* K) (y : K)
    (P Q : Polynomial (Polynomial ℤ)) (hP0 : P.natDegree ≠ 0) (hP : P.eval₂ φ y = 0)
    (hQ : Q.eval₂ φ y = 0) : φ (P.resultant Q) = 0 := by
  obtain ⟨p, q, -, -, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
    (m := P.natDegree) (n := Q.natDegree) P Q le_rfl le_rfl (Or.inl hP0)
  have := congrArg (Polynomial.eval₂ φ y) hpq
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, hP, hQ, zero_mul, add_zero,
    Polynomial.eval₂_C] at this
  exact this.symm

theorem w084394 (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ)
    {κ : Type} [Field κ] (s : Fin 4 → κ) (b x₀ y₀ : κ)
    (h : w439130.w559789.Field.Frame n Ψ c s b x₀ y₀) (x y : ℂ)
    (hΨ : MvPolynomial.aeval ![x, y] Ψ = 0)
    (hc : MvPolynomial.aeval ![x, y] (pderiv 1 Ψ) = 0 ∨ ∃ i, v957874 c 1 x y i = 0) :
    Polynomial.aeval x (w198312 Ψ c) = 0 := by
  obtain ⟨hD1, -, w795580, -, -⟩ := w399844 n Ψ c s b x₀ y₀ h
  unfold w198312
  rw [map_mul]
  rcases hc with hc | ⟨i, hi⟩
  · have e1 := (w173964 _ Ψ x y).1
    have e2 := (w173964 _ (pderiv 1 Ψ) x y).1
    rw [(w173964 _ Ψ x y).2] at e2
    have h1 := w937108 (Polynomial.eval₂RingHom (Int.castRingHom (ℂ)) x) y
      (w691968 Ψ) (Polynomial.derivative (w691968 Ψ)) (by rw [w795580]; omega) (by rw [← e1]; exact hΨ)
      (by rw [← e2]; exact hc)
    have h2 : Polynomial.aeval x (w913682 Ψ) = 0 := by
      have e : algebraMap ℤ (ℂ) = Int.castRingHom _ := RingHom.ext_int _ _
      rw [Polynomial.aeval_def, e]; exact h1
    rw [h2, zero_mul]
  · rw [map_prod, Finset.prod_eq_zero (Finset.mem_univ i) (w964943 Ψ c i x y hΨ hi), mul_zero]

theorem w309704 (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) {κ : Type} [Field κ]
    (s : Fin 4 → κ) (b x₀ y₀ : κ) (h : w439130.w559789.Field.Frame n Ψ c s b x₀ y₀) :
    (w198312 Ψ c).natDegree ≤ 2 * n ^ 2 + 4 * n ∧ v596482 (w198312 Ψ c) ≤ 2 ^ (10 * n ^ 2 + 10 * n) := by
  obtain ⟨hd, hl⟩ := w961178 n Ψ c s b x₀ y₀ h
  have hk := fun i => w701467 n Ψ c s b x₀ y₀ h i
  have m := fun p q => (w964272 p q).2.1
  unfold w198312
  rw [Fin.prod_univ_four]
  constructor
  · have e0 := Polynomial.natDegree_mul_le (p := w913682 Ψ)
      (q := w671616 Ψ c 0 * w671616 Ψ c 1 * w671616 Ψ c 2 * w671616 Ψ c 3)
    have e1 := Polynomial.natDegree_mul_le
      (p := w671616 Ψ c 0 * w671616 Ψ c 1 * w671616 Ψ c 2) (q := w671616 Ψ c 3)
    have e2 := Polynomial.natDegree_mul_le
      (p := w671616 Ψ c 0 * w671616 Ψ c 1) (q := w671616 Ψ c 2)
    have w694113 := Polynomial.natDegree_mul_le (p := w671616 Ψ c 0) (q := w671616 Ψ c 1)
    have := (hk 0).1; have := (hk 1).1; have := (hk 2).1; have := (hk 3).1
    omega
  · have w340815 := (m _ _).trans (mul_le_mul (hk 0).2 (hk 1).2 (w271042 _) (by positivity))
    have w217433 := (m _ _).trans (mul_le_mul w340815 (hk 2).2 (w271042 _) (by positivity))
    have w738103 := (m _ _).trans (mul_le_mul w217433 (hk 3).2 (w271042 _) (by positivity))
    refine ((m _ _).trans (mul_le_mul hl w738103 (w271042 _) (by positivity))).trans (le_of_eq ?_)
    simp only [← pow_add]
    ring_nf

end w321270
theorem w321270 : v782116 := by
  intro F _ _ n Ψ c s b x₀ y₀ h
  obtain ⟨hD1, w547519, -, -, -⟩ := w321270.w399844 n Ψ c s b x₀ y₀ h
  have w152520 : w321270.w198312 Ψ c ≠ 0 := by
    unfold w321270.w198312
    refine mul_ne_zero (w321270.w066617 n Ψ c s b x₀ y₀ h) ?_
    exact Finset.prod_ne_zero_iff.mpr fun i _ => w321270.w115953 n Ψ c s b x₀ y₀ h i
  obtain ⟨w795580, w239942⟩ := w321270.w309704 n Ψ c s b x₀ y₀ h
  obtain ⟨f, hsep, hdvd, w432456⟩ := w321270.w766581 _ w152520
  have w547617 : f.natDegree ≤ 2 * n ^ 2 + 4 * n :=
    (Polynomial.natDegree_le_of_dvd hdvd w152520).trans w795580
  have hn : 1 ≤ n := hD1.trans w547519
  refine ⟨f, ⟨hsep, ?_, ?_⟩, ?_⟩
  · nlinarith
  · intro i
    have h1 := w321270.w753180 f _ hdvd w152520 i
    have h2 : (2 : ℤ) ^ f.natDegree ≤ 2 ^ (2 * n ^ 2 + 4 * n) :=
      pow_le_pow_right₀ (by norm_num) w547617
    calc |f.coeff i| ≤ 2 ^ f.natDegree * w321270.v596482 (w321270.w198312 Ψ c) := h1
      _ ≤ 2 ^ (2 * n ^ 2 + 4 * n) * 2 ^ (10 * n ^ 2 + 10 * n) :=
        mul_le_mul h2 w239942 (w321270.w271042 _) (by positivity)
      _ = 2 ^ (12 * n ^ 2 + 14 * n) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ ((5 * n + 5) ^ 2) := pow_le_pow_right₀ (by norm_num) (by nlinarith)
      _ = ((w123713 n : ℕ) : ℤ) := by simp [w123713]
  · intro x y hΨ hc
    have e : algebraMap ℤ ℂ = Int.castRingHom ℂ := RingHom.ext_int _ _
    have w795795 : MvPolynomial.aeval ![x, y] Ψ = 0 := by
      rw [MvPolynomial.aeval_def, e, ← MvPolynomial.eval_map]; exact hΨ
    have hc' : MvPolynomial.aeval ![x, y] (pderiv 1 Ψ) = 0 ∨ ∃ i, v957874 c 1 x y i = 0 := by
      rcases hc with hc | hc
      · left
        rw [MvPolynomial.aeval_def, e, ← MvPolynomial.eval_map, ← MvPolynomial.pderiv_map]
        exact hc
      · exact Or.inr hc
    exact w432456 x (w321270.w084394 n Ψ c s b x₀ y₀ h x y w795795 hc')

end w439130.w559789.Field
