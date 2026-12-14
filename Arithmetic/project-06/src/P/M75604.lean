import P.M36312

noncomputable section
namespace w439130.w906888.w884832
open NumberField Module MvPolynomial

section Norm
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

def w790884 (r k : ℕ) : Finset (Fin r →₀ ℕ) :=
  Finset.univ.image fun f : Fin r → Fin (k + 1) => Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)

lemma w069951 {k : ℕ} {μ : Fin r →₀ ℕ} (h : ∀ i, μ i ≤ k) : μ ∈ w790884 r k := by
  refine Finset.mem_image.2 ⟨fun i => ⟨μ i, Nat.lt_succ_of_le (h i)⟩, Finset.mem_univ _, ?_⟩
  ext i
  simp

lemma w753597 (k : ℕ) : (w790884 r k).card ≤ (k + 1) ^ r := by
  refine Finset.card_image_le.trans ?_
  simp [Finset.card_univ]

lemma v552272 (μ : Fin r →₀ ℕ) : μ.degree = ∑ i, μ i := by
  rw [Finsupp.degree_apply]
  exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simpa using hi)

private lemma w377929 : house (0 : F) = 0 := by simp [house]

private lemma w621075 : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1

private lemma w822197 (ℓ : ℝ) {η : MvPolynomial (Fin r) F} {S : Finset (Fin r →₀ ℕ)}
    (h : η.support ⊆ S) :
    w683979 ℓ η = ∑ μ ∈ S, house (η.coeff μ) * Real.exp (ℓ * μ.degree) := by
  unfold w683979
  refine Finset.sum_subset h (fun μ _ hμ => ?_)
  rw [notMem_support_iff.mp hμ, w377929, zero_mul]

lemma w339589 (ℓ : ℝ) (η : MvPolynomial (Fin r) F) : 0 ≤ w683979 ℓ η :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le

lemma w657677 (ℓ : ℝ) (η : MvPolynomial (Fin r) F) (μ : Fin r →₀ ℕ) :
    house (η.coeff μ) * Real.exp (ℓ * μ.degree) ≤ w683979 ℓ η := by
  by_cases hμ : μ ∈ η.support
  · exact Finset.single_le_sum (f := fun μ => house (η.coeff μ) * Real.exp (ℓ * μ.degree))
      (fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le) hμ
  · rw [notMem_support_iff.mp hμ, w377929, zero_mul]
    exact w339589 ℓ η

lemma w485813 (ℓ : ℝ) (η η' : MvPolynomial (Fin r) F) :
    w683979 ℓ (η + η') ≤ w683979 ℓ η + w683979 ℓ η' := by
  classical
  rw [w822197 ℓ (support_add (p := η) (q := η')),
    w822197 ℓ (Finset.subset_union_left (s₁ := η.support) (s₂ := η'.support)),
    w822197 ℓ (Finset.subset_union_right (s₁ := η.support) (s₂ := η'.support)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ => ?_
  rw [show (η + η').coeff μ = η.coeff μ + η'.coeff μ from by simp, ← add_mul]
  exact mul_le_mul_of_nonneg_right (house_add_le _ _) (Real.exp_pos _).le

lemma w797481 (ℓ : ℝ) (η : MvPolynomial (Fin r) F) : w683979 ℓ (-η) = w683979 ℓ η := by
  unfold w683979
  rw [support_neg]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [coeff_neg]
  congr 1
  simp [house]

lemma w344605 (ℓ : ℝ) (η η' : MvPolynomial (Fin r) F) :
    w683979 ℓ (η - η') ≤ w683979 ℓ η + w683979 ℓ η' := by
  rw [sub_eq_add_neg, ← w797481 ℓ η']
  exact w485813 ℓ η (-η')

private lemma w442679 (ℓ : ℝ) : w683979 ℓ (0 : MvPolynomial (Fin r) F) = 0 := by
  simp [w683979]

lemma w989170 (ℓ : ℝ) {ι : Type} (S : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    w683979 ℓ (∑ i ∈ S, f i) ≤ ∑ i ∈ S, w683979 ℓ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [w442679]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (w485813 ℓ _ _).trans (add_le_add le_rfl ih)

lemma w592446 (ℓ : ℝ) (μ : Fin r →₀ ℕ) (x : F) :
    w683979 ℓ (monomial μ x) ≤ house x * Real.exp (ℓ * μ.degree) := by
  classical
  rw [w822197 ℓ (support_monomial_subset (s := μ) (a := x)), Finset.sum_singleton,
    coeff_monomial, ite_eq_left_iff.mpr (fun h => absurd rfl h)]

lemma w761322 (ℓ : ℝ) (x : F) : w683979 ℓ (C x : MvPolynomial (Fin r) F) ≤ house x := by
  rw [C_apply]
  refine (w592446 ℓ 0 x).trans ?_
  simp

lemma w189084 (ℓ : ℝ) : w683979 ℓ (1 : MvPolynomial (Fin r) F) ≤ 1 := by
  have := w761322 (r := r) ℓ (1 : F)
  rw [w621075] at this
  simpa using this

lemma w032018 (ℓ : ℝ) (i : Fin r) : w683979 ℓ (X i : MvPolynomial (Fin r) F) ≤ Real.exp ℓ := by
  have := w592446 (r := r) ℓ (Finsupp.single i 1) (1 : F)
  rw [w621075, one_mul] at this
  simpa [X, Finsupp.degree_single] using this

lemma w072026 (ℓ : ℝ) (η η' : MvPolynomial (Fin r) F) :
    w683979 ℓ (η * η') ≤ w683979 ℓ η * w683979 ℓ η' := by
  classical
  have h : η * η' = ∑ a ∈ η.support, ∑ b ∈ η'.support, monomial (a + b) (η.coeff a * η'.coeff b)
      := by
    conv_lhs => rw [as_sum η, as_sum η']
    rw [Finset.sum_mul_sum]
    simp [monomial_mul_monomial]
  rw [h]
  refine (w989170 ℓ _ _).trans ?_
  unfold w683979
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (w989170 ℓ _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  refine (w592446 ℓ _ _).trans ?_
  rw [map_add, Nat.cast_add, mul_add, Real.exp_add]
  have h1 := house_mul_le (η.coeff a) (η'.coeff b)
  have h2 := Real.exp_pos (ℓ * a.degree)
  have h3 := Real.exp_pos (ℓ * b.degree)
  calc house (η.coeff a * η'.coeff b) * (Real.exp (ℓ * a.degree) * Real.exp (ℓ * b.degree))
      ≤ house (η.coeff a) * house (η'.coeff b) * (Real.exp (ℓ * a.degree) * Real.exp (ℓ *
          b.degree)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by ring

lemma w986550 (ℓ : ℝ) (η : MvPolynomial (Fin r) F) (k : ℕ) :
    w683979 ℓ (η ^ k) ≤ w683979 ℓ η ^ k := by
  induction k with
  | zero => simpa using w189084 (F := F) (r := r) ℓ
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (w072026 ℓ _ _).trans
      (mul_le_mul_of_nonneg_right ih (w339589 ℓ η))

lemma w194356 (ℓ : ℝ) (x : F) (η : MvPolynomial (Fin r) F) :
    w683979 ℓ (C x * η) ≤ house x * w683979 ℓ η :=
  (w072026 ℓ _ _).trans (mul_le_mul_of_nonneg_right (w761322 ℓ x) (w339589 ℓ η))

lemma w787824 (ℓ : ℝ) (k : ℕ) (P : MvPolynomial (Fin r) ℤ) (B : ℝ) (hP : w465618 ℓ k P
    B) :
    w683979 ℓ (map (Int.castRingHom F) P) ≤ (k + 1) ^ r * B := by
  classical
  have hB : 0 ≤ B := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (hP.2 0)
  have hsub : (map (Int.castRingHom F) P).support ⊆ w790884 r k := by
    intro μ hμ
    have hμ' : μ ∈ P.support := support_map_subset _ _ hμ
    exact w069951 fun i => (monomial_le_degreeOf i hμ').trans (hP.1 i)
  rw [w822197 ℓ hsub]
  calc ∑ μ ∈ w790884 r k, house ((map (Int.castRingHom F) P).coeff μ) * Real.exp (ℓ * μ.degree)
      ≤ ∑ _μ ∈ w790884 r k, B := Finset.sum_le_sum fun μ _ => by
        rw [coeff_map, eq_intCast, house_intCast]
        simpa [Int.cast_abs] using hP.2 μ
    _ = (w790884 r k).card * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (k + 1) ^ r * B := by
        refine mul_le_mul_of_nonneg_right ?_ hB
        exact_mod_cast w753597 k

lemma w018285 (ℓ : ℝ) {ι : Type} (S : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    w683979 ℓ (∏ i ∈ S, f i) ≤ ∏ i ∈ S, w683979 ℓ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using w189084 (F := F) (r := r) ℓ
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (w072026 ℓ _ _).trans
      (mul_le_mul_of_nonneg_left ih (w339589 ℓ _))

lemma w876156 (ℓ : ℝ) (R : MvPolynomial (Fin r) F) (g : Fin r → MvPolynomial (Fin r) F) :
    w683979 ℓ (aeval g R) ≤ ∑ ν ∈ R.support, house (R.coeff ν) * ∏ i, w683979 ℓ (g i) ^ ν i := by
  classical
  conv_lhs => rw [as_sum R]
  rw [map_sum]
  refine (w989170 ℓ _ _).trans (Finset.sum_le_sum fun ν _ => ?_)
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  refine (w194356 ℓ _ _).trans (mul_le_mul_of_nonneg_left ?_ (house_nonneg _))
  refine (w018285 ℓ _ _).trans (Finset.prod_le_prod₀ (fun i _ => w339589 ℓ _)
    (fun i _ => w986550 ℓ _ _))
end Norm

section w090445
variable {R : Type} [CommRing R] {r : ℕ}

def w407882 (m : ℕ) (x : R) : R :=
  ∑ k ∈ Finset.Ico m (2 * m), x ^ k * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : R)

private lemma w333001 (μ : Fin r →₀ ℕ) : (0 : MvPolynomial (Fin r) R).coeff μ = 0 := by
    simp

private lemma w604957 (μ : Fin r →₀ ℕ) (f g : MvPolynomial (Fin r) R) :
    (f + g).coeff μ = f.coeff μ + g.coeff μ := by simp

lemma w048596 {S : Type} [CommRing S] (φ : R →+* S) (m : ℕ) (x : R) :
    φ (w407882 m x) = w407882 m (φ x) := by
  simp [w407882, map_sum, map_mul, map_pow, map_sub, map_one, map_natCast]

lemma w632760 {a b : ℕ} {f g : MvPolynomial (Fin r) R} (hf : w923389 a f 0) (hg : w923389 b g
    0) :
    w923389 (a + b) (f * g) 0 := by
  classical
  intro μ hμ
  rw [coeff_mul, w333001]
  apply Finset.sum_eq_zero
  intro x hx
  have hx' : x.1 + x.2 = μ := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have hd : x.1.degree + x.2.degree = μ.degree := by rw [← hx', map_add]
  by_cases h1 : x.1.degree < a
  · rw [hf x.1 h1, w333001, zero_mul]
  · have h2 : x.2.degree < b := by omega
    rw [hg x.2 h2, w333001,         mul_zero]

private lemma w089153 {a : ℕ} {f : MvPolynomial (Fin r) R} (hf : w923389 a f 0)
    (g : MvPolynomial (Fin r) R) : w923389 a (f * g) 0 := by
  have h0 : w923389 0 g 0 := fun μ hμ => absurd hμ (Nat.not_lt_zero _)
  simpa using w632760 hf h0

private lemma w397845 {a : ℕ} {ι : Type} (S : Finset ι) (f : ι → MvPolynomial (Fin r) R)
    (hf : ∀ i ∈ S, w923389 a (f i) 0) : w923389 a (∑ i ∈ S, f i) 0 := by
  intro μ hμ
  rw [coeff_sum, w333001]
  exact Finset.sum_eq_zero fun i hi => by rw [hf i hi μ hμ, w333001]

lemma w551948 {f : MvPolynomial (Fin r) R} (hf : constantCoeff f = 0) (k : ℕ) : w923389 k (f
    ^ k) 0 := by
  have h1 : w923389 1 f 0 := by
    intro μ hμ
    have : μ.degree = 0 := by omega
    rw [(Finsupp.degree_eq_zero_iff μ).mp this, ← constantCoeff_eq, hf, w333001]
  induction k with
  | zero => exact fun μ hμ => absurd hμ (Nat.not_lt_zero _)
  | succ k ih => rw [pow_succ]; exact w632760 ih h1

lemma w108793 (m : ℕ) {x : MvPolynomial (Fin r) R} (hx : constantCoeff x = 0)
    (g : MvPolynomial (Fin r) R) : w923389 m (w407882 m x * g) 0 := by
  rw [w407882, Finset.sum_mul]
  apply w397845
  intro k hk
  have w062960 : m ≤ k := (Finset.mem_Ico.mp hk).1
  have w462571 : x ^ k = x ^ m * x ^ (k - m) := by rw [← pow_add, Nat.add_sub_cancel' w062960]
  rw [w462571]
  have : x ^ m * x ^ (k - m) * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial
      (Fin r) R) * g =
      x ^ m * (x ^ (k - m) * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial (Fin
          r) R) * g) := by
    ring
  rw [this]
  exact w089153 (w551948 hx m) _

lemma w712395 (m : ℕ) (hm : 1 ≤ m) {x : MvPolynomial (Fin r) R} (hx :
    constantCoeff x = 1)
    (g : MvPolynomial (Fin r) R) : w923389 m (w407882 m x * g) g := by
  have hsplit : (1 : MvPolynomial (Fin r) R) = ∑ k ∈ Finset.range m,
      x ^ k * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial (Fin r) R) +
      w407882 m x := by
    have h := add_pow x (1 - x) (2 * m - 1)
    rw [add_sub_cancel, one_pow, Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)] at h
    rw [w407882, Finset.sum_range_add_sum_Ico
      (fun k => x ^ k * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial (Fin r) R))
      (by omega : m ≤ 2 * m)]
    exact h
  have hy : constantCoeff (1 - x) = 0 := by rw [map_sub, map_one, hx, sub_self]
  have w800715 : w923389 m ((∑ k ∈ Finset.range m,
      x ^ k * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial (Fin r) R)) * g) 0
          := by
    rw [Finset.sum_mul]
    apply w397845
    intro k hk
    have hk' : k < m := Finset.mem_range.mp hk
    have w462571 : (1 - x) ^ (2 * m - 1 - k) = (1 - x) ^ m * (1 - x) ^ (2 * m - 1 - k - m) := by
      rw [← pow_add]; congr 1; omega
    rw [w462571]
    have : x ^ k * ((1 - x) ^ m * (1 - x) ^ (2 * m - 1 - k - m)) *
        ((2 * m - 1).choose k : MvPolynomial (Fin r) R) * g = (1 - x) ^ m * (x ^ k *
        (1 - x) ^ (2 * m - 1 - k - m) * ((2 * m - 1).choose k : MvPolynomial (Fin r) R) * g) := by
            ring
    rw [this]
    exact w089153 (w551948 hy m) _
  intro μ hμ
  have h := w800715 μ hμ
  have hg : g = (∑ k ∈ Finset.range m,
      x ^ k * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial (Fin r) R)) * g +
      w407882 m x * g := by
    rw [← add_mul, ← hsplit, one_mul]
  conv_rhs => rw [hg]
  rw [w604957, h, w333001, zero_add]

lemma w965808 (p : Fin r → R) (f : MvPolynomial (Fin r) R) :
    constantCoeff (aeval (fun i => C (p i) + X i) f) = eval p f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, map_mul, hf, aeval_X, eval_X, map_add, constantCoeff_C, constantCoeff_X,
        add_zero]

lemma w313498 (m : ℕ) {x : MvPolynomial (Fin r) R} (i : Fin r) (hx : x.degreeOf
    i ≤ 1) :
    (w407882 m x).degreeOf i ≤ 2 * m - 1 := by
  classical
  have hsub : (1 - x).degreeOf i ≤ 1 := by
    refine (degreeOf_sub_le i 1 x).trans ?_
    rw [← C_1, degreeOf_C]
    omega
  rw [w407882, degreeOf_le_iff]
  intro μ hμ
  obtain ⟨k, hk, w882351⟩ := Finset.mem_biUnion.mp (support_sum hμ)
  have w053627 : k < 2 * m := (Finset.mem_Ico.mp hk).2
  have w220495 : (x ^ k * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial (Fin r)
      R)).degreeOf i
      ≤ 2 * m - 1 := by
    refine (degreeOf_mul_le _ _ _).trans ?_
    rw [← map_natCast C, degreeOf_C, add_zero]
    refine (degreeOf_mul_le _ _ _).trans ?_
    have h1 := (degreeOf_pow_le i x k).trans (Nat.mul_le_mul_left k hx)
    have h2 := (degreeOf_pow_le i (1 - x) (2 * m - 1 - k)).trans (Nat.mul_le_mul_left _ hsub)
    omega
  exact (monomial_le_degreeOf i w882351).trans w220495
end w090445

section Trace
variable {F : Type} [Field F] [NumberField F]

private lemma w264333 (φ : F →+* ℂ) (x : F) : ‖φ x‖ ≤ house x := by
  rw [house_eq_sup']
  have := Finset.le_sup' (f := fun φ : F →+* ℂ => ‖φ x‖₊) (Finset.mem_univ φ)
  exact_mod_cast this

lemma w637302 (x : F) : |((Algebra.trace ℚ F x : ℚ) : ℝ)| ≤ finrank ℚ F * house x := by
  have h := trace_eq_sum_embeddings (K := ℚ) (L := F) (E := ℂ) (x := x)
  have h1 : |((Algebra.trace ℚ F x : ℚ) : ℝ)| = ‖((Algebra.trace ℚ F x : ℚ) : ℂ)‖ := by
    rw [Complex.norm_ratCast]
  rw [h1, show ((Algebra.trace ℚ F x : ℚ) : ℂ) = algebraMap ℚ ℂ (Algebra.trace ℚ F x) from rfl, h]
  calc ‖∑ σ : F →ₐ[ℚ] ℂ, σ x‖ ≤ ∑ σ : F →ₐ[ℚ] ℂ, ‖σ x‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : F →ₐ[ℚ] ℂ, house x := by
        gcongr with σ
        exact w264333 σ.toRingHom x
    _ = finrank ℚ F * house x := by
        rw [Finset.sum_const, Finset.card_univ, AlgHom.card ℚ F ℂ, nsmul_eq_mul]

lemma w268413 (q : ℚ) : house (q : F) ≤ |(q : ℝ)| := by
  rw [house_eq_sup']
  have : (Finset.univ.sup' Finset.univ_nonempty fun φ : F →+* ℂ => ‖φ (q : F)‖₊) ≤ ‖(q : ℂ)‖₊ := by
    apply Finset.sup'_le
    intro φ _
    rw [map_ratCast]
  have h2 : ((‖(q : ℂ)‖₊ : NNReal) : ℝ) = |(q : ℝ)| := by
    rw [coe_nnnorm, Complex.norm_ratCast]
  rw [← h2]
  exact_mod_cast this

lemma w862082 (x : F) : ((Algebra.trace ℚ F x : ℚ) : ℂ) = ∑ σ : F →ₐ[ℚ] ℂ, σ x := by
  rw [← trace_eq_sum_embeddings (K := ℚ) (L := F) (E := ℂ)]
  rfl

open Classical in
lemma w123767 (b b' : Fin (finrank ℚ F) → F)
    (h : ∀ i j, Algebra.trace ℚ F (b' i * b j) = if i = j then 1 else 0) (σ τ : F →ₐ[ℚ] ℂ) :
    ∑ i, τ (b' i) * σ (b i) = if τ = σ then 1 else 0 := by
  let M : Matrix (Fin (finrank ℚ F)) (F →ₐ[ℚ] ℂ) ℂ := Matrix.of fun i σ => σ (b' i)
  let N : Matrix (F →ₐ[ℚ] ℂ) (Fin (finrank ℚ F)) ℂ := Matrix.of fun σ j => σ (b j)
  have hMN : M * N = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [M, N, Matrix.of_apply]
    have := w862082 (F := F) (b' i * b j)
    simp only [map_mul] at this
    rw [← this, h i j]
    split_ifs <;> simp
  have e : Fin (finrank ℚ F) ≃ (F →ₐ[ℚ] ℂ) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, AlgHom.card ℚ F ℂ])
  have hNM : N * M = 1 := (Matrix.mul_eq_one_comm_of_equiv e).1 hMN
  have := congrFun (congrFun hNM σ) τ
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  simp only [M, N, Matrix.of_apply] at this
  rw [show (∑ i, τ (b' i) * σ (b i)) = ∑ i, σ (b i) * τ (b' i) from
    Finset.sum_congr rfl fun i _ => mul_comm _ _, this]
  by_cases hστ : σ = τ
  · subst hστ; simp
  · simp [hστ, Ne.symm hστ]

lemma w530929 : 0 ≤ w836812 F := by
  unfold w836812
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Real.log_nonneg
  have h := NumberField.discr_ne_zero F
  have : (1 : ℤ) ≤ |discr F| := Int.one_le_abs h
  have : (1 : ℝ) ≤ ((|discr F| : ℤ) : ℝ) := by exact_mod_cast this
  simpa [Int.cast_abs] using this

lemma w209647 : 0 ≤ w740804 F := by
  unfold w740804 w640820
  have h0 := w530929 (F := F)
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have he : 1 ≤ Real.exp (w836812 F) := Real.one_le_exp h0
  have : (1 : ℝ) ≤ 3 * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (w836812 F)) := by
    have : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    nlinarith
  have := Real.log_nonneg this
  linarith

lemma w478076 : 0 ≤ Real.log (w423536 F) := by
  unfold w423536
  rw [Real.log_exp]
  positivity

lemma w155573 : 2 ≤ v436608 F := by
  unfold v436608; omega

lemma w823004 : (finrank ℚ F : ℝ) ≤ Real.exp (v436608 F) := by
  have h1 : finrank ℚ F ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := Nat.le_pow_clog (by norm_num) _
  have h2 : 2 ^ Nat.clog 2 (finrank ℚ F) ≤ 2 ^ v436608 F :=
    Nat.pow_le_pow_right (by norm_num) (by unfold v436608; omega)
  have h3 : (finrank ℚ F : ℝ) ≤ (2 : ℝ) ^ v436608 F := by exact_mod_cast h1.trans h2
  have h4 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  calc (finrank ℚ F : ℝ) ≤ (2 : ℝ) ^ v436608 F := h3
    _ ≤ Real.exp 1 ^ v436608 F := pow_le_pow_left₀ (by norm_num) h4 _
    _ = Real.exp (v436608 F) := by rw [← Real.exp_nat_mul, mul_one]
end Trace

end w439130.w906888.w884832
