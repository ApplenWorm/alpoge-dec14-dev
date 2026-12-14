module
public import P.M59607

@[expose] public section

namespace w387988

open Polynomial Finset

section Weight

variable {R : Type*} [Semiring R] (ν : R → ℝ)

private noncomputable def w462071 (p : R[X]) : ℝ :=
  ∑ i ∈ p.support, ν (p.coeff i)

variable {ν}

private theorem w608896 (hν : ν 0 = 0) {p : R[X]} {s : Finset ℕ}
    (hs : p.support ⊆ s) : w462071 ν p = ∑ i ∈ s, ν (p.coeff i) :=
  Finset.sum_subset hs fun i _ hi => by rw [notMem_support_iff.mp hi, hν]

private theorem w933347 (hν : ν 0 = 0) (hpos : ∀ a, 0 ≤ ν a) (p : R[X])
    (s : Finset ℕ) : ∑ i ∈ s, ν (p.coeff i) ≤ w462071 ν p := by
  rw [w608896 hν (subset_union_right (s₁ := s))]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left fun _ _ _ => hpos _

private theorem w993917 (hpos : ∀ a, 0 ≤ ν a) (p : R[X]) : 0 ≤ w462071 ν p :=
  sum_nonneg fun _ _ => hpos _

private theorem w908134 : w462071 ν (0 : R[X]) = 0 := by
  simp [w462071]

private theorem w576737 (hν : ν 0 = 0) (n : ℕ) (c : R) :
    w462071 ν (monomial n c) = ν c := by
  rw [w608896 hν (support_monomial_subset n c), sum_singleton, coeff_monomial_same]

private theorem w933722 (hν : ν 0 = 0) (w081924 : ∀ a b, ν (a + b) ≤ ν a + ν b)
    (p q : R[X]) : w462071 ν (p + q) ≤ w462071 ν p + w462071 ν q := by
  rw [w608896 hν support_add,
    w608896 hν (subset_union_left (s₂ := q.support)),
    w608896 hν (subset_union_right (s₁ := p.support)), ← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [coeff_add]; exact w081924 _ _

private theorem w810477 (hν : ν 0 = 0) (w081924 : ∀ a b, ν (a + b) ≤ ν a + ν b)
    {ι : Type*} (s : Finset ι) (f : ι → R[X]) :
    w462071 ν (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w462071 ν (f i) :=
  Finset.le_sum_of_subadditive (w462071 ν) w908134.le (w933722 hν w081924) s f

private theorem w235520 (hν : ν 0 = 0) (w081924 : ∀ a b, ν (a + b) ≤ ν a + ν b)
    (hmul : ∀ a b, ν (a * b) ≤ ν a * ν b) (p q : R[X]) :
    w462071 ν (p * q) ≤ w462071 ν p * w462071 ν q := by
  have hpq : w462071 ν p * w462071 ν q =
      ∑ i ∈ p.support, ∑ j ∈ q.support, ν (p.coeff i) * ν (q.coeff j) := by
    simp only [w462071]; exact sum_mul_sum _ _ _ _
  rw [mul_eq_sum_sum, hpq]
  refine (w810477 hν w081924 _ _).trans (sum_le_sum fun i _ => ?_)
  rw [Polynomial.sum_def]
  refine (w810477 hν w081924 _ _).trans (sum_le_sum fun j _ => ?_)
  rw [w576737 hν]
  exact hmul _ _

end Weight

section w102442

private noncomputable def w695644 (z : ℤ) : ℝ := |(z : ℝ)|

private noncomputable def w701421 (p : ℤ[X]) : ℝ := w462071 w695644 p

private theorem w254806 : w695644 0 = 0 := by simp [w695644]

private theorem w935920 (a b : ℤ) : w695644 (a + b) ≤ w695644 a + w695644 b := by
  simp only [w695644, Int.cast_add]; exact abs_add_le _ _

private theorem w014582 (a b : ℤ) : w695644 (a * b) ≤ w695644 a * w695644 b := by
  simp [w695644, abs_mul]

private theorem w034395 (a : ℤ) : 0 ≤ w695644 a := abs_nonneg _

private theorem w764160 : w701421 0 = 0 := w908134

private theorem w575724 (p : ℤ[X]) : 0 ≤ w701421 p :=
  w993917 w034395 p

private theorem w922379 (p q : ℤ[X]) : w701421 (p + q) ≤ w701421 p + w701421 q :=
  w933722 w254806 w935920 p q

private theorem w672832 (p q : ℤ[X]) : w701421 (p * q) ≤ w701421 p * w701421 q :=
  w235520 w254806 w935920 w014582 p q

private theorem w302114 (n : ℕ) (c : ℤ) : w701421 (monomial n c) = |(c : ℝ)| :=
  w576737 w254806 n c

private theorem w387591 : w701421 1 = 1 := by
  rw [← monomial_zero_one, w302114]; simp

private theorem w861406 (u : ℤˣ) (p : ℤ[X]) : w701421 (u • p) = w701421 p := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp [w701421, w462071, w695644]

private theorem w334316 {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) :
    w701421 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, w701421 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w387591]
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (w672832 _ _).trans (mul_le_mul_of_nonneg_left ih (w575724 _))

private theorem w469786 {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ[X]) :
    w701421 M.det ≤ ∏ j, ∑ i, w701421 (M i j) := by
  rw [Matrix.det_apply, Finset.prod_univ_sum, Fintype.piFinset_univ]
  calc w701421 (∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • ∏ i, M (σ i) i)
      ≤ ∑ σ : Equiv.Perm (Fin k), w701421 (Equiv.Perm.sign σ • ∏ i, M (σ i) i) :=
        Finset.le_sum_of_subadditive _ w764160.le w922379 _ _
    _ ≤ ∑ σ : Equiv.Perm (Fin k), ∏ i, w701421 (M (σ i) i) :=
        sum_le_sum fun σ _ => by rw [w861406]; exact w334316 _ _
    _ = ∑ g ∈ univ.image (fun σ : Equiv.Perm (Fin k) => (σ : Fin k → Fin k)),
          ∏ i, w701421 (M (g i) i) := by
        rw [sum_image fun σ _ τ _ h => Equiv.coe_fn_injective h]
    _ ≤ ∑ g : Fin k → Fin k, ∏ i, w701421 (M (g i) i) :=
        sum_le_univ_sum_of_nonneg fun g => prod_nonneg fun i _ => w575724 _

private theorem w070854 (g : ℤ[X][X]) (c e k : ℕ) :
    ∑ i : Fin k, w701421 (if (i : ℕ) ∈ Set.Icc c (c + e) then g.coeff (i - c) else 0) ≤
      w462071 w701421 g := by
  classical
  simp only [apply_ite w701421, w764160]
  rw [← sum_filter, ← sum_image (f := fun t => w701421 (g.coeff t))
    (g := fun i : Fin k => (i : ℕ) - c)]
  · exact w933347 w764160 w575724 g _
  · intro x hx y hy hxy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Set.mem_Icc] at hx hy
    exact Fin.ext (by simp only at hxy; omega)

private theorem w403335 (f g : ℤ[X][X]) (m n : ℕ) (j : Fin (m + n)) :
    ∑ i, w701421 (sylvester f g m n i j) ≤ w462071 w701421 f + w462071 w701421 g := by
  have hf := w993917 w575724 f
  have hg := w993917 w575724 g
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    linarith [w070854 g j n (m + n)]
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    linarith [w070854 f j m (m + n)]

private theorem w529143 (f g : ℤ[X][X]) (m n : ℕ) :
    w701421 (resultant f g m n) ≤
      (w462071 w701421 f + w462071 w701421 g) ^ (m + n) := by
  refine (w469786 _).trans ?_
  calc ∏ j, ∑ i, w701421 (sylvester f g m n i j)
      ≤ ∏ _j : Fin (m + n), (w462071 w701421 f + w462071 w701421 g) :=
        Finset.prod_le_prod₀ (fun j _ => sum_nonneg fun i _ => w575724 _)
          fun j _ => w403335 f g m n j
    _ = _ := by simp

end w102442

section Resultant

private theorem w352131 {R : Type*} [CommRing R] [IsDomain R] (f g : R[X])
    (hdvd : ∀ q, g ∣ f * q → g ∣ q) (hg : g = 0 → f.natDegree = 0) (p q : R[X])
    (hp : p.degree < f.natDegree) (hq : q.degree < g.natDegree) (heq : f * q + g * p = 0) :
    p = 0 ∧ q = 0 := by
  have w190203 : q = 0 := by
    by_contra w713276
    obtain ⟨r, hr⟩ := hdvd q ⟨-p, by linear_combination heq⟩
    have hg0 : g ≠ 0 := by rintro rfl; simp [hr] at w713276
    have hr0 : r ≠ 0 := by rintro rfl; simp [hr] at w713276
    have h1 := (natDegree_lt_iff_degree_lt w713276).mpr hq
    rw [hr, natDegree_mul hg0 hr0] at h1
    omega
  refine ⟨?_, w190203⟩
  rw [w190203, mul_zero, zero_add] at heq
  rcases mul_eq_zero.mp heq with hg0 | hp0
  · by_contra w713276
    have h1 := (natDegree_lt_iff_degree_lt w713276).mpr hp
    rw [hg hg0] at h1
    omega
  · exact hp0

private theorem w153829 {R : Type*} [CommRing R] [IsDomain R] (f g : R[X])
    (hdvd : ∀ q, g ∣ f * q → g ∣ q) (hg : g = 0 → f.natDegree = 0) :
    resultant f g f.natDegree g.natDegree ≠ 0 := by
  classical
  intro h0
  obtain ⟨v, w573381, w975856⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  let F := sylvesterMap f g (le_refl f.natDegree) (le_refl g.natDegree)
  let b₁ := ((degreeLT.basis R f.natDegree).prod
    (degreeLT.basis R g.natDegree)).reindex finSumFinEquiv
  let b₂ := degreeLT.basis R (f.natDegree + g.natDegree)
  let x := b₁.equivFun.symm v
  have hxv : ⇑(b₁.repr x) = v := by
    rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  have w644548 : F x = 0 := by
    have h := LinearMap.toMatrix_mulVec_repr b₁ b₂ F x
    rw [toMatrix_sylvesterMap', hxv, w975856] at h
    apply b₂.repr.injective
    ext i
    simpa using (congrFun h i).symm
  have hx0 : x ≠ 0 := by
    intro h
    apply w573381
    rw [← hxv, h, map_zero]
    rfl
  have heq : f * (x.2 : R[X]) + g * (x.1 : R[X]) = 0 := by
    simpa [F] using congrArg Subtype.val w644548
  obtain ⟨hp0, w190203⟩ := w352131 f g hdvd hg _ _ (mem_degreeLT.mp x.1.2)
    (mem_degreeLT.mp x.2.2) heq
  exact hx0 (Prod.ext (Subtype.ext hp0) (Subtype.ext w190203))

end Resultant

section Bivariate

private noncomputable def w409596 (R : Type*) [CommRing R] :
    MvPolynomial (Fin 2) R →ₐ[R] R[X][X] :=
  MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X]

private noncomputable def w566136 : ℚ[X][X] →+* MvPolynomial (Fin 2) ℚ :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
    (MvPolynomial.X 1)

private theorem w652657 (A : MvPolynomial (Fin 2) ℚ) : w566136 (w409596 ℚ A) = A := by
  have h : w566136.comp (w409596 ℚ).toRingHom = RingHom.id _ :=
    MvPolynomial.ringHom_ext (fun r => by simp [w566136, w409596])
      (fun i => by fin_cases i <;> simp [w566136, w409596])
  exact congr($h A)

private theorem w394748 (p : ℚ[X][X]) : w409596 ℚ (w566136 p) = p := by
  have h1 : ((w409596 ℚ).toRingHom.comp w566136).comp Polynomial.C = Polynomial.C :=
    Polynomial.ringHom_ext (fun r => by simp [w566136, w409596]) (by simp [w566136, w409596])
  have h2 : (w409596 ℚ).toRingHom.comp w566136 = RingHom.id _ :=
    Polynomial.ringHom_ext' (by rw [h1]; rfl) (by simp [w566136, w409596])
  exact congr($h2 p)

private theorem w964887 (R : Type*) [CommRing R] (s : Fin 2 →₀ ℕ) (a : R) :
    w409596 R (MvPolynomial.monomial s a) = monomial (s 1) (monomial (s 0) a) := by
  rw [w409596, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp [← C_mul_X_pow_eq_monomial, C_mul, C_pow]
  ring

private theorem w601690 (R : Type*) [CommRing R] (A : MvPolynomial (Fin 2) R) :
    w409596 R A = ∑ s ∈ A.support, monomial (s 1) (monomial (s 0) (A.coeff s)) := by
  conv_lhs => rw [A.as_sum, map_sum]
  simp only [w964887]

private theorem w922106 (R : Type*) [CommRing R] (A : MvPolynomial (Fin 2) R) (D : ℕ)
    (hA : ∀ s ∈ A.support, s 1 ≤ D) : (w409596 R A).natDegree ≤ D := by
  rw [w601690]
  exact natDegree_sum_le_of_forall_le _ _ fun s hs => (natDegree_monomial_le _).trans (hA s hs)

private theorem w563378 (A : MvPolynomial (Fin 2) ℤ) :
    w462071 w701421 (w409596 ℤ A) ≤ ∑ s ∈ A.support, |((A.coeff s : ℤ) : ℝ)| := by
  rw [w601690]
  refine (w810477 w764160 w922379 _ _).trans (le_of_eq ?_)
  refine sum_congr rfl fun s _ => ?_
  rw [w576737 w764160, w302114]

private theorem w199575 (A : MvPolynomial (Fin 2) ℤ) :
    w409596 ℚ (MvPolynomial.map (Int.castRingHom ℚ) A) =
      (w409596 ℤ A).map (mapRingHom (Int.castRingHom ℚ)) := by
  have h : (w409596 ℚ).toRingHom.comp (MvPolynomial.map (Int.castRingHom ℚ)) =
      (mapRingHom (mapRingHom (Int.castRingHom ℚ))).comp (w409596 ℤ).toRingHom :=
    MvPolynomial.ringHom_ext (fun r => by simp [w409596])
      (fun i => by fin_cases i <;> simp [w409596])
  exact congr($h A)

private theorem w423861 {K : Type*} [Field K] [CharZero K] (x y : K)
    (A : MvPolynomial (Fin 2) ℚ) :
    (w409596 ℚ A).eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ K) x) y =
      MvPolynomial.aeval ![x, y] A := by
  have h : (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (algebraMap ℚ K) x) y).comp
      (w409596 ℚ).toRingHom = (MvPolynomial.aeval ![x, y]).toRingHom :=
    MvPolynomial.ringHom_ext (fun r => by simp [w409596])
      (fun i => by fin_cases i <;> simp [w409596])
  exact congr($h A)

private theorem w096469 {A B : MvPolynomial (Fin 2) ℚ} (h : IsRelPrime A B)
    {d : ℚ[X][X]} (hA : d ∣ w409596 ℚ A) (hB : d ∣ w409596 ℚ B) : IsUnit d := by
  have hu : IsUnit (w566136 d) :=
    h (by simpa [w652657] using map_dvd w566136 hA)
      (by simpa [w652657] using map_dvd w566136 hB)
  simpa [w394748] using hu.map (w409596 ℚ)

private theorem w719068 {A B : MvPolynomial (Fin 2) ℚ} (h : IsRelPrime A B)
    (q : ℚ[X][X]) (hq : w409596 ℚ B ∣ w409596 ℚ A * q) : w409596 ℚ B ∣ q := by
  have h1 : B ∣ A * w566136 q := by
    simpa [w652657] using map_dvd w566136 hq
  simpa [w394748] using map_dvd (w409596 ℚ) (h.symm.dvd_of_dvd_mul_left h1)

end Bivariate

section Main

private theorem w001194 {A : MvPolynomial (Fin 2) ℚ} {H : ℝ}
    (h : w558805 H A) :
    ∃ A' : MvPolynomial (Fin 2) ℤ, MvPolynomial.map (Int.castRingHom ℚ) A' = A ∧
      A'.support ⊆ A.support ∧ ∀ s, |((A'.coeff s : ℤ) : ℝ)| ≤ H := by
  classical
  choose z hz w787437 using h
  let A' : MvPolynomial (Fin 2) ℤ := ∑ s ∈ A.support, MvPolynomial.monomial s (z s)
  have hc : ∀ s, A'.coeff s = z s := by
    intro s
    simp only [A', MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs with hs
    · rfl
    · have h0 : A.coeff s = 0 := MvPolynomial.notMem_support_iff.mp hs
      rw [hz s] at h0
      exact_mod_cast h0.symm
  refine ⟨A', ?_, ?_, fun s => by rw [hc]; exact w787437 s⟩
  · ext s
    rw [MvPolynomial.coeff_map, hc, hz]
    simp
  · intro s hs
    rw [MvPolynomial.mem_support_iff] at hs ⊢
    rw [hc] at hs
    rw [hz]
    exact_mod_cast hs

private theorem w797177 {A : MvPolynomial (Fin 2) ℚ} {D : ℕ}
    (hA : ∀ i, A.degreeOf i ≤ D) : A.support.card ≤ (D + 1) ^ 2 := by
  have h := Finset.card_le_card_of_injOn (fun s : Fin 2 →₀ ℕ => (s 0, s 1))
    (t := range (D + 1) ×ˢ range (D + 1))
    (by
      intro s hs
      simp only [Finset.mem_coe, mem_product, mem_range] at hs ⊢
      exact ⟨Nat.lt_succ_of_le ((MvPolynomial.monomial_le_degreeOf 0 hs).trans (hA 0)),
        Nat.lt_succ_of_le ((MvPolynomial.monomial_le_degreeOf 1 hs).trans (hA 1))⟩)
    (by
      intro s _ t _ hst
      simp only [Prod.mk.injEq] at hst
      ext i
      fin_cases i
      · exact hst.1
      · exact hst.2)
  simpa [sq] using h

theorem w960127 : w821280 := by
  intro A B D H hH hAB hAD hBD w184933 w689696
  obtain ⟨A', hA', hAs, w539986⟩ := w001194 w184933
  obtain ⟨B', hB', hBs, hBc⟩ := w001194 w689696
  have hφ : Function.Injective (mapRingHom (Int.castRingHom ℚ)) :=
    Polynomial.map_injective _ Int.cast_injective
  have ha : w409596 ℚ A = (w409596 ℤ A').map (mapRingHom (Int.castRingHom ℚ)) := by
    rw [← hA', w199575]
  have hb : w409596 ℚ B = (w409596 ℤ B').map (mapRingHom (Int.castRingHom ℚ)) := by
    rw [← hB', w199575]
  have ham : (w409596 ℚ A).natDegree = (w409596 ℤ A').natDegree := by
    rw [ha, natDegree_map_eq_of_injective hφ]
  have w367314 : (w409596 ℚ B).natDegree = (w409596 ℤ B').natDegree := by
    rw [hb, natDegree_map_eq_of_injective hφ]
  have hres : resultant (w409596 ℚ A) (w409596 ℚ B) (w409596 ℤ A').natDegree
      (w409596 ℤ B').natDegree = mapRingHom (Int.castRingHom ℚ)
        (resultant (w409596 ℤ A') (w409596 ℤ B') (w409596 ℤ A').natDegree
          (w409596 ℤ B').natDegree) := by
    rw [ha, hb, resultant_map_map]
  have w246921 : (w409596 ℤ A').natDegree ≤ D := w922106 ℤ A' D
    fun s hs => (MvPolynomial.monomial_le_degreeOf 1 (hAs hs)).trans (hAD 1)
  have w303083 : (w409596 ℤ B').natDegree ≤ D := w922106 ℤ B' D
    fun s hs => (MvPolynomial.monomial_le_degreeOf 1 (hBs hs)).trans (hBD 1)
  have w152520 : 0 ≤ H := by linarith
  have w056385 : w462071 w701421 (w409596 ℤ A') ≤ ((D : ℝ) + 1) ^ 2 * H := by
    refine (w563378 A').trans ?_
    refine (Finset.sum_le_card_nsmul _ _ H fun s _ => w539986 s).trans ?_
    rw [nsmul_eq_mul]
    have hcard : (A'.support.card : ℝ) ≤ ((D : ℝ) + 1) ^ 2 := by
      exact_mod_cast (card_le_card hAs).trans (w797177 hAD)
    exact mul_le_mul_of_nonneg_right hcard w152520
  have hwB : w462071 w701421 (w409596 ℤ B') ≤ ((D : ℝ) + 1) ^ 2 * H := by
    refine (w563378 B').trans ?_
    refine (Finset.sum_le_card_nsmul _ _ H fun s _ => hBc s).trans ?_
    rw [nsmul_eq_mul]
    have hcard : (B'.support.card : ℝ) ≤ ((D : ℝ) + 1) ^ 2 := by
      exact_mod_cast (card_le_card hBs).trans (w797177 hBD)
    exact mul_le_mul_of_nonneg_right hcard w152520
  refine ⟨resultant (w409596 ℤ A') (w409596 ℤ B') (w409596 ℤ A').natDegree (w409596 ℤ B').natDegree,
    ?_, ?_, ?_⟩
  · intro h0
    refine w153829 (w409596 ℚ A) (w409596 ℚ B) (w719068 hAB) ?_ ?_
    · intro hB0
      have hu : IsUnit A := by
        rw [← w652657 B, hB0, map_zero] at hAB
        exact isRelPrime_zero_right.mp hAB
      exact natDegree_eq_zero_of_isUnit (hu.map (w409596 ℚ))
    · rw [ham, w367314, hres, h0, map_zero]
  · change w701421 _ ≤ _
    refine (w529143 _ _ _ _).trans ?_
    have hD1 : (1 : ℝ) ≤ ((D : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [D.cast_nonneg (α := ℝ)])
    have h1 : 1 ≤ 2 * ((D : ℝ) + 1) ^ 2 * H := by nlinarith
    calc (w462071 w701421 (w409596 ℤ A') + w462071 w701421 (w409596 ℤ B')) ^
          ((w409596 ℤ A').natDegree + (w409596 ℤ B').natDegree)
        ≤ (2 * ((D : ℝ) + 1) ^ 2 * H) ^ ((w409596 ℤ A').natDegree + (w409596 ℤ B').natDegree) :=
          pow_le_pow_left₀ (add_nonneg (w993917 w575724 _)
            (w993917 w575724 _)) (by linarith) _
      _ ≤ (2 * ((D : ℝ) + 1) ^ 2 * H) ^ (2 * D) := pow_le_pow_right₀ h1 (by omega)
      _ ≤ (4 * ((D : ℝ) + 1) ^ 2 * H) ^ (2 * D) := pow_le_pow_left₀ (by linarith) (by nlinarith) _
  · intro K _ _ x y w671926 hB0
    rw [← Polynomial.aeval_map_algebraMap ℚ, algebraMap_int_eq, ← coe_mapRingHom, ← hres]
    by_cases hmn : (w409596 ℤ A').natDegree = 0 ∧ (w409596 ℤ B').natDegree = 0
    · exfalso
      have w788820 := eq_C_of_natDegree_eq_zero (ham.trans hmn.1)
      have w326949 := eq_C_of_natDegree_eq_zero (w367314.trans hmn.2)
      have hcop : IsRelPrime ((w409596 ℚ A).coeff 0) ((w409596 ℚ B).coeff 0) := by
        intro d w143579 w600512
        refine Polynomial.isUnit_C.mp (w096469 hAB ?_ ?_)
        · rw [w788820]; exact map_dvd Polynomial.C w143579
        · rw [w326949]; exact map_dvd Polynomial.C w600512
      obtain ⟨u, v, huv⟩ := hcop.isCoprime
      have hα : ((w409596 ℚ A).coeff 0).eval₂ (algebraMap ℚ K) x = 0 := by
        rw [← w671926, ← w423861, w788820, eval₂_C, coeff_C_zero]
        rfl
      have hβ : ((w409596 ℚ B).coeff 0).eval₂ (algebraMap ℚ K) x = 0 := by
        rw [← hB0, ← w423861, w326949, eval₂_C, coeff_C_zero]
        rfl
      have h1 := congrArg (Polynomial.eval₂ (algebraMap ℚ K) x) huv
      rw [eval₂_add, eval₂_mul, eval₂_mul, hα, hβ, eval₂_one] at h1
      simp at h1
    · obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant (w409596 ℚ A) (w409596 ℚ B)
        ham.le w367314.le (by omega)
      have h1 := congrArg (Polynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ K) x) y) hpq
      rw [eval₂_add, eval₂_mul, eval₂_mul, w423861, w423861, w671926, hB0, eval₂_C] at h1
      simpa [Polynomial.aeval_def] using h1.symm

end Main

end w387988
