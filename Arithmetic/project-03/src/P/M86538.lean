module
public import P.M00268
public import P.M30019

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial NumberField Height Module w121505

private lemma w693849 {F M ι : Type} [Field F] [NumberField F] [Field M]
    [NumberField M] [Algebra F M] [Finite ι] (x : ι → F) :
    logHeight (fun i => algebraMap F M (x i)) = finrank F M * logHeight x := by
  let e := (Finite.equivFin ι).symm
  rw [← logHeight_comp_equiv e x, ← logHeight_comp_equiv e (fun i => algebraMap F M (x i)),
    logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight]
  have h := w439130.v447140.v804606.w659254 (F := F) (M := M) (x ∘ e)
  rw [show ((fun i => algebraMap F M (x i)) ∘ e) = fun i => algebraMap F M ((x ∘ e) i) from rfl, h,
    Real.log_pow]

private lemma w204364 {F M : Type} [Field F] [NumberField F] [Field M]
    [NumberField M] [Algebra F M] (x : F) :
    logHeight ![(1 : M), algebraMap F M x] / finrank ℚ M =
      logHeight ![(1 : F), x] / finrank ℚ F := by
  have : FiniteDimensional F M := Module.Finite.of_restrictScalars_finite ℚ F M
  have h : ![(1 : M), algebraMap F M x] = fun i => algebraMap F M (![(1 : F), x] i) := by
    ext i; fin_cases i <;> simp
  have h1 : (0 : ℝ) < finrank F M := by exact_mod_cast Module.finrank_pos
  have h2 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [h, w693849, ← Module.finrank_mul_finrank ℚ F M]
  push_cast
  field_simp

private lemma w692532 (x : ℚ) : logHeight ![(1 : ℚ), x] = logHeight₁ x := by
  rw [logHeight_swap, ← logHeight₁_eq_logHeight]

private lemma w428880 {h C₀ J : ℝ} {n d : ℕ} (hn : 0 < n) (hnd : n ≤ d) (w513829 : 0 ≤ J)
    (h' : h / n ≤ C₀ * (J + 1)) : h ≤ d * max C₀ 0 * (J + 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hn'] at h'
  have h1 : C₀ * (J + 1) ≤ max C₀ 0 * (J + 1) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  have h2 : (n : ℝ) ≤ d := by exact_mod_cast hnd
  have h3 : 0 ≤ max C₀ 0 * (J + 1) := mul_nonneg (le_max_right _ _) (by linarith)
  nlinarith

private lemma w175691 {F : Type} [Field F] [NumberField F] {θ : F}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {c c' : Fin (finrank ℚ F) → ℚ}
    (h : ∑ k, (c k : F) * θ ^ (k : ℕ) = ∑ k, (c' k : F) * θ ^ (k : ℕ)) : c = c' := by
  have w795580 : (minpoly ℚ θ).natDegree = finrank ℚ F :=
    (Field.primitive_element_iff_minpoly_natDegree_eq ℚ θ).mp hθ
  have hli : LinearIndependent ℚ fun i : Fin (finrank ℚ F) => θ ^ (i : ℕ) :=
    (linearIndependent_pow (K := ℚ) θ).comp (Fin.cast w795580.symm) (Fin.cast_injective _)
  funext k
  have := Fintype.linearIndependent_iff.mp hli (fun k => c k - c' k) (by
    simp only [sub_smul, Finset.sum_sub_distrib, Rat.smul_def]
    rw [h, sub_self]) k
  exact sub_eq_zero.mp this

private lemma w853553 {F : Type} [Field F] [NumberField F] {θ : F}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {C₂ C₃ : ℝ}
    (hB : ∀ (α : F) (B : ℝ), (∀ φ : F →+* ℂ, ‖φ α‖ ≤ Real.exp B) →
      ∃ c : Fin (finrank ℚ F) → ℚ, α = ∑ k, (c k : F) * θ ^ (k : ℕ) ∧
        ∀ k, |(c k : ℝ)| ≤ Real.exp (B + C₂))
    (hH : ∀ α : F, ∃ c : Fin (finrank ℚ F) → ℚ, α = ∑ k, (c k : F) * θ ^ (k : ℕ) ∧
      ∀ k, logHeight ![(1 : ℚ), c k] ≤
        C₃ * (logHeight ![(1 : F), θ] + logHeight ![(1 : F), α] + 1))
    (α : F) (B : ℝ) (hα : ∀ φ : F →+* ℂ, ‖φ α‖ ≤ Real.exp B) :
    ∃ c : Fin (finrank ℚ F) → ℚ, α = ∑ k, (c k : F) * θ ^ (k : ℕ) ∧
      (∀ k, |(c k : ℝ)| ≤ Real.exp (B + C₂)) ∧
      ∀ k, logHeight ![(1 : ℚ), c k] ≤
        C₃ * (logHeight ![(1 : F), θ] + logHeight ![(1 : F), α] + 1) := by
  obtain ⟨c, hc, hcb⟩ := hB α B hα
  obtain ⟨c', hc', hch⟩ := hH α
  have := w175691 hθ (hc.symm.trans hc')
  subst this
  exact ⟨c, hc, hcb, hch⟩

private lemma w121820 {F : Type} [Field F] [NumberField F] {θ : F}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {C₂ C₃ w139207 T J : ℝ} (w513829 : 0 ≤ J)
    (hB : ∀ (α : F) (B : ℝ), (∀ φ : F →+* ℂ, ‖φ α‖ ≤ Real.exp B) →
      ∃ c : Fin (finrank ℚ F) → ℚ, α = ∑ k, (c k : F) * θ ^ (k : ℕ) ∧
        ∀ k, |(c k : ℝ)| ≤ Real.exp (B + C₂))
    (hH : ∀ α : F, ∃ c : Fin (finrank ℚ F) → ℚ, α = ∑ k, (c k : F) * θ ^ (k : ℕ) ∧
      ∀ k, logHeight ![(1 : ℚ), c k] ≤
        C₃ * (logHeight ![(1 : F), θ] + logHeight ![(1 : F), α] + 1))
    (w196146 : logHeight ![(1 : F), θ] ≤ T * (J + 1)) (α : F)
    (hα : ∀ φ : F →+* ℂ, ‖φ α‖ ≤ Real.exp w139207) (w066438 : logHeight ![(1 : F), α] ≤ T * (J + 1)) :
    ∃ c : Fin (finrank ℚ F) → ℚ, α = ∑ k, (c k : F) * θ ^ (k : ℕ) ∧
      (∀ k, |(c k : ℝ)| ≤ Real.exp (w139207 + max C₂ 0)) ∧
      ∀ k, logHeight ![(1 : ℚ), c k] ≤ max C₃ 0 * (2 * T + 1) * (J + 1) := by
  obtain ⟨c, hc, hcb, hch⟩ := w853553 hθ hB hH α w139207 hα
  refine ⟨c, hc, fun k => (hcb k).trans (Real.exp_le_exp.mpr (by linarith [le_max_left C₂ 0])),
    fun k => ?_⟩
  have h0 : 0 ≤ logHeight ![(1 : F), θ] + logHeight ![(1 : F), α] + 1 := by
    linarith [logHeight_nonneg ![(1 : F), θ], logHeight_nonneg ![(1 : F), α]]
  have hm : 0 ≤ max C₃ 0 := le_max_right _ _
  calc logHeight ![(1 : ℚ), c k]
      ≤ C₃ * (logHeight ![(1 : F), θ] + logHeight ![(1 : F), α] + 1) := hch k
    _ ≤ max C₃ 0 * (logHeight ![(1 : F), θ] + logHeight ![(1 : F), α] + 1) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) h0
    _ ≤ max C₃ 0 * (2 * T + 1) * (J + 1) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by nlinarith) hm

private lemma w821688 {F : Type} [Field F] [NumberField F] {θ : F}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) :
    minpoly ℚ θ = Polynomial.X ^ finrank ℚ F + ∑ k : Fin (finrank ℚ F),
      Polynomial.C ((minpoly ℚ θ).coeff k) * Polynomial.X ^ (k : ℕ) := by
  have w795580 : (minpoly ℚ θ).natDegree = finrank ℚ F :=
    (Field.primitive_element_iff_minpoly_natDegree_eq ℚ θ).mp hθ
  have w295639 : (minpoly ℚ θ).Monic := minpoly.monic (IsIntegral.of_finite ℚ θ)
  rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.C ((minpoly ℚ θ).coeff i) * Polynomial.X ^ i),
    ← w795580]
  exact w295639.as_sum

private lemma w599704 {F : Type} [Field F] [NumberField F] {θ : F}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {C₂ C₃ w139207 T J : ℝ} (w513829 : 0 ≤ J) (hT : 0 ≤ T)
    (hB : ∀ (α : F) (B : ℝ), (∀ φ : F →+* ℂ, ‖φ α‖ ≤ Real.exp B) →
      ∃ c : Fin (finrank ℚ F) → ℚ, α = ∑ k, (c k : F) * θ ^ (k : ℕ) ∧
        ∀ k, |(c k : ℝ)| ≤ Real.exp (B + C₂))
    (w403411 : ∀ k, logHeight ![(1 : ℚ), (minpoly ℚ θ).coeff k] ≤
      C₃ * (logHeight ![(1 : F), θ] + 1))
    (w196146 : logHeight ![(1 : F), θ] ≤ T * (J + 1))
    (hα : ∀ φ : F →+* ℂ, ‖φ (θ ^ finrank ℚ F)‖ ≤ Real.exp w139207) (k : Fin (finrank ℚ F)) :
    |((minpoly ℚ θ).coeff k : ℝ)| ≤ Real.exp (w139207 + max C₂ 0) ∧
      logHeight ![(1 : ℚ), (minpoly ℚ θ).coeff k] ≤ max C₃ 0 * (2 * T + 1) * (J + 1) := by
  have hsum : -(θ ^ finrank ℚ F) = ∑ k : Fin (finrank ℚ F),
      (((minpoly ℚ θ).coeff k : ℚ) : F) * θ ^ (k : ℕ) := by
    have h0 := minpoly.aeval ℚ θ
    rw [w821688 hθ] at h0
    simp only [map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C,
      eq_ratCast] at h0
    linear_combination -h0
  obtain ⟨c, hc, hcb⟩ := hB _ w139207 (fun φ => by rw [map_neg, norm_neg]; exact hα φ)
  have hcc := w175691 hθ (hc.symm.trans hsum)
  have hk : (minpoly ℚ θ).coeff k = c k := (congr_fun hcc k).symm
  refine ⟨?_, ?_⟩
  · rw [hk]
    exact (hcb k).trans (Real.exp_le_exp.mpr (by linarith [le_max_left C₂ 0]))
  · have h0 : 0 ≤ logHeight ![(1 : F), θ] + 1 := by linarith [logHeight_nonneg ![(1 : F), θ]]
    have hm : 0 ≤ max C₃ 0 := le_max_right _ _
    calc logHeight ![(1 : ℚ), (minpoly ℚ θ).coeff k] ≤ C₃ * (logHeight ![(1 : F), θ] + 1) := w403411 k
      _ ≤ max C₃ 0 * (logHeight ![(1 : F), θ] + 1) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) h0
      _ ≤ max C₃ 0 * (2 * T + 1) * (J + 1) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (by nlinarith [hT]) hm

private lemma w153538 {F : Type} [Field F] [NumberField F] {θ : F}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : ℤ) (N : Fin (finrank ℚ F) → ℤ)
    (hN : ∀ k : Fin (finrank ℚ F), ((N k : ℚ) / n) = (minpoly ℚ θ).coeff k) :
    minpoly ℚ θ = w091359 (finrank ℚ F) n N := by
  rw [w821688 hθ, w091359]
  simp only [hN]

private lemma w886541 {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] {x : L} {B : ℝ}
    (h : ∀ φ : L' →+* ℂ, ‖φ (algebraMap L L' x)‖ ≤ B) (ψ : L →+* ℂ) : ‖ψ x‖ ≤ B := by
  have : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have := h (NumberField.ComplexEmbedding.lift L' ψ)
  rwa [NumberField.ComplexEmbedding.lift_algebraMap_apply] at this

private def w314376 {σ : Type} (P : MvPolynomial σ ℤ) (E : ℝ) : ℝ :=
  ∑ m ∈ P.support, |(P.coeff m : ℝ)| * ∏ v ∈ m.support, Real.exp E ^ m v

private lemma w187760 {σ : Type} (P : MvPolynomial σ ℤ) (E : ℝ) : 0 ≤ w314376 P E :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _)
    (Finset.prod_nonneg fun _ _ => pow_nonneg (Real.exp_pos E).le _)

private lemma w694409 {σ K : Type} [Field K] (P : MvPolynomial σ ℤ) (x : σ → K)
    (φ : K →+* ℂ) (E : ℝ) (hx : ∀ v, ‖φ (x v)‖ ≤ Real.exp E) :
    ‖φ (aeval x P)‖ ≤ w314376 P E := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [aeval_monomial, map_mul, norm_mul, Finsupp.prod, map_prod, norm_prod]
  simp only [eq_intCast, map_intCast, Complex.norm_intCast, map_pow, norm_pow]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (norm_nonneg _) _)
    fun v _ => pow_le_pow_left₀ (norm_nonneg _) (hx v) _) (abs_nonneg _)

private lemma v265050 {F : Type} [Field F] {x : F} {φ : F →+* ℂ} {C₀ : ℝ} {n d : ℕ}
    (hn : n ≤ d) (hx : ‖φ x‖ ≤ Real.exp C₀) : ‖φ (x ^ n)‖ ≤ Real.exp (d * max C₀ 0) := by
  rw [map_pow, norm_pow]
  calc ‖φ x‖ ^ n ≤ Real.exp (max C₀ 0) ^ n :=
        pow_le_pow_left₀ (norm_nonneg _) (hx.trans (Real.exp_le_exp.mpr (le_max_left _ _))) n
    _ = Real.exp (n * max C₀ 0) := by rw [Real.exp_nat_mul]
    _ ≤ Real.exp (d * max C₀ 0) := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (le_max_right _ _))

private lemma w579542 (𝒞 : Cone) {d₀ d' d : ℕ} (h₀ : d₀ ≤ d) (h' : d' ≤ d) :
    Fintype.card (w804793 𝒞 d₀ d') ≤
      1 + (4 + Fintype.card 𝒞.θ + Fintype.card 𝒞.η + Fintype.card 𝒞.Φ) * d := by
  simp only [w804793, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_unit]
  have h1 := Nat.mul_le_mul_left (Fintype.card 𝒞.θ) h₀
  have h2 := Nat.mul_le_mul_left (Fintype.card 𝒞.η) h'
  have h3 := Nat.mul_le_mul_left (Fintype.card 𝒞.Φ) h'
  nlinarith

private lemma w330036 {K : Type} [Field K] [CharZero K] {z n : ℤ} {q : ℚ} (hn : n ≠ 0)
    (h : (z : ℚ) = q * n) : (z : K) / n = q := by
  have h' : (z : ℚ) / n = q := by
    rw [h]; field_simp
  have := congrArg (fun x : ℚ => (x : K)) h'
  simpa using this

private lemma w588106 {K : Type} [Field K] {m : ℕ} {θ α : K} {n : ℤ} {N : Fin m → ℤ}
    {c : Fin m → ℚ} (h : α = ∑ k, (c k : K) * θ ^ (k : ℕ)) (hN : ∀ k, (N k : K) / n = c k) :
    w457685 θ n N α := by
  rw [w457685, h]
  exact Finset.sum_congr rfl fun k _ => by rw [hN k]

private lemma w414804 {σ : Type} (m : σ →₀ ℕ) (v : σ) : m v ≤ m.sum fun _ e => e := by
  by_cases w573381 : v ∈ m.support
  · exact Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) w573381
  · rw [Finsupp.notMem_support_iff.mp w573381]
    exact Nat.zero_le _

private lemma w797177 {σ : Type} [Fintype σ] (P : MvPolynomial σ ℤ) {N : ℕ}
    (w795580 : P.totalDegree ≤ N) : P.support.card ≤ (N + 1) ^ Fintype.card σ := by
  classical
  calc P.support.card = (P.support.image fun m : σ →₀ ℕ => (m : σ → ℕ)).card :=
        (Finset.card_image_of_injective _ DFunLike.coe_injective).symm
    _ ≤ (Fintype.piFinset fun _ : σ => Finset.range (N + 1)).card := by
        refine Finset.card_le_card fun x hx => ?_
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
        refine Fintype.mem_piFinset.mpr fun v => Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
        exact (w414804 m v).trans ((le_totalDegree hm).trans w795580)
    _ = (N + 1) ^ Fintype.card σ := by simp [Fintype.card_piFinset]

private lemma w784699 {σ : Type} [Fintype σ] (P : MvPolynomial σ ℤ) {E : ℝ}
    (hE : 0 ≤ E) {N : ℕ} (w795580 : P.totalDegree ≤ N) (hc : ∀ m, |P.coeff m| ≤ N) :
    w314376 P E ≤ ((N + 1 : ℕ) : ℝ) ^ Fintype.card σ * (N * Real.exp E ^ N) := by
  have w220495 : ∀ m ∈ P.support, |(P.coeff m : ℝ)| * ∏ v ∈ m.support, Real.exp E ^ m v ≤
      N * Real.exp E ^ N := by
    intro m hm
    rw [Finset.prod_pow_eq_pow_sum]
    have h1 : ∑ v ∈ m.support, m v ≤ N := (le_totalDegree hm).trans w795580
    have h2 : |(P.coeff m : ℝ)| ≤ N := by exact_mod_cast hc m
    exact mul_le_mul h2 (pow_le_pow_right₀ (Real.one_le_exp hE) h1) (by positivity)
      (Nat.cast_nonneg _)
  have hcard : (P.support.card : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ Fintype.card σ := by
    exact_mod_cast w797177 P w795580
  calc w314376 P E ≤ ∑ _m ∈ P.support, (N * Real.exp E ^ N : ℝ) := Finset.sum_le_sum w220495
    _ = P.support.card * (N * Real.exp E ^ N) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)

private lemma w899646 (𝒞 : Cone) {N C₀ : ℕ} (h : 𝒞.w016848 N) (hC₀ : C₀ ≤ N) :
    Real.log (∑ f, w314376 (𝒞.W f) (max (C₀ : ℝ) 0) + 1) ≤ N * (2 * N + 2) + N * N := by
  obtain ⟨_, _, _, _, _, _, hθ, hη, hΦ, _, _, _, hW, _⟩ := h
  have w076856 : 0 ≤ max (C₀ : ℝ) 0 := le_max_right _ _
  have w530810 : max (C₀ : ℝ) 0 ≤ N := max_le (by exact_mod_cast hC₀) (Nat.cast_nonneg _)
  have w354342 : Real.exp (max (C₀ : ℝ) 0) ^ N ≤ Real.exp (N * N) := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left w530810 (Nat.cast_nonneg _))
  have hσ : ((N + 1 : ℕ) : ℝ) ^ Fintype.card (𝒞.θ ⊕ 𝒞.η) ≤ ((N + 1 : ℕ) : ℝ) ^ (2 * N) :=
    pow_le_pow_right₀ (by simp) (by rw [Fintype.card_sum]; omega)
  have hP : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ (2 * N) := by positivity
  have w313712 : (1 : ℝ) ≤ Real.exp (N * N) := Real.one_le_exp (by positivity)
  have hsum : ∑ f, w314376 (𝒞.W f) (max (C₀ : ℝ) 0) ≤
      N * (((N + 1 : ℕ) : ℝ) ^ (2 * N) * (N * Real.exp (N * N))) := by
    calc ∑ f, w314376 (𝒞.W f) (max (C₀ : ℝ) 0)
        ≤ ∑ _f : 𝒞.Φ, ((N + 1 : ℕ) : ℝ) ^ (2 * N) * (N * Real.exp (N * N)) :=
          Finset.sum_le_sum fun f _ => (w784699 _ w076856 (hW f).1 (hW f).2).trans
            (mul_le_mul hσ (mul_le_mul_of_nonneg_left w354342 (Nat.cast_nonneg _)) (by positivity)
              hP)
      _ = Fintype.card 𝒞.Φ * (((N + 1 : ℕ) : ℝ) ^ (2 * N) * (N * Real.exp (N * N))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hΦ) (by positivity)
  have w083233 : N * ((N + 1) ^ (2 * N) * N) + 1 ≤ (N + 1) ^ (2 * N + 2) := by
    have hQ : 1 ≤ (N + 1) ^ (2 * N) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    rw [pow_add]
    nlinarith
  have w555264 : (N : ℝ) * (((N + 1 : ℕ) : ℝ) ^ (2 * N) * N) + 1 ≤
      ((N + 1 : ℕ) : ℝ) ^ (2 * N + 2) := by
    exact_mod_cast w083233
  have hN1 : ((N + 1 : ℕ) : ℝ) ≤ Real.exp N := by
    push_cast
    linarith [Real.add_one_le_exp (N : ℝ)]
  have hpos : 0 < ∑ f, w314376 (𝒞.W f) (max (C₀ : ℝ) 0) + 1 := by
    linarith [Finset.sum_nonneg fun f (_ : f ∈ Finset.univ) => w187760 (𝒞.W f)
      (max (C₀ : ℝ) 0)]
  have hfin : ∑ f, w314376 (𝒞.W f) (max (C₀ : ℝ) 0) + 1 ≤
      Real.exp (N * (2 * N + 2) + N * N) := by
    calc ∑ f, w314376 (𝒞.W f) (max (C₀ : ℝ) 0) + 1
        ≤ (N * (((N + 1 : ℕ) : ℝ) ^ (2 * N) * N) + 1) * Real.exp (N * N) := by nlinarith
      _ ≤ ((N + 1 : ℕ) : ℝ) ^ (2 * N + 2) * Real.exp (N * N) :=
          mul_le_mul_of_nonneg_right w555264 (Real.exp_pos _).le
      _ ≤ Real.exp N ^ (2 * N + 2) * Real.exp (N * N) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hN1 _) (Real.exp_pos _).le
      _ = Real.exp (N * (2 * N + 2) + N * N) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          push_cast
          ring_nf
  calc Real.log (∑ f, w314376 (𝒞.W f) (max (C₀ : ℝ) 0) + 1)
      ≤ Real.log (Real.exp (N * (2 * N + 2) + N * N)) := Real.log_le_log hpos hfin
    _ = _ := Real.log_exp _

private def w061596 (b h : ℕ → ℕ) (N : ℕ) : ℕ :=
  (1 + (4 + 3 * N) * N) * (h N * (2 * (N * N) + 1)) +
    (N * N + (N * (2 * N + 2) + N * N) + N + b N)

private lemma w934886 {b h : ℕ → ℕ} (hb : Computable b)
    (hh : Computable h) : Computable (w061596 b h) := by
  have add : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun n => f n + g n :=
    fun hf hg => Primrec.nat_add.to_comp.comp hf hg
  have mul : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun n => f n * g n :=
    fun hf hg => Primrec.nat_mul.to_comp.comp hf hg
  have c : ∀ k : ℕ, Computable fun _ : ℕ => k := fun k => Computable.const k
  have i : Computable fun n : ℕ => n := Computable.id
  exact add (mul (add (c 1) (mul (add (c 4) (mul (c 3) i)) i))
      (mul hh (add (mul (c 2) (mul i i)) (c 1))))
    (add (add (add (mul i i) (add (mul i (add (mul (c 2) i) (c 2))) (mul i i))) i) hb)

theorem w203467 : w102277 := by
  rintro ⟨w664428, w172889, hBC⟩ ⟨w620216, w023467, w618489⟩
  refine ⟨w061596 w664428 w620216, w934886 w172889 w023467, ?_⟩
  intro 𝒞 N g d K C₀ a₀ α hsize _ w490760 _ w170541
  have hC₂ := hBC N d C₀ w490760 w170541
  have w512983 := w618489 N d w490760
  generalize w841555 : (w664428 N : ℝ) = C₂ at hC₂
  generalize w910581 : (w620216 N : ℝ) = C₃ at w512983
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = max (C₀ : ℝ) 0 := ⟨_, rfl⟩
  have w076856 : 0 ≤ E := hE ▸ le_max_right _ _
  have w355375 : C₀ ≤ E := hE ▸ le_max_left _ _
  obtain ⟨w628812, w739831⟩ : ∃ w628812 : ℝ, w628812 = ∑ f, w314376 (𝒞.W f) E := ⟨_, rfl⟩
  have w149754 : 0 ≤ w628812 := w739831 ▸ Finset.sum_nonneg fun f _ => w187760 _ _
  have w823810 : 0 ≤ Real.log (w628812 + 1) := Real.log_nonneg (by linarith)
  have w177687 : 0 ≤ (d : ℝ) * E := mul_nonneg (Nat.cast_nonneg _) w076856
  obtain ⟨w139207, w536209⟩ : ∃ w139207 : ℝ, w139207 = d * E + Real.log (w628812 + 1) + E := ⟨_, rfl⟩
  have w354103 : 0 ≤ w139207 := by rw [w536209]; linarith
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = d * E := ⟨_, rfl⟩
  have w404670 : 0 ≤ T := hT ▸ w177687
  obtain ⟨Hc, w069535⟩ : ∃ Hc : ℝ, Hc = max C₃ 0 * (2 * T + 1) := ⟨_, rfl⟩
  have w534096 : 0 ≤ Hc := w069535 ▸ mul_nonneg (le_max_right _ _) (by linarith)
  obtain ⟨Cb, w155199⟩ : ∃ Cb : ℝ, Cb = w139207 + max C₂ 0 := ⟨_, rfl⟩
  have w468104 : 0 ≤ Cb := by rw [w155199]; linarith [le_max_right C₂ 0]
  obtain ⟨M, hM⟩ : ∃ M : ℕ,
      M = 1 + (4 + Fintype.card 𝒞.θ + Fintype.card 𝒞.η + Fintype.card 𝒞.Φ) * d := ⟨_, rfl⟩
  have w530810 : E ≤ N := by rw [hE]; exact max_le (by exact_mod_cast w170541) (Nat.cast_nonneg _)
  have w841092 : (d : ℝ) ≤ N := by exact_mod_cast w490760
  have w660565 : (d : ℝ) * E ≤ N * N := mul_le_mul w841092 w530810 w076856 (Nat.cast_nonneg _)
  have hM' : (M : ℝ) ≤ ((1 + (4 + 3 * N) * N : ℕ) : ℝ) := by
    obtain ⟨_, _, _, _, _, _, h1, h2, h3, _⟩ := hsize
    rw [hM]
    exact_mod_cast Nat.add_le_add_left (Nat.mul_le_mul (by omega) w490760) 1
  have w853196 : Hc ≤ w620216 N * (2 * (N * N) + 1) := by
    rw [w069535, ← w910581, max_eq_left (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (by rw [hT]; linarith) (Nat.cast_nonneg _)
  have w717026 : Cb ≤ N * N + (N * (2 * N + 2) + N * N) + N + w664428 N := by
    have w463900 : Real.log (w628812 + 1) ≤ N * (2 * N + 2) + N * N := by
      rw [w739831, hE]; exact w899646 𝒞 hsize w170541
    rw [w155199, w536209, ← w841555, max_eq_left (Nat.cast_nonneg _)]
    linarith
  have key : (M : ℝ) * Hc + Cb ≤ w061596 w664428 w620216 N := by
    have h := mul_le_mul hM' w853196 w534096 (Nat.cast_nonneg _)
    rw [w061596]
    push_cast at h ⊢
    linarith
  intro L L' _ _ _ _ _ t y D w926297 hvalid hbdd w266023 w125360 w167635 hG hA
  obtain ⟨hd', -, -, -, -, -, -⟩ := w926297
  obtain ⟨w425588, hθ, -, w736210, -⟩ := hvalid
  obtain ⟨w557945, w952731, w466292, sep, w521157, w879403, w427540⟩ := hbdd
  have w513829 : 0 ≤ w256841 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have w718289 : finrank ℚ L ≤ d := le_trans (by
    rw [← Module.finrank_mul_finrank ℚ L L']
    exact Nat.le_mul_of_pos_right _ Module.finrank_pos) hd'
  have hB' := (hC₂ L' hd').1 D.w554041 w425588 w557945 w952731
  have hB := (hC₂ L w718289).1 D.w456816 hθ w466292 sep
  obtain ⟨w613430, w837062⟩ := w512983 L' hd' D.w554041 w425588
  obtain ⟨w403411, hH⟩ := w512983 L w718289 D.w456816 hθ
  have hL' : ∀ x : L', logHeight ![(1 : L'), x] / finrank ℚ L' ≤ C₀ * (w256841 t + 1) →
      logHeight ![(1 : L'), x] ≤ T * (w256841 t + 1) := fun x hx => by
    rw [hT, hE]; exact w428880 Module.finrank_pos hd' w513829 hx
  have hL : ∀ x : L, logHeight ![(1 : L), x] / finrank ℚ L ≤ C₀ * (w256841 t + 1) →
      logHeight ![(1 : L), x] ≤ T * (w256841 t + 1) := fun x hx => by
    rw [hT, hE]; exact w428880 Module.finrank_pos w718289 w513829 hx
  have w682571 : Real.exp C₀ ≤ Real.exp w139207 := Real.exp_le_exp.mpr (by rw [w536209]; linarith)
  have w406711 : Real.exp (d * max (C₀ : ℝ) 0) ≤ Real.exp w139207 :=
    Real.exp_le_exp.mpr (by rw [w536209, ← hE]; linarith)
  have w075897 : ∀ φ : L' →+* ℂ, ‖φ D.G‖ ≤ Real.exp w139207 := by
    intro φ
    obtain ⟨f, hf⟩ := (w879403 φ).1
    have hW : ‖φ (aeval (D.v779970 t y) (𝒞.W f))‖ ≤ w628812 + 1 := by
      have h1 := w694409 (𝒞.W f) (D.v779970 t y) φ E
        (fun v => ((w521157 φ).2 v).trans (Real.exp_le_exp.mpr w355375))
      have h2 : w314376 (𝒞.W f) E ≤ w628812 := w739831 ▸
        Finset.single_le_sum (fun f _ => w187760 (𝒞.W f) E) (Finset.mem_univ f)
      linarith
    have hom : D.omega t y f * D.G = aeval (D.v779970 t y) (𝒞.W f) := div_mul_cancel₀ _ w736210
    have w728137 : ‖φ D.G‖ * Real.exp (-C₀) ≤ w628812 + 1 := by
      calc ‖φ D.G‖ * Real.exp (-C₀) ≤ ‖φ D.G‖ * ‖φ (D.omega t y f)‖ :=
            mul_le_mul_of_nonneg_left hf (norm_nonneg _)
        _ = ‖φ (aeval (D.v779970 t y) (𝒞.W f))‖ := by rw [← hom, map_mul, norm_mul, mul_comm]
        _ ≤ w628812 + 1 := hW
    calc ‖φ D.G‖ = ‖φ D.G‖ * Real.exp (-C₀) * Real.exp C₀ := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ (w628812 + 1) * Real.exp C₀ := mul_le_mul_of_nonneg_right w728137 (Real.exp_pos _).le
      _ = Real.exp (Real.log (w628812 + 1) + C₀) := by
          rw [Real.exp_add, Real.exp_log (by linarith)]
      _ ≤ Real.exp w139207 := Real.exp_le_exp.mpr (by rw [w536209]; linarith)
  have hm' := w599704 w425588 w513829 w404670 hB' w613430 (hL' _ w266023)
    (fun φ => (v265050 hd' (w557945 φ)).trans w406711)
  have hm := w599704 hθ w513829 w404670 hB w403411 (hL _ w125360)
    (fun φ => (v265050 w718289 (w466292 φ)).trans w406711)
  obtain ⟨prim, hprim, w671210, w023884⟩ := w121820 w425588 w513829 hB' w837062 (hL' _ w266023)
    (algebraMap L L' D.w456816) (fun φ => (w466292 (φ.comp (algebraMap L L'))).trans w682571)
    (hL' _ (by rw [w204364]; exact w125360))
  have w800715 := fun a => w121820 hθ w513829 hB hH (hL _ w125360) (D.s * t a)
    (w886541 fun φ => ((w521157 φ).2 (Sum.inl a)).trans w682571)
    (hL _ (by rw [← w204364 (M := L')]; exact w167635 (Sum.inl a)))
  choose low w823851 w899916 w849906 using w800715
  have w539582 := fun j => w121820 w425588 w513829 hB' w837062 (hL' _ w266023) (D.v779970 t y (Sum.inr j))
    (fun φ => ((w521157 φ).2 (Sum.inr j)).trans w682571) (hL' _ (w167635 (Sum.inr j)))
  choose high w061023 w782124 w559170 using w539582
  obtain ⟨scale, w052054, w541380, w086567⟩ :=
    w121820 w425588 w513829 hB' w837062 (hL' _ w266023) D.G w075897 (hL' _ hG)
  have w358853 := fun f => w121820 w425588 w513829 hB' w837062 (hL' _ w266023) (D.A f)
    (fun φ => (w427540 φ f).trans w682571) (hL' _ (hA f))
  choose w388209 w655389 w331908 w784074 using w358853
  obtain ⟨r, hr⟩ : ∃ r : w804793 𝒞 (finrank ℚ L) (finrank ℚ L') → ℚ, r =
      (Sum.elim (fun _ => (1 : ℚ)) (Sum.elim (fun k => (minpoly ℚ D.w456816).coeff k)
        (Sum.elim (fun k => (minpoly ℚ D.w554041).coeff k) (Sum.elim prim
          (Sum.elim (fun p : 𝒞.θ × Fin (finrank ℚ L) => low p.1 p.2)
            (Sum.elim (fun p : 𝒞.η × Fin (finrank ℚ L') => high p.1 p.2)
            (Sum.elim scale fun p : 𝒞.Φ × Fin (finrank ℚ L') => w388209 p.1 p.2)))))) :
        w804793 𝒞 (finrank ℚ L) (finrank ℚ L') → ℚ) := ⟨_, rfl⟩
  have w887480 : ∀ l, |(r l : ℝ)| ≤ Real.exp Cb ∧ logHeight₁ (r l) ≤ Hc * (w256841 t + 1) := by
    subst w155199 w069535
    intro l
    rcases l with u | k | k | k | ⟨a, k⟩ | ⟨j, k⟩ | k | ⟨f, k⟩ <;>
      simp only [hr, Sum.elim_inl, Sum.elim_inr] <;> rw [← w692532]
    · refine ⟨?_, ?_⟩
      · simpa using Real.one_le_exp (by linarith [le_max_right C₂ 0] : 0 ≤ w139207 + max C₂ 0)
      · rw [w692532, logHeight₁_one]
        exact mul_nonneg (mul_nonneg (le_max_right _ _) (by linarith)) (by linarith)
    · exact hm k
    · exact hm' k
    · exact ⟨w671210 k, w023884 k⟩
    · exact ⟨w899916 a k, w849906 a k⟩
    · exact ⟨w782124 j k, w559170 j k⟩
    · exact ⟨w541380 k, w086567 k⟩
    · exact ⟨w331908 f k, w784074 f k⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = ∏ l, ((r l).den : ℤ) := ⟨_, rfl⟩
  have w143865 : 0 < n := hn ▸ Finset.prod_pos fun l _ => by exact_mod_cast (r l).den_pos
  have hint : ∀ l, ∃ z : ℤ, (z : ℚ) = r l * n := by
    intro l
    obtain ⟨m, hm⟩ : ((r l).den : ℤ) ∣ n := hn ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ l)
    refine ⟨(r l).num * m, ?_⟩
    rw [hm]; push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  obtain ⟨ζ, hζ⟩ : ∃ ζ : w121505 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ,
      ∀ l, (ζ (Sum.inl (true, l)) : ℚ) = r l * n := by
    choose z hz using hint
    exact ⟨Sum.elim (fun p => z p.2) 0, fun l => hz l⟩
  have hden : ζ (den true) = n := by
    have h := hζ (Sum.inl ())
    rw [hr] at h
    simp only [Sum.elim_inl, one_mul] at h
    exact_mod_cast h
  have hK : ∀ (K : Type) [Field K] [CharZero K] (l : w804793 𝒞 (finrank ℚ L) (finrank ℚ L')),
      (ζ (Sum.inl (true, l)) : K) / n = (r l : K) := fun K _ _ l => w330036 w143865.ne' (hζ l)
  refine ⟨ζ, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hden]; exact w143865
  · rw [hden]
    exact w153538 w425588 n _ fun k => (hK ℚ _).trans (by simp [hr])
  · rw [hden]
    exact w153538 hθ n _ fun k => (hK ℚ _).trans (by simp [hr])
  · rw [hden]; exact w588106 hprim fun k => (hK L' _).trans (by simp [hr])
  · intro a; rw [hden]; exact w588106 (w823851 a) fun k => (hK L _).trans (by simp [hr])
  · intro j; rw [hden]; exact w588106 (w061023 j) fun k => (hK L' _).trans (by simp [hr])
  · rw [hden]; exact w588106 w052054 fun k => (hK L' _).trans (by simp [hr])
  · intro f; rw [hden]; exact w588106 (w655389 f) fun k => (hK L' _).trans (by simp [hr])
  · rw [hden, hn]
    push_cast
    rw [Real.log_prod fun l _ => by exact_mod_cast (r l).den_pos.ne']
    have hcard : (Fintype.card (w804793 𝒞 (finrank ℚ L) (finrank ℚ L')) : ℝ) ≤ M := by
      rw [hM]; exact_mod_cast w579542 𝒞 w718289 hd'
    have w983587 : 0 ≤ Hc * (w256841 t + 1) := mul_nonneg w534096 (by linarith)
    calc ∑ l, Real.log ((r l).den : ℝ) ≤ ∑ _l : w804793 𝒞 (finrank ℚ L) (finrank ℚ L'),
          Hc * (w256841 t + 1) := Finset.sum_le_sum fun l _ => by
            refine le_trans ?_ (w887480 l).2
            rw [Rat.logHeight₁_eq_log_max]
            exact Real.log_le_log (by exact_mod_cast (r l).den_pos)
              (by exact_mod_cast le_max_right _ _)
      _ = Fintype.card (w804793 𝒞 (finrank ℚ L) (finrank ℚ L')) *
          (Hc * (w256841 t + 1)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ M * (Hc * (w256841 t + 1)) := mul_le_mul_of_nonneg_right hcard w983587
      _ ≤ (M * Hc + Cb) * (w256841 t + 1) := by nlinarith
      _ ≤ w061596 w664428 w620216 N * (w256841 t + 1) :=
          mul_le_mul_of_nonneg_right key (by linarith)
  · intro l hl
    rcases l with ⟨c, l⟩ | l
    · have hc : c = true := hl
      subst hc
      have h1 : (ζ (Sum.inl (true, l)) : ℝ) = (r l : ℝ) * n := by
        have := congrArg (fun x : ℚ => (x : ℝ)) (hζ l)
        push_cast at this
        exact this
      have hnR : (0 : ℝ) < n := by exact_mod_cast w143865
      have w644785 : 0 ≤ (M : ℝ) * Hc := mul_nonneg (Nat.cast_nonneg _) w534096
      rw [h1, hden, abs_mul, abs_of_pos hnR, mul_comm]
      exact mul_le_mul_of_nonneg_left
        ((w887480 l).1.trans (Real.exp_le_exp.mpr (by linarith))) hnR.le
    · exact (hl : False).elim

end w439130.w611278
