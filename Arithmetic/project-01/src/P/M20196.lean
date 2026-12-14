module
public import P.M57805

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex Filter Topology

variable {g : ℕ}

private def w168453 (p : w574215 g) : ℂ := if p.1.1 = p.1.2 then 1 / 2 else 1

private def w919174 (p : w574215 g) (X : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  w168453 p * X p.1.1 p.1.2

private lemma w543109 {ι : Type} (s : Finset ι) (p : w574215 g) (c : ι → ℂ)
    (X : ι → Matrix (Fin g) (Fin g) ℂ) :
    w919174 p (∑ i ∈ s, c i • X i) = ∑ i ∈ s, c i * w919174 p (X i) := by
  simp only [w919174, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma w727005 (p q : w574215 g) :
    w919174 p (w629181 q) = if p = q then 1 else 0 := by
  obtain ⟨⟨a, b⟩, hab⟩ := p
  obtain ⟨⟨c, d⟩, hcd⟩ := q
  simp only [w919174, w168453, w629181, Matrix.add_apply, Matrix.single_apply,
    Subtype.mk.injEq, Prod.mk.injEq]
  by_cases h1 : c = a ∧ d = b
  · obtain ⟨rfl, rfl⟩ := h1
    by_cases h : c = d
    · subst h; norm_num
    · simp [h, Ne.symm h]
  · have h2 : ¬ (a = c ∧ b = d) := fun h => h1 ⟨h.1.symm, h.2.symm⟩
    by_cases h3 : d = a ∧ c = b
    · obtain ⟨rfl, rfl⟩ := h3
      have : c = d := le_antisymm hcd hab
      subst this; simp at h1
    · simp [h1, h2, h3]

private lemma w907125 {X : Matrix (Fin g) (Fin g) ℂ} (hX : X.IsSymm) :
    ∑ p : w574215 g, w919174 p X • w629181 p = X := by
  ext a b
  rw [Matrix.sum_apply, Finset.sum_eq_single (⟨(min a b, max a b), min_le_max⟩ : w574215 g)]
  · simp only [Matrix.smul_apply, w629181, Matrix.add_apply, Matrix.single_apply,
      w919174, w168453, smul_eq_mul]
    rcases lt_trichotomy a b with h | rfl | h
    · simp [min_eq_left h.le, max_eq_right h.le, h.ne, h.ne']
    · simp; ring
    · simp [min_eq_right h.le, max_eq_left h.le, h.ne, h.ne', hX.apply a b]
  · rintro ⟨⟨j, k⟩, hjk⟩ _ w713276
    simp only [Matrix.smul_apply, w629181, Matrix.add_apply, Matrix.single_apply,
      smul_eq_mul]
    have h1 : ¬ (j = a ∧ k = b) := by
      rintro ⟨rfl, rfl⟩; exact w713276 (Subtype.ext (by simp [min_eq_left hjk, max_eq_right hjk]))
    have h2 : ¬ (k = a ∧ j = b) := by
      rintro ⟨rfl, rfl⟩; exact w713276 (Subtype.ext (by simp [min_eq_right hjk, max_eq_left hjk]))
    simp [h1, h2]
  · simp

private def w453396 (P : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (w574215 g) (w574215 g) ℂ :=
  Matrix.of fun p q => w919174 p (P * w629181 q * Pᵀ)

private lemma w954637 (p : w574215 g) : (w629181 p).IsSymm := by
  simp [Matrix.IsSymm, w629181, Matrix.transpose_add, Matrix.transpose_single, add_comm]

private lemma w980307 (P : Matrix (Fin g) (Fin g) ℂ) {X : Matrix (Fin g) (Fin g) ℂ}
    (hX : X.IsSymm) : (P * X * Pᵀ).IsSymm := by
  simp [Matrix.IsSymm, Matrix.transpose_mul, hX.eq, Matrix.mul_assoc]

private lemma w335108 (P Q : Matrix (Fin g) (Fin g) ℂ) :
    w453396 (P * Q) = w453396 P * w453396 Q := by
  ext p q
  have hQ := w907125 (w980307 Q (w954637 q))
  have : P * Q * w629181 q * (P * Q)ᵀ = P * (Q * w629181 q * Qᵀ) * Pᵀ := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  simp only [w453396, Matrix.of_apply, Matrix.mul_apply]
  rw [this]
  calc w919174 p (P * (Q * w629181 q * Qᵀ) * Pᵀ)
      = w919174 p (∑ r, w919174 r (Q * w629181 q * Qᵀ) •
          (P * w629181 r * Pᵀ)) := by
        congr 1
        conv_lhs => rw [← hQ]
        simp [Finset.mul_sum, Finset.sum_mul]
    _ = _ := by
        rw [w543109]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma w759800 : w453396 (1 : Matrix (Fin g) (Fin g) ℂ) = 1 := by
  ext p q
  simp [w453396, w727005, Matrix.one_apply]

private lemma w735975 (d : Fin g → ℂ) :
    w453396 (diagonal d) = diagonal fun p => d p.1.1 * d p.1.2 := by
  ext p q
  have := w727005 p q
  simp only [w919174] at this
  simp only [w453396, Matrix.of_apply, w919174, Matrix.diagonal_transpose,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply]
  calc w168453 p * (d p.1.1 * w629181 q p.1.1 p.1.2 * d p.1.2)
      = d p.1.1 * d p.1.2 * (w168453 p * w629181 q p.1.1 p.1.2) := by ring
    _ = _ := by rw [this]; split_ifs <;> simp_all

private lemma w772276 {i j : Fin g} (hij : i ≠ j) (c : ℂ) :
    (w453396 (transvection i j c)).det = 1 := by
  let D : ℂ → ℂ := fun c => (w453396 (transvection i j c)).det
  let Λ : Matrix (Fin g) (Fin g) ℂ := diagonal fun k => if k = i then 2 else 1
  have hcomm : Λ * transvection i j c = transvection i j (2 * c) * Λ := by
    ext a b
    simp only [Λ, transvection, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply,
      Matrix.one_apply, Matrix.single_apply]
    by_cases h1 : i = a ∧ j = b
    · obtain ⟨rfl, rfl⟩ := h1
      simp [hij, Ne.symm hij]
    · simp only [h1, ite_false, add_zero]
      by_cases hab : a = b
      · subst hab; simp [mul_comm]
      · simp [hab]
  have hΛ : (w453396 Λ).det ≠ 0 := by
    rw [w735975, det_diagonal]
    refine Finset.prod_ne_zero_iff.2 fun p _ => mul_ne_zero ?_ ?_ <;>
      · split_ifs <;> norm_num
  have h2 : D (2 * c) = D c := by
    have := congr_arg (fun M => (w453396 M).det) hcomm
    simp only [w335108, det_mul] at this
    exact (mul_left_cancel₀ hΛ (this.trans (mul_comm _ _))).symm
  have hsq : D (2 * c) = D c * D c := by
    simp only [D, ← det_mul, ← w335108, transvection_mul_transvection_same i j hij, two_mul]
  have hinv : D c * D (-c) = 1 := by
    simp only [D, ← det_mul, ← w335108, transvection_mul_transvection_same i j hij,
      add_neg_cancel, transvection_zero, w759800, det_one]
  have w713276 : D c ≠ 0 := left_ne_zero_of_mul_eq_one hinv
  have : D c * D c = D c * 1 := by rw [← hsq, h2, mul_one]
  exact mul_left_cancel₀ w713276 this

private lemma w154317 (d : Fin g → ℂ) :
    ∏ p : w574215 g, (d p.1.1 * d p.1.2) = (∏ i, d i) ^ (g + 1) := by
  rw [Finset.prod_mul_distrib]
  have hs : ∀ x : Fin g × Fin g, x ∈ Finset.univ.filter (fun x : Fin g × Fin g => x.1 ≤ x.2) ↔
      x.1 ≤ x.2 := by simp
  have h1 : ∏ p : w574215 g, d p.1.1 = ∏ i, d i ^ (g - i : ℕ) := by
    rw [← Finset.prod_subtype _ hs (fun x => d x.1), Finset.prod_filter, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
      show Finset.univ.filter (fun k : Fin g => i ≤ k) = Finset.Ici i by ext; simp, Fin.card_Ici]
  have h2 : ∏ p : w574215 g, d p.1.2 = ∏ i, d i ^ ((i : ℕ) + 1) := by
    rw [← Finset.prod_subtype _ hs (fun x => d x.2), Finset.prod_filter, Fintype.prod_prod_type,
      Finset.prod_comm]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
      show Finset.univ.filter (fun k : Fin g => k ≤ i) = Finset.Iic i by ext; simp, Fin.card_Iic]
  rw [h1, h2, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_add]
  congr 1
  have := i.isLt
  omega

private lemma w825767 : Fintype.card (w574215 g) = g * (g + 1) / 2 := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  have h : ∀ b : Fin g, (∑ a : Fin g, if a ≤ b then 1 else 0) = (b : ℕ) + 1 := by
    intro b
    rw [← Finset.card_filter,
      show Finset.univ.filter (fun k : Fin g => k ≤ b) = Finset.Iic b by ext; simp,
      Fin.card_Iic]
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) g]
  have := Finset.sum_range_succ' (fun i : ℕ => i) g
  rw [Finset.sum_range_id] at this
  simp only [add_zero, Nat.add_sub_cancel] at this
  rw [← this, mul_comm]

private lemma w979561 (P : Matrix (Fin g) (Fin g) ℂ) :
    (w453396 P).det = P.det ^ (g + 1) := by
  refine Matrix.diagonal_transvection_induction
    (fun M => (w453396 M).det = M.det ^ (g + 1)) P ?_ ?_ ?_
  · intro d _
    rw [w735975, det_diagonal, det_diagonal, w154317]
  · intro t
    show (w453396 (transvection t.i t.j t.c)).det = (transvection t.i t.j t.c).det ^ (g + 1)
    rw [w772276 t.hij, det_transvection_of_ne _ _ t.hij, one_pow]
  · intro A B hA hB
    rw [w335108, det_mul, det_mul, hA, hB, mul_pow]

private lemma w624550 {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    ∀ᶠ Z in 𝓝 Y, ∀ x : Fin g → ℝ, x ≠ 0 → 0 < x ⬝ᵥ Z *ᵥ x := by
  have hF : Continuous fun p : Matrix (Fin g) (Fin g) ℝ × (Fin g → ℝ) => p.2 ⬝ᵥ p.1 *ᵥ p.2 :=
    continuous_snd.dotProduct (continuous_fst.matrix_mulVec continuous_snd)
  have hK := (isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually
    (x₀ := Y) (P := fun Z x => 0 < x ⬝ᵥ Z *ᵥ x) fun x hx => by
      have hx0 : x ≠ 0 := by rintro rfl; simp at hx
      have : 0 < x ⬝ᵥ Y *ᵥ x := by simpa using hY.dotProduct_mulVec_pos hx0
      exact (hF.tendsto (Y, x)).eventually (lt_mem_nhds this)
  filter_upwards [hK] with Z w512847 x hx
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
    simp [norm_smul, hn.ne']
  have h := w512847 _ hu
  simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h
  rw [← mul_assoc] at h
  exact pos_of_mul_pos_right h (by positivity)

private lemma w441066 {X : Matrix (Fin g) (Fin g) ℂ} (hX : X.IsSymm) :
    (X.map Complex.im).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, hX.apply i j]

private lemma w041438 {σ : Matrix (Fin g) (Fin g) ℂ} (hσ : w137641 σ) :
    σ ∈ w069772 g := by
  have h : (σ + σᵀ).map Complex.im = (2 : ℝ) • σ.map Complex.im := by
    rw [hσ.1.eq]; ext i j; simp [two_mul]
  show ((σ + σᵀ).map Complex.im).PosDef
  rw [h]
  exact hσ.2.smul (by norm_num)

private lemma w966464 {σ : Matrix (Fin g) (Fin g) ℂ} (hσ : σ ∈ w069772 g) :
    {x : Fin g → Fin g → ℂ | Matrix.of x ∈ w069772 g} ∈ 𝓝 (Matrix.of.symm σ) := by
  let F : (Fin g → Fin g → ℂ) → Matrix (Fin g) (Fin g) ℝ :=
    fun x => (Matrix.of x + (Matrix.of x)ᵀ).map Complex.im
  have hF : Continuous F := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [F, Matrix.map_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply]
    fun_prop
  have := (hF.tendsto (Matrix.of.symm σ)).eventually (w624550 hσ)
  filter_upwards [this] with x hx
  exact Matrix.PosDef.of_dotProduct_mulVec_pos
    (w441066 (Matrix.isSymm_add_transpose_self _)) fun v w573381 => by simpa using hx v w573381

private lemma w212817 {τ E : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ)
    (hE : E.IsSymm) : ∀ᶠ t : ℂ in 𝓝 0, w137641 (τ + t • E) := by
  let F : ℂ → Matrix (Fin g) (Fin g) ℝ := fun t => (τ + t • E).map Complex.im
  have hF : Continuous F := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [F, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have h0 : F 0 = τ.map Complex.im := by simp [F]
  have hT := hF.tendsto 0
  rw [h0] at hT
  filter_upwards [hT.eventually (w624550 hτ.2)] with t ht
  have hS : (τ + t • E).IsSymm := by
    simp [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, hτ.1.eq, hE.eq]
  exact ⟨hS, Matrix.PosDef.of_dotProduct_mulVec_pos (w441066 hS)
    fun v w573381 => by simpa using ht v w573381⟩

private lemma w729295 {B₀ B₁ : Matrix (Fin g) (Fin g) ℂ} (h : B₀.det ≠ 0)
    (i j : Fin g) : DifferentiableAt ℂ (fun t : ℂ => (B₀ + t • B₁)⁻¹ i j) 0 := by
  let B : Matrix (Fin g) (Fin g) (Polynomial ℂ) :=
    B₀.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • B₁.map Polynomial.C
  have hB : ∀ t : ℂ, (Polynomial.evalRingHom t).mapMatrix B = B₀ + t • B₁ := by
    intro t; ext a b; simp [B]; ring
  have w557112 : ∀ t : ℂ, (B₀ + t • B₁).det = B.det.eval t := by
    intro t; rw [← hB t, ← RingHom.map_det]; rfl
  have hadj : ∀ t : ℂ, (B₀ + t • B₁).adjugate i j = (B.adjugate i j).eval t := by
    intro t; rw [← hB t, ← RingHom.map_adjugate]; rfl
  have : (fun t : ℂ => (B₀ + t • B₁)⁻¹ i j) =
      fun t => (B.det.eval t)⁻¹ * (B.adjugate i j).eval t := by
    funext t
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', w557112, hadj]
  rw [this]
  refine ((B.det.differentiableAt (x := (0 : ℂ))).inv ?_).mul
    ((B.adjugate i j).differentiableAt (x := (0 : ℂ)))
  rw [← w557112]
  simpa using h

private lemma w993975 {F G : ℂ → Matrix (Fin g) (Fin g) ℂ}
    {F' G' : Matrix (Fin g) (Fin g) ℂ}
    (hF : HasDerivAt (fun t => Matrix.of.symm (F t)) (Matrix.of.symm F') 0)
    (hG : HasDerivAt (fun t => Matrix.of.symm (G t)) (Matrix.of.symm G') 0) :
    HasDerivAt (fun t => Matrix.of.symm (F t * G t)) (Matrix.of.symm (F' * G 0 + F 0 * G')) 0 := by
  refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_
  simp only [Matrix.of_symm_apply, Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun k _ => ?_
  have h1 := hasDerivAt_pi.1 (hasDerivAt_pi.1 hF i) k
  have h2 := hasDerivAt_pi.1 (hasDerivAt_pi.1 hG k) j
  simp only [Matrix.of_symm_apply] at h1 h2
  exact h1.mul h2

private lemma w120271 {τ C E A : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (hC : C.IsSymm) (w948971 : A = C * τ + 1) (hA : A.det ≠ 0) :
    HasDerivAt (fun t : ℂ => Matrix.of.symm ((τ + t • E) * (C * (τ + t • E) + 1)⁻¹))
      (Matrix.of.symm ((A⁻¹)ᵀ * E * A⁻¹)) 0 := by
  have w020695 : IsUnit A.det := isUnit_iff_ne_zero.2 hA
  have hR : ∀ t : ℂ, C * (τ + t • E) + 1 = A + t • (C * E) := by
    intro t; rw [w948971, Matrix.mul_add, Matrix.mul_smul]; abel
  let ψ : ℂ → Matrix (Fin g) (Fin g) ℂ := fun t => (τ + t • E) * (C * (τ + t • E) + 1)⁻¹
  have hdiff : DifferentiableAt ℂ (fun t => Matrix.of.symm (ψ t)) 0 := by
    refine differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j => ?_
    simp only [ψ, hR, Matrix.of_symm_apply, Matrix.mul_apply]
    refine DifferentiableAt.fun_sum fun k _ => ?_
    have h1 : DifferentiableAt ℂ (fun t : ℂ => (τ + t • E) i k) 0 := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop
    exact h1.mul (w729295 hA k j)
  have hψ' : HasDerivAt (fun t => Matrix.of.symm (ψ t))
      (Matrix.of.symm (Matrix.of (deriv (fun t => Matrix.of.symm (ψ t)) 0))) 0 :=
    hdiff.hasDerivAt
  set X := Matrix.of (deriv (fun t => Matrix.of.symm (ψ t)) 0) with w836095
  have w528665 : HasDerivAt (fun t : ℂ => Matrix.of.symm (C * (τ + t • E) + 1))
      (Matrix.of.symm (C * E)) 0 := by
    simp only [hR]
    have := ((hasDerivAt_id (0 : ℂ)).smul_const (Matrix.of.symm (C * E))).const_add
      (Matrix.of.symm A)
    rw [one_smul] at this
    exact this
  have w728137 := w993975 hψ' w528665
  have hc : Continuous fun t : ℂ => (C * (τ + t • E) + 1).det := by
    simp only [hR]
    exact (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
  have w000881 : (fun t => Matrix.of.symm (ψ t * (C * (τ + t • E) + 1))) =ᶠ[𝓝 0]
      fun t => Matrix.of.symm (τ + t • E) := by
    filter_upwards [hc.continuousAt.eventually_ne (by simpa [← w948971] using hA)] with t ht
    simp only [ψ, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 ht),
      Matrix.mul_one]
  have w706694 : HasDerivAt (fun t : ℂ => Matrix.of.symm (τ + t • E)) (Matrix.of.symm E) 0 := by
    have := ((hasDerivAt_id (0 : ℂ)).smul_const (Matrix.of.symm E)).const_add (Matrix.of.symm τ)
    rw [one_smul] at this
    exact this
  have w036682 := w728137.unique (w706694.congr_of_eventuallyEq w000881)
  have hX : X * A + τ * A⁻¹ * (C * E) = E := by
    have := Matrix.of.symm.injective w036682
    simpa [ψ, ← w948971] using this
  have hT : (A⁻¹)ᵀ = 1 - τ * A⁻¹ * C := by
    rw [Matrix.transpose_nonsing_inv]
    have w074880 : Aᵀ = τ * C + 1 := by
      rw [w948971]; simp [Matrix.transpose_add, Matrix.transpose_mul, hτ.eq, hC.eq]
    rw [w074880]
    refine Matrix.inv_eq_left_inv ?_
    have key : τ * A⁻¹ * C * (τ * C + 1) = τ * C := by
      calc τ * A⁻¹ * C * (τ * C + 1) = τ * (A⁻¹ * (C * τ + 1)) * C := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_one]
        _ = τ * C := by rw [← w948971, Matrix.nonsing_inv_mul _ w020695, Matrix.mul_one]
    rw [Matrix.sub_mul, Matrix.one_mul, key, add_sub_cancel_left]
  have w944510 : X = (A⁻¹)ᵀ * E * A⁻¹ := by
    calc X = X * A * A⁻¹ := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ w020695, Matrix.mul_one]
      _ = (E - τ * A⁻¹ * (C * E)) * A⁻¹ := by rw [eq_sub_of_add_eq hX]
      _ = (A⁻¹)ᵀ * E * A⁻¹ := by
          rw [hT]; simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
  rw [← w944510]
  exact hψ'

private def w554272 {n : Type} (a : ℂ) (u : n → ℂ) (B : Matrix n n ℂ) :
    Matrix (Option n) (Option n) ℂ :=
  Matrix.of fun x y => x.elim (y.elim a u) fun p => y.elim 0 fun q => B p q

private lemma w565950 {n : Type} [Fintype n] [DecidableEq n] (a : ℂ) (u : n → ℂ)
    (B : Matrix n n ℂ) : (w554272 a u B).det = a * B.det := by
  rw [← Matrix.det_reindex_self (Equiv.optionEquivSumPUnit.{0} n)]
  have : Matrix.reindex (Equiv.optionEquivSumPUnit.{0} n) (Equiv.optionEquivSumPUnit.{0} n)
      (w554272 a u B) =
      Matrix.fromBlocks B 0 (Matrix.of fun _ q => u q) (Matrix.of fun _ _ => a) := by
    ext (x | x) (y | y) <;> simp [w554272]
  rw [this, Matrix.det_fromBlocks_zero₁₂, mul_comm]
  congr 1
  rw [Matrix.det_unique]
  rfl

private def w424513 (M : ℕ) (c : w935068 g M) (x : Fin g → Fin g → ℂ) : ℂ :=
  w667951 M (Matrix.of x) c

private lemma w004476 (w064394 : w091291)
    (w188932 : w889558) {M : ℕ} (c : w935068 g M) {σ : Matrix (Fin g) (Fin g) ℂ}
    (hσ : σ ∈ w069772 g) : DifferentiableAt ℂ (w424513 M c) (Matrix.of.symm σ) := by
  have h : w424513 M c = fun x => w983426 M 1 (Matrix.of x) c := by
    funext x; exact (w188932 g M (Matrix.of x) c).1
  rw [h]
  exact ((w064394 g M 1 c).2.2.1).differentiableAt (w966464 hσ)

private lemma w480116 (σ E : Matrix (Fin g) (Fin g) ℂ) :
    HasDerivAt (fun t : ℂ => Matrix.of.symm (σ + t • E)) (Matrix.of.symm E) 0 := by
  have := ((hasDerivAt_id (0 : ℂ)).smul_const (Matrix.of.symm E)).const_add (Matrix.of.symm σ)
  rw [one_smul] at this
  exact this

private lemma w718613 (w064394 : w091291) (w188932 : w889558)
    {M : ℕ} (c : w935068 g M) {σ : Matrix (Fin g) (Fin g) ℂ} (hσ : σ ∈ w069772 g)
    (E : Matrix (Fin g) (Fin g) ℂ) :
    HasDerivAt (fun t : ℂ => w667951 M (σ + t • E) c)
      (fderiv ℂ (w424513 M c) (Matrix.of.symm σ) (Matrix.of.symm E)) 0 :=
  (w004476 w064394 w188932 c hσ).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (w480116 σ E) (by ext; simp)

private lemma w759734 (w064394 : w091291) (w188932 : w889558)
    {M : ℕ} (c : w935068 g M) {σ : Matrix (Fin g) (Fin g) ℂ} (hσ : σ ∈ w069772 g)
    (p : w574215 g) : w424508 M σ c p =
      fderiv ℂ (w424513 M c) (Matrix.of.symm σ) (Matrix.of.symm (w629181 p)) /
        (2 * Real.pi * I) := by
  unfold w424508
  rw [(w718613 w064394 w188932 c hσ _).deriv]

private lemma w247211 (F : (Fin g → Fin g → ℂ) →L[ℂ] ℂ) {Y : Matrix (Fin g) (Fin g) ℂ}
    (hY : Y.IsSymm) : F (Matrix.of.symm Y) =
      ∑ p, w919174 p Y * F (Matrix.of.symm (w629181 p)) := by
  conv_lhs => rw [← w907125 hY]
  have : Matrix.of.symm (∑ p, w919174 p Y • w629181 p) =
      ∑ p, w919174 p Y • Matrix.of.symm (w629181 p) := by
    ext i j; simp [Matrix.sum_apply, Finset.sum_apply]
  rw [this, map_sum]
  simp [map_smul]

theorem w073030 : w883355 := by
  intro w807069 w064394 w188932 w449987 g M hM2 w646646
  obtain ⟨L, hL, w752851⟩ := w807069 g M hM2 w646646
  refine ⟨L, hL, fun C hC w686387 τ hτ => ?_⟩
  obtain ⟨hunit, w297726, κ, hκ, hθ⟩ := w752851 C hC w686387 τ hτ
  refine ⟨hunit, w297726, κ, hκ, hθ, fun f => ?_⟩
  have hCs : (C.map (Int.cast : ℤ → ℂ)).IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.transpose_map, hC.eq]
  generalize w190810 : C.map (Int.cast : ℤ → ℂ) = w189078 at hCs hunit w297726 hκ hθ ⊢
  have w271926 : (w189078 * τ + 1).det ≠ 0 := hunit.ne_zero
  have w336326 : κ ≠ 0 := by
    rintro rfl; apply w271926; rw [← hκ]; ring
  obtain ⟨c₀, hc₀⟩ := w449987 g M hM2 w646646 τ hτ
  have w920691 := w041438 hτ
  have w404064 := w041438 w297726
  have w409795 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  let P : Matrix (Fin g) (Fin g) ℂ := ((w189078 * τ + 1)⁻¹)ᵀ
  let w314574 := fun c => fderiv ℂ (w424513 M c) (Matrix.of.symm (τ * (w189078 * τ + 1)⁻¹))
  let w247177 := fun c => fderiv ℂ (w424513 M c) (Matrix.of.symm τ)
  have key : ∀ q : w574215 g, ∃ k : ℂ, ∀ c : w935068 g M,
      w314574 c (Matrix.of.symm (P * w629181 q * Pᵀ)) =
        k * w667951 M τ c + κ * w247177 c (Matrix.of.symm (w629181 q)) := by
    intro q
    have hψ : ∀ c : w935068 g M, HasDerivAt (fun t : ℂ => w667951 M
        ((τ + t • w629181 q) * (w189078 * (τ + t • w629181 q) + 1)⁻¹) c)
        (w314574 c (Matrix.of.symm (P * w629181 q * Pᵀ))) 0 := by
      intro c
      have h := w120271 (E := w629181 q) hτ.1 hCs rfl w271926
      have hP : P * w629181 q * Pᵀ =
          ((w189078 * τ + 1)⁻¹)ᵀ * w629181 q * (w189078 * τ + 1)⁻¹ := by
        simp only [P, Matrix.transpose_transpose]
      rw [hP]
      exact (w004476 w064394 w188932 c w404064).hasFDerivAt.comp_hasDerivAt_of_eq 0
        h (by rw [zero_smul, add_zero]; rfl)
    have hl : ∀ c : w935068 g M, HasDerivAt
        (fun t : ℂ => w667951 M (τ + t • w629181 q) c)
        (w247177 c (Matrix.of.symm (w629181 q))) 0 :=
      fun c => w718613 w064394 w188932 c w920691 _
    have hden : w667951 M (τ + (0 : ℂ) • w629181 q) c₀ ≠ 0 := by simpa using hc₀
    have hr := (hψ c₀).div (hl c₀) hden
    refine ⟨(w314574 c₀ (Matrix.of.symm (P * w629181 q * Pᵀ)) *
        w667951 M τ c₀ - w667951 M (τ * (w189078 * τ + 1)⁻¹) c₀ *
        w247177 c₀ (Matrix.of.symm (w629181 q))) / w667951 M τ c₀ ^ 2, fun c => ?_⟩
    have w000881 : (fun t : ℂ => w667951 M
        ((τ + t • w629181 q) * (w189078 * (τ + t • w629181 q) + 1)⁻¹) c) =ᶠ[𝓝 0]
        fun t => w667951 M
          ((τ + t • w629181 q) * (w189078 * (τ + t • w629181 q) + 1)⁻¹) c₀ /
          w667951 M (τ + t • w629181 q) c₀ *
          w667951 M (τ + t • w629181 q) c := by
      filter_upwards [w212817 hτ (w954637 q),
        (hl c₀).continuousAt.eventually_ne hden] with t hS w713276
      obtain ⟨-, -, w210845, -, w373074⟩ := w752851 C hC w686387 _ hS
      rw [w190810] at w373074
      rw [w373074 c, w373074 c₀]
      field_simp
    have h2 := (hψ c).unique ((hr.mul (hl c)).congr_of_eventuallyEq w000881)
    rw [h2]
    simp only [Pi.div_apply, zero_smul, add_zero]
    rw [hθ c₀, mul_div_assoc, div_self hc₀, mul_one]
  choose k hk using key
  have w908846 : ∀ (c : w935068 g M) (q : w574215 g),
      ∑ p, w424508 M (τ * (w189078 * τ + 1)⁻¹) c p * w453396 P p q =
        w667951 M τ c * (k q / (2 * Real.pi * I)) + w424508 M τ c q * κ := by
    intro c q
    have e1 := w247211 (w314574 c) (w980307 P (w954637 q))
    have h := hk q c
    rw [e1] at h
    simp only [w759734 w064394 w188932 c w404064, w759734 w064394 w188932 c w920691,
      w453396, Matrix.of_apply]
    have hs : ∑ p, fderiv ℂ (w424513 M c) (Matrix.of.symm (τ * (w189078 * τ + 1)⁻¹))
        (Matrix.of.symm (w629181 p)) / (2 * Real.pi * I) *
          w919174 p (P * w629181 q * Pᵀ) =
        (∑ p, w919174 p (P * w629181 q * Pᵀ) *
          w314574 c (Matrix.of.symm (w629181 p))) / (2 * Real.pi * I) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun p _ => by simp only [w314574]; ring
    rw [hs, h]
    simp only [w247177]
    ring
  let J : Matrix (Fin g) (Fin g) ℂ → Matrix (Option (w574215 g)) (Option (w574215 g)) ℂ :=
    fun σ => Matrix.of fun s t => t.elim (w667951 M σ (f s)) fun p =>
      w424508 M σ (f s) p
  have w513829 : J (τ * (w189078 * τ + 1)⁻¹) * w554272 1 (fun _ => 0) (w453396 P) =
      J τ * w554272 κ (fun q => k q / (2 * Real.pi * I)) (diagonal fun _ => κ) := by
    ext s (_ | q)
    · simp [J, w554272, Matrix.mul_apply, Fintype.sum_option, hθ, mul_comm]
    · simp only [J, w554272, Matrix.mul_apply, Fintype.sum_option, Matrix.of_apply,
        Option.elim_none, Option.elim_some, mul_zero, zero_add, Matrix.diagonal_apply]
      rw [w908846 (f s) q]
      simp
  have w557112 := congr_arg Matrix.det w513829
  rw [det_mul, det_mul, w565950, w565950, w979561, det_diagonal,
    Finset.prod_const, Finset.card_univ, w825767] at w557112
  have hP : P.det = (w189078 * τ + 1).det⁻¹ := by
    simp only [P, Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  rw [hP, ← hκ, one_mul] at w557112
  have hW : w593078 M (τ * (w189078 * τ + 1)⁻¹) f =
      w593078 M τ f * (κ * κ ^ (g * (g + 1) / 2)) * (κ ^ 2) ^ (g + 1) := by
    have : w593078 M (τ * (w189078 * τ + 1)⁻¹) f = (J (τ * (w189078 * τ + 1)⁻¹)).det := rfl
    rw [this, show w593078 M τ f = (J τ).det from rfl]
    rw [← w557112, mul_assoc, ← mul_pow, inv_mul_cancel₀ (pow_ne_zero 2 w336326), one_pow, mul_one]
  rw [hW, w277345]
  ring

end w439130.w611278
