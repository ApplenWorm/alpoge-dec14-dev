module
public import P.M21670
public import P.M51581

public section

noncomputable section

namespace w439130.w611278

open Matrix Complex Filter Topology

variable {g : ℕ}

private theorem w127883 {T : Type*} [TopologicalSpace T] {t₀ : T}
    {F : T → Matrix (Fin g) (Fin g) ℝ} (hF : ContinuousAt F t₀) (hsymm : ∀ t, (F t).IsHermitian)
    (h0 : (F t₀).PosDef) : ∀ᶠ t in 𝓝 t₀, (F t).PosDef := by
  obtain ⟨-, w853981⟩ := posDef_iff_dotProduct_mulVec.mp h0
  have hK : IsCompact (Metric.sphere (0 : Fin g → ℝ) 1) := isCompact_sphere 0 1
  have hcont : Continuous fun p : Matrix (Fin g) (Fin g) ℝ × (Fin g → ℝ) => p.2 ⬝ᵥ p.1 *ᵥ p.2 :=
    continuous_snd.dotProduct (continuous_fst.matrix_mulVec continuous_snd)
  have hloc : ∀ᶠ Z in 𝓝 (F t₀), ∀ u ∈ Metric.sphere (0 : Fin g → ℝ) 1, 0 < u ⬝ᵥ Z *ᵥ u := by
    refine hK.eventually_forall_of_forall_eventually fun u hu => ?_
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at hu
    have hpos : 0 < u ⬝ᵥ F t₀ *ᵥ u := by simpa using w853981 hu0
    exact (hcont.tendsto (F t₀, u)).eventually (lt_mem_nhds hpos)
  filter_upwards [hF.eventually hloc] with t ht
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hsymm t, fun x hx => ?_⟩
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
    simp [norm_smul, hn.ne']
  have h1 := ht _ hu
  have heq : (‖x‖⁻¹ • x) ⬝ᵥ F t *ᵥ (‖x‖⁻¹ • x) = ‖x‖⁻¹ ^ 2 * (x ⬝ᵥ F t *ᵥ x) := by
    simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  rw [heq] at h1
  have h2 : 0 < x ⬝ᵥ F t *ᵥ x := pos_of_mul_pos_right h1 (by positivity)
  simpa using h2

private theorem w113582 (x : Matrix (Fin g) (Fin g) ℂ) :
    ((x + xᵀ).map Complex.im).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by simp [add_comm]

private theorem w041438 {τ : Matrix (Fin g) (Fin g) ℂ} (h : w137641 τ) :
    τ ∈ w069772 g := by
  have hs : τᵀ = τ := h.1
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [hs, Matrix.map_add _ Complex.add_im]
  exact h.2.add h.2

private theorem w366553 : IsOpen {x : Fin g → Fin g → ℂ | Matrix.of x ∈ w069772 g} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have hc : Continuous fun y : Fin g → Fin g → ℂ =>
      ((Matrix.of y + (Matrix.of y)ᵀ).map Complex.im) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply]
    fun_prop
  exact w127883 hc.continuousAt (fun y => w113582 _) hx

private theorem w212817 {τ X : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) (hX : X.IsSymm) :
    ∀ᶠ t : ℂ in 𝓝 0, w137641 (τ + t • X) := by
  have hc : Continuous fun t : ℂ => (τ + t • X).map Complex.im := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hsymm : ∀ t : ℂ, ((τ + t • X).map Complex.im).IsHermitian := fun t =>
    Matrix.IsHermitian.ext fun i j => by
      simp [hτ.1.apply i j, hX.apply i j]
  have h0 : ((τ + (0 : ℂ) • X).map Complex.im).PosDef := by simpa using hτ.2
  filter_upwards [w127883 hc.continuousAt hsymm h0] with t ht
  exact ⟨hτ.1.add (hX.smul t), ht⟩


private theorem w409022 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    (γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) =
        (γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) ∧
      (γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) -
          (γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) = 1 ∧
      (γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) -
          (γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) = 1 ∧
      (γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) =
        (γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) := by
  have h := (SymplecticGroup.mem_iff').1 hγ
  rw [← fromBlocks_toBlocks γ, fromBlocks_transpose, J, fromBlocks_multiply,
    fromBlocks_multiply] at h
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero,
    Matrix.neg_mul] at h
  obtain ⟨h1, h2, h3, h4⟩ := fromBlocks_inj.1 h
  have w456038 := congrArg (Int.castRingHom ℂ).mapMatrix h1
  have w475049 := congrArg (Int.castRingHom ℂ).mapMatrix h2
  have w303567 := congrArg (Int.castRingHom ℂ).mapMatrix h3
  have w824431 := congrArg (Int.castRingHom ℂ).mapMatrix h4
  simp only [map_add, map_neg, map_mul, map_zero, map_one, RingHom.mapMatrix_apply,
    Int.coe_castRingHom] at w456038 w475049 w303567 w824431
  refine ⟨add_neg_eq_zero.1 w456038, ?_, ?_, add_neg_eq_zero.1 w824431⟩
  · rw [← neg_inj, neg_sub, sub_eq_add_neg]
    exact w475049
  · rw [sub_eq_add_neg]
    exact w303567

private theorem w380685 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ τ' : Matrix (Fin g) (Fin g) ℂ} (hτ' : τ'.IsSymm)
    (hQ : IsUnit (w072645 γ τ).det) (hQ' : IsUnit (w072645 γ τ').det)
    (hs : (w078386 γ τ').IsSymm) :
    w078386 γ τ' - w078386 γ τ =
      ((w072645 γ τ')⁻¹)ᵀ * (τ' - τ) * (w072645 γ τ)⁻¹ := by
  obtain ⟨h1, h2, h3, h4⟩ := w409022 hγ
  set A := γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ)
  set B := γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ)
  set C := γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ)
  set D := γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ)
  have w308868 : w072645 γ τ = C * τ + D := rfl
  have w736848 : w072645 γ τ' = C * τ' + D := rfl
  have w070265 : w067932 γ τ = A * τ + B := rfl
  have w313178 : w067932 γ τ' = A * τ' + B := rfl
  unfold w078386 at hs ⊢
  set Q := w072645 γ τ
  set Q' := w072645 γ τ'
  set N := w067932 γ τ
  set N' := w067932 γ τ'
  have hs' : N' * Q'⁻¹ = (Q'⁻¹)ᵀ * N'ᵀ := by
    have := hs
    unfold Matrix.IsSymm at this
    rw [transpose_mul] at this
    exact this.symm
  have w038899 : Q'ᵀ * (Q'⁻¹)ᵀ = 1 := by
    rw [← transpose_mul, nonsing_inv_mul _ hQ', transpose_one]
  have e1 : Q'ᵀ * ((Q'⁻¹)ᵀ * N'ᵀ) * Q = N'ᵀ * Q := by
    rw [← Matrix.mul_assoc Q'ᵀ, w038899, Matrix.one_mul]
  have e2 : Q'ᵀ * (N * Q⁻¹) * Q = Q'ᵀ * N := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ hQ, Matrix.mul_one]
  have key : Q'ᵀ * (N' * Q'⁻¹ - N * Q⁻¹) * Q = τ' - τ := by
    rw [hs', Matrix.mul_sub, Matrix.sub_mul, e1, e2, w308868, w736848, w313178, w070265, transpose_add,
      transpose_add, transpose_mul, transpose_mul, hτ'.eq]
    have expand : (τ' * Aᵀ + Bᵀ) * (C * τ + D) - (τ' * Cᵀ + Dᵀ) * (A * τ + B) =
        τ' * (Aᵀ * C - Cᵀ * A) * τ + τ' * (Aᵀ * D - Cᵀ * B) + (Bᵀ * C - Dᵀ * A) * τ +
          (Bᵀ * D - Dᵀ * B) := by
      noncomm_ring
    have w080042 : Bᵀ * C - Dᵀ * A = -1 := by rw [← h3]; abel
    rw [expand, h1, sub_self, h2, w080042, h4, sub_self]
    simp [sub_eq_add_neg]
  have w348862 : IsUnit Q'ᵀ.det := by rwa [det_transpose]
  have back : N' * Q'⁻¹ - N * Q⁻¹ =
      (Q'ᵀ)⁻¹ * (Q'ᵀ * (N' * Q'⁻¹ - N * Q⁻¹) * Q) * Q⁻¹ := by
    rw [Matrix.mul_assoc Q'ᵀ _ Q, nonsing_inv_mul_cancel_left _ _ w348862,
      mul_nonsing_inv_cancel_right _ _ hQ]
  rw [back, key, transpose_nonsing_inv]

private theorem w057834 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ X : Matrix (Fin g) (Fin g) ℂ} (hX : X.IsSymm)
    (hτ : τ.IsSymm) (hQ : IsUnit (w072645 γ τ).det)
    (w000881 : ∀ᶠ t : ℂ in 𝓝 0, IsUnit (w072645 γ (τ + t • X)).det ∧
      (w078386 γ (τ + t • X)).IsSymm) :
    HasDerivAt (fun t : ℂ => Matrix.of.symm (w078386 γ (τ + t • X)))
      (Matrix.of.symm (((w072645 γ τ)⁻¹)ᵀ * X * (w072645 γ τ)⁻¹))
      0 := by
  set Q := w072645 γ τ
  have w784412 : ∀ᶠ t : ℂ in 𝓝[≠] 0,
      slope (fun t : ℂ => Matrix.of.symm (w078386 γ (τ + t • X))) 0 t =
        Matrix.of.symm (((w072645 γ (τ + t • X))⁻¹)ᵀ * X * Q⁻¹) := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds w000881, self_mem_nhdsWithin]
      with t ht w846707
    have hsub := w380685 hγ (τ := τ) (τ' := τ + t • X) (hτ.add (hX.smul t)) hQ
      ht.1 ht.2
    rw [slope_def_module, sub_zero, zero_smul, add_zero]
    change t⁻¹ • (w078386 γ (τ + t • X) - w078386 γ τ) =
      ((w072645 γ (τ + t • X))⁻¹)ᵀ * X * Q⁻¹
    rw [hsub, add_sub_cancel_left, Matrix.mul_smul, Matrix.smul_mul,
      inv_smul_smul₀ (Set.mem_compl_singleton_iff.1 w846707)]
  rw [hasDerivAt_iff_tendsto_slope]
  refine Tendsto.congr'
    (f₁ := fun t : ℂ => Matrix.of.symm (((w072645 γ (τ + t • X))⁻¹)ᵀ * X * Q⁻¹))
    (w784412.mono fun t ht => ht.symm) ?_
  have hden : Continuous fun t : ℂ => w072645 γ (τ + t • X) := by
    unfold w072645
    exact (continuous_const.matrix_mul (continuous_const.add
      (continuous_id.smul continuous_const))).add continuous_const
  have hinv : ContinuousAt Inv.inv (w072645 γ (τ + (0 : ℂ) • X)) := by
    rw [zero_smul, add_zero]
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hQ.ne_zero
  have hc : ContinuousAt
      (fun t : ℂ => ((w072645 γ (τ + t • X))⁻¹)ᵀ * X * Q⁻¹) 0 :=
    ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul
      continuous_const).continuousAt.comp
      (ContinuousAt.comp (g := Inv.inv)
        (f := fun t : ℂ => w072645 γ (τ + t • X)) hinv hden.continuousAt)
  have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
  simp only [zero_smul, add_zero] at this
  exact this


private def w769591 (M : ℕ) (c : w935068 g M) (x : Fin g → Fin g → ℂ) : ℂ :=
  w667951 M (Matrix.of x) c

private theorem w630999 (w064394 : w091291)
    (w188932 : w889558) {M : ℕ} (c : w935068 g M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : w137641 τ) : DifferentiableAt ℂ (w769591 M c) (Matrix.of.symm τ) := by
  have w990265 : w769591 M c = fun x => w983426 M 1 (Matrix.of x) c :=
    funext fun x => (w188932 g M _ c).1
  rw [w990265]
  exact ((w064394 g M 1 c).2.2.1).differentiableAt
    (w366553.mem_nhds (show Matrix.of (Matrix.of.symm τ) ∈ w069772 g from
      w041438 hτ))

private theorem w480116 {F : (Fin g → Fin g → ℂ) → ℂ} {x : Fin g → Fin g → ℂ}
    (hF : DifferentiableAt ℂ F x) (D : Fin g → Fin g → ℂ) :
    HasDerivAt (fun t : ℂ => F (x + t • D)) (fderiv ℂ F x D) 0 := by
  have hl : HasDerivAt (fun t : ℂ => x + t • D) D 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const D).const_add x
  have hF' : HasFDerivAt F (fderiv ℂ F x) (x + (0 : ℂ) • D) := by simpa using hF.hasFDerivAt
  exact hF'.comp_hasDerivAt (0 : ℂ) hl

private theorem w759734 (w064394 : w091291) (w188932 : w889558)
    {M : ℕ} (c : w935068 g M) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ)
    (p : w574215 g) :
    w424508 M τ c p = fderiv ℂ (w769591 M c) (Matrix.of.symm τ)
        (Matrix.of.symm (w629181 p)) / (2 * Real.pi * I) := by
  unfold w424508
  congr 1
  exact (w480116 (w630999 w064394 w188932 c hτ) _).deriv


private theorem w965758 (w064394 : w091291) (w188932 : w889558)
    (w301784 : w826121) {M : ℕ}
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {σ : w935068 g M ≃ w935068 g M} {ζ : w935068 g M → ℂ}
    (w245098 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → ∃ h : ℂ,
      h ^ 2 = (w072645 γ τ).det ∧
        ∀ c, w667951 M (w078386 γ τ) c = h * ζ c * w667951 M τ (σ c))
    {τ X : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) (hX : X.IsSymm)
    (c c₀ : w935068 g M) :
    fderiv ℂ (w769591 M c) (Matrix.of.symm (w078386 γ τ))
          (Matrix.of.symm (((w072645 γ τ)⁻¹)ᵀ * X * (w072645 γ τ)⁻¹)) *
        (ζ c₀ * w667951 M τ (σ c₀)) +
      w667951 M (w078386 γ τ) c *
        (ζ c₀ * fderiv ℂ (w769591 M (σ c₀)) (Matrix.of.symm τ) (Matrix.of.symm X)) =
    fderiv ℂ (w769591 M c₀) (Matrix.of.symm (w078386 γ τ))
          (Matrix.of.symm (((w072645 γ τ)⁻¹)ᵀ * X * (w072645 γ τ)⁻¹)) *
        (ζ c * w667951 M τ (σ c)) +
      w667951 M (w078386 γ τ) c₀ *
        (ζ c * fderiv ℂ (w769591 M (σ c)) (Matrix.of.symm τ) (Matrix.of.symm X)) := by
  have w000881 := w212817 hτ hX
  have w539097 := w057834 hγ hX hτ.1 (w301784 g γ hγ τ hτ).1
    (w000881.mono fun t ht => ⟨(w301784 g γ hγ _ ht).1, (w301784 g γ hγ _ ht).2.1.1⟩)
  have hA : ∀ c, HasDerivAt
      (fun t : ℂ => w769591 M c (Matrix.of.symm (w078386 γ (τ + t • X))))
      (fderiv ℂ (w769591 M c) (Matrix.of.symm (w078386 γ τ))
        (Matrix.of.symm (((w072645 γ τ)⁻¹)ᵀ * X * (w072645 γ τ)⁻¹)))
      0 := by
    intro c
    have hd := w630999 w064394 w188932 c (w301784 g γ hγ τ hτ).2.1
    have hd' : HasFDerivAt (w769591 M c)
        (fderiv ℂ (w769591 M c) (Matrix.of.symm (w078386 γ τ)))
        (Matrix.of.symm (w078386 γ (τ + (0 : ℂ) • X))) := by
      simpa using hd.hasFDerivAt
    exact hd'.comp_hasDerivAt (0 : ℂ) w539097
  have hB : ∀ c, HasDerivAt
      (fun t : ℂ => w769591 M c (Matrix.of.symm τ + t • Matrix.of.symm X))
      (fderiv ℂ (w769591 M c) (Matrix.of.symm τ) (Matrix.of.symm X)) 0 :=
    fun c => w480116 (w630999 w064394 w188932 c hτ) _
  have h1 := (hA c).mul ((hB (σ c₀)).const_mul (ζ c₀))
  have h2 := (hA c₀).mul ((hB (σ c)).const_mul (ζ c))
  have heq : (fun t : ℂ => w769591 M c (Matrix.of.symm (w078386 γ (τ + t • X))) *
        (ζ c₀ * w769591 M (σ c₀) (Matrix.of.symm τ + t • Matrix.of.symm X))) =ᶠ[𝓝 0]
      fun t : ℂ => w769591 M c₀ (Matrix.of.symm (w078386 γ (τ + t • X))) *
        (ζ c * w769591 M (σ c) (Matrix.of.symm τ + t • Matrix.of.symm X)) := by
    filter_upwards [w000881] with t ht
    obtain ⟨h', -, w425588⟩ := w245098 _ ht
    change w667951 M (w078386 γ (τ + t • X)) c *
        (ζ c₀ * w667951 M (τ + t • X) (σ c₀)) =
      w667951 M (w078386 γ (τ + t • X)) c₀ *
        (ζ c * w667951 M (τ + t • X) (σ c))
    rw [w425588, w425588]
    ring
  have := h1.unique (h2.congr_of_eventuallyEq heq)
  simpa [w769591] using this

private theorem w727459 (w064394 : w091291) (w188932 : w889558)
    (w301784 : w826121) {M : ℕ}
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {σ : w935068 g M ≃ w935068 g M} {ζ : w935068 g M → ℂ}
    (w396909 : ∀ c, ζ c ≠ 0)
    (w245098 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → ∃ h : ℂ,
      h ^ 2 = (w072645 γ τ).det ∧
        ∀ c, w667951 M (w078386 γ τ) c = h * ζ c * w667951 M τ (σ c))
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) {c₁ : w935068 g M}
    (hc₁ : w667951 M τ c₁ ≠ 0) {h : ℂ} (w004599 : h ^ 2 = (w072645 γ τ).det)
    (hθ : ∀ c, w667951 M (w078386 γ τ) c = h * ζ c * w667951 M τ (σ c))
    (f : Frame g M) :
    w593078 M (w078386 γ τ) f =
      h ^ w277345 g * (∏ s, ζ (f s)) * w593078 M τ (fun s => σ (f s)) := by
  have hQ : IsUnit (w072645 γ τ).det := (w301784 g γ hγ τ hτ).1
  have w278049 : w137641 (w078386 γ τ) := (w301784 g γ hγ τ hτ).2.1
  have w696190 : σ (σ.symm c₁) = c₁ := σ.apply_symm_apply c₁
  have hu0 : ζ (σ.symm c₁) * w667951 M τ (σ (σ.symm c₁)) ≠ 0 :=
    mul_ne_zero (w396909 _) (by rwa [w696190])
  obtain ⟨Q, w880091⟩ : ∃ Q, Q = w072645 γ τ := ⟨_, rfl⟩
  rw [← w880091] at hQ w004599
  let a : w574215 g → ℂ := fun p =>
    (fderiv ℂ (w769591 M (σ.symm c₁)) (Matrix.of.symm (w078386 γ τ))
        (Matrix.of.symm (w629181 p)) -
      h * ζ (σ.symm c₁) * fderiv ℂ (w769591 M (σ (σ.symm c₁))) (Matrix.of.symm τ)
        (Matrix.of.symm (Qᵀ * w629181 p * Q))) /
      (ζ (σ.symm c₁) * w667951 M τ (σ (σ.symm c₁)))
  have hcol : ∀ c p, fderiv ℂ (w769591 M c) (Matrix.of.symm (w078386 γ τ))
      (Matrix.of.symm (w629181 p)) =
      ζ c * (h * ∑ q, w164796 Q q p *
          fderiv ℂ (w769591 M (σ c)) (Matrix.of.symm τ) (Matrix.of.symm (w629181 q)) +
        w667951 M τ (σ c) * a p) := by
    intro c p
    have hXs : (Qᵀ * w629181 p * Q).IsSymm := by
      simp [Matrix.IsSymm, Matrix.transpose_mul, Matrix.mul_assoc, (w954637 p).eq]
    have hK : (Q⁻¹)ᵀ * (Qᵀ * w629181 p * Q) * Q⁻¹ = w629181 p := by
      have e1 : (Q⁻¹)ᵀ * Qᵀ = 1 := by
        rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hQ, Matrix.transpose_one]
      have e2 : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv _ hQ
      calc (Q⁻¹)ᵀ * (Qᵀ * w629181 p * Q) * Q⁻¹
          = ((Q⁻¹)ᵀ * Qᵀ) * w629181 p * (Q * Q⁻¹) := by simp only [Matrix.mul_assoc]
        _ = w629181 p := by rw [e1, e2, Matrix.one_mul, Matrix.mul_one]
    have hrel := w965758 w064394 w188932 w301784 hγ w245098 hτ hXs c (σ.symm c₁)
    rw [← w880091, hK, hθ, hθ] at hrel
    have hsum : Matrix.of.symm (Qᵀ * w629181 p * Q) =
        ∑ q, w164796 Q q p • Matrix.of.symm (w629181 q) := by
      conv_lhs => rw [← w355566 hXs]
      rfl
    have hψ : ∀ c', fderiv ℂ (w769591 M c') (Matrix.of.symm τ)
        (Matrix.of.symm (Qᵀ * w629181 p * Q)) = ∑ q, w164796 Q q p *
          fderiv ℂ (w769591 M c') (Matrix.of.symm τ) (Matrix.of.symm (w629181 q)) := by
      intro c'
      rw [hsum, map_sum]
      simp
    rw [← hψ]
    simp only [a]
    have hz : ζ (σ.symm c₁) ≠ 0 := w396909 _
    have ht : w667951 M τ (σ (σ.symm c₁)) ≠ 0 := by rwa [w696190]
    field_simp
    linear_combination hrel
  let W : Matrix (Option (w574215 g)) (Option (w574215 g)) ℂ :=
    Matrix.of fun s t => t.elim (w667951 M τ (σ (f s)))
      fun q => w424508 M τ (σ (f s)) q
  let T : Matrix (Option (w574215 g)) (Option (w574215 g)) ℂ :=
    Matrix.of fun r t => t.elim (r.elim h fun _ => 0)
      fun p => r.elim (a p / (2 * Real.pi * I)) fun q => h * w164796 Q q p
  have w513829 : (Matrix.of fun s t : Option (w574215 g) =>
      t.elim (w667951 M (w078386 γ τ) (f s))
        fun p => w424508 M (w078386 γ τ) (f s) p) =
      Matrix.diagonal (fun s => ζ (f s)) * W * T := by
    rw [Matrix.mul_assoc]
    ext s t
    rw [Matrix.diagonal_mul]
    cases t with
    | none =>
      simp [Matrix.mul_apply, Fintype.sum_option, T, W, hθ]
      ring
    | some p =>
      simp only [Matrix.mul_apply, Fintype.sum_option, T, W, Matrix.of_apply,
        Option.elim_none, Option.elim_some, w759734 w064394 w188932 _ w278049,
        w759734 w064394 w188932 _ hτ, hcol]
      have hs : ∑ i, fderiv ℂ (w769591 M (σ (f s))) (Matrix.of.symm τ)
            (Matrix.of.symm (w629181 i)) / (2 * Real.pi * I) * (h * w164796 Q i p) =
          h * (∑ q, w164796 Q q p * fderiv ℂ (w769591 M (σ (f s))) (Matrix.of.symm τ)
            (Matrix.of.symm (w629181 q))) / (2 * Real.pi * I) := by
        rw [Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hs]
      ring
  have hT : T.det = h ^ (Fintype.card (w574215 g) + 1) * Q.det ^ (g + 1) := by
    rw [← Matrix.det_reindex_self (Equiv.optionEquivSumPUnit.{0, 0} (w574215 g)) T]
    have w465220 : Matrix.reindex (Equiv.optionEquivSumPUnit.{0, 0} (w574215 g))
        (Equiv.optionEquivSumPUnit.{0, 0} (w574215 g)) T =
        Matrix.fromBlocks (h • w164796 Q) 0 (Matrix.of fun _ p => a p / (2 * Real.pi * I))
          (Matrix.of fun _ _ => h) := by
      ext (i | i) (j | j) <;> simp [T]
    rw [w465220, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, w601956]
    simp only [Matrix.det_unique, Matrix.of_apply]
    ring
  change (Matrix.of fun s t : Option (w574215 g) =>
      t.elim (w667951 M (w078386 γ τ) (f s))
        fun p => w424508 M (w078386 γ τ) (f s) p).det = _ * _ * W.det
  rw [w513829, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, hT, ← w004599, w825767,
    w277345]
  ring

theorem w007642 : w496895 := by
  intro w792329 w064394 w188932 w301784 w449987 g M h2 hM γ hγ
  obtain ⟨σ, ζ, hζ, hT, w245098⟩ := w792329 g M h2 hM γ hγ
  have w396909 : ∀ c, ζ c ≠ 0 := fun c h0 => by
    have h := hζ c
    rw [h0, zero_pow (by positivity)] at h
    exact zero_ne_one h
  refine ⟨σ, ζ, hζ, hT, fun τ hτ => ?_⟩
  obtain ⟨h, w004599, hθ⟩ := w245098 τ hτ
  obtain ⟨c₁, hc₁⟩ := w449987 g M h2 hM τ hτ
  exact ⟨h, w004599, hθ, w727459 w064394 w188932 w301784 hγ w396909 w245098 hτ hc₁ w004599 hθ⟩

end w439130.w611278
