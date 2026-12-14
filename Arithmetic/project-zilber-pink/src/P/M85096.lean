module
public import P.M71763

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex w767757

variable {g : ℕ}

private def w076246 (g M : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : Prop :=
  ∃ (σ : w935068 g M ≃ w935068 g M) (ζ : w935068 g M → ℂ),
    (∀ c, ζ c ^ (8 * M ^ 2) = 1) ∧
    (∀ T : Finset (w935068 g M), w699993 M T →
      w699993 M (T.map σ.toEmbedding)) ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
      ∃ h : ℂ, h ^ 2 = (w072645 γ τ).det ∧
        ∀ c, w667951 M (w078386 γ τ) c = h * ζ c * w667951 M τ (σ c)

private lemma w960909 (hsym : w623742) {M : ℕ} (hM : 0 < M)
    (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (p q : w935068 g M → Fin g → ℤ)
    (ξ : w935068 g M → ℂ) (hξ : ∀ c, ξ c ^ (8 * M ^ 2) = 1)
    (hinj : ∀ c c', (∀ j, (M : ℤ) ∣ p c j - p c' j) → (∀ j, (M : ℤ) ∣ q c j - q c' j) → c = c')
    (w767582 : ∀ c, w451533 M c → ∀ j, (M : ℤ) ∣ 4 * p c j ∧ (M : ℤ) ∣ 4 * q c j)
    (w205491 : ∀ c c', w451533 M c → w451533 M c' →
      (∀ j, (2 : ℤ) ∣ 4 * p c j / M - 4 * p c' j / M) →
      (∀ j, (2 : ℤ) ∣ 4 * q c j / M - 4 * q c' j / M) → w581133 M c = w581133 M c')
    (hf : ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → ∃ h : ℂ,
      h ^ 2 = (w072645 γ τ).det ∧ ∀ c, w667951 M (w078386 γ τ) c =
        h * ξ c * w912210 τ (fun j => (p c j : ℝ) / M) (fun j => (q c j : ℝ) / M)) :
    w076246 g M γ := by
  let f : w935068 g M → w935068 g M :=
    fun c => (w438111 M hM (p c), w438111 M hM (q c))
  have finj : Function.Injective f := by
    intro c c' hcc
    simp only [f, Prod.mk.injEq] at hcc
    apply hinj
    · intro j
      have e := congrArg (fun v => ((v j : ℕ) : ℤ)) hcc.1
      simp only [w411321] at e
      exact Int.ModEq.dvd e.symm
    · intro j
      have e := congrArg (fun v => ((v j : ℕ) : ℤ)) hcc.2
      simp only [w411321] at e
      exact Int.ModEq.dvd e.symm
  have hq : ∀ c, w451533 M c → w451533 M (f c) := by
    intro c hc j
    obtain ⟨h1, h2⟩ := w767582 c hc j
    have e1 := (w556462 hM h1).1
    have e2 := (w556462 hM h2).1
    rw [← w411321 hM (p c) j] at e1
    rw [← w411321 hM (q c) j] at e2
    exact ⟨by exact_mod_cast e1, by exact_mod_cast e2⟩
  have w005232 : ∀ c c', w451533 M c → w451533 M c' →
      w581133 M (f c) = w581133 M (f c') → w581133 M c = w581133 M c' := by
    intro c c' hc hc' h
    obtain ⟨h1, h2⟩ := (w698834 _ _).mp h
    apply w205491 c c' hc hc'
    · intro j
      have h := h1 j
      have e1 := (w556462 hM (w767582 c hc j).1).2
      have e2 := (w556462 hM (w767582 c' hc' j).1).2
      simp only [f, w411321] at h
      generalize 4 * (p c j % (M : ℤ)) / (M : ℤ) = A at h e1
      generalize 4 * (p c' j % (M : ℤ)) / (M : ℤ) = A' at h e2
      generalize 4 * p c j / (M : ℤ) = B at e1 ⊢
      generalize 4 * p c' j / (M : ℤ) = B' at e2 ⊢
      omega
    · intro j
      have h := h2 j
      have e1 := (w556462 hM (w767582 c hc j).2).2
      have e2 := (w556462 hM (w767582 c' hc' j).2).2
      simp only [f, w411321] at h
      generalize 4 * (q c j % (M : ℤ)) / (M : ℤ) = A at h e1
      generalize 4 * (q c' j % (M : ℤ)) / (M : ℤ) = A' at h e2
      generalize 4 * q c j / (M : ℤ) = B at e1 ⊢
      generalize 4 * q c' j / (M : ℤ) = B' at e2 ⊢
      omega
  refine ⟨Equiv.ofBijective f ⟨finj, Finite.injective_iff_surjective.mp finj⟩,
    fun c => ξ c * exp (2 * Real.pi * I * (((fun j => ((p c j % M : ℤ) : ℝ) / M) ⬝ᵥ
      fun j => ((q c j / M : ℤ) : ℝ) : ℝ) : ℂ)), fun c => ?_, fun T hT => ?_, fun τ hτ => ?_⟩
  · rw [mul_pow, hξ, one_mul]
    exact w545378 M (fun j => p c j % M) (fun j => q c j / M)
  · have e : T.map (Equiv.ofBijective f ⟨finj, Finite.injective_iff_surjective.mp finj⟩).toEmbedding
        = T.image f := by
      rw [Finset.map_eq_image]
      rfl
    rw [e]
    exact w550065 f finj hq w005232 T hT
  · obtain ⟨h, hh, hc⟩ := hf τ hτ
    refine ⟨h, hh, fun c => ?_⟩
    rw [hc, w554896 hsym hM]
    simp only [mul_assoc]
    rfl

private lemma w346063 (M : ℕ) : w076246 g M 1 := by
  have w206190 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
    ext i j
    simp [toBlocks₁₁, one_apply]
  have h12 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
    ext i j
    simp [toBlocks₁₂, one_apply]
  refine ⟨Equiv.refl _, fun _ => 1, fun _ => one_pow _, fun T hT => by simpa using hT,
    fun τ _ => ⟨1, ?_, fun c => ?_⟩⟩
  · simp [w449512]
  · simp [w078386, w067932, w449512, w206190, h12]

private lemma w065076 (hact : w826121) {M : ℕ}
    {γ' γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ' : γ' ∈ symplecticGroup (Fin g) ℤ)
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (h' : w076246 g M γ')
    (h : w076246 g M γ) : w076246 g M (γ' * γ) := by
  obtain ⟨σ', ζ', hζ', ht', hf'⟩ := h'
  obtain ⟨σ, ζ, hζ, ht, hf⟩ := h
  refine ⟨σ'.trans σ, fun c => ζ' c * ζ (σ' c), fun c => by rw [mul_pow, hζ', hζ, one_mul],
    fun T hT => ?_, fun τ hτ => ?_⟩
  · rw [Equiv.trans_toEmbedding, ← Finset.map_map]
    exact ht _ (ht' T hT)
  obtain ⟨hu, hs, hcomp⟩ := hact g γ hγ τ hτ
  obtain ⟨k, hk, w860707⟩ := hf τ hτ
  obtain ⟨k', hk', w643375⟩ := hf' _ hs
  refine ⟨k' * k, ?_, fun c => ?_⟩
  · rw [w705278 _ _ _ hu, det_mul, mul_pow, hk', hk]
  · rw [hcomp γ' hγ', w643375, w860707, Equiv.trans_apply]
    ring

private lemma w066970 (hact : w826121) {M : ℕ} (hM : 0 < M)
    {γ δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    (hδ : δ ∈ symplecticGroup (Fin g) ℤ) (w970137 : γ * δ = 1) (h : w076246 g M γ) :
    w076246 g M δ := by
  obtain ⟨σ, ζ, hζ, ht, hf⟩ := h
  have w396909 : ∀ c, ζ c ≠ 0 := by
    intro c h0
    have := hζ c
    rw [h0, zero_pow (by positivity)] at this
    exact zero_ne_one this
  refine ⟨σ.symm, fun d => (ζ (σ.symm d))⁻¹, fun d => by rw [inv_pow, hζ, inv_one],
    w465037 σ ht, fun τ hτ => ?_⟩
  obtain ⟨w971281, hsδ, w877663⟩ := hact g δ hδ τ hτ
  obtain ⟨w781757, -, -⟩ := hact g γ hγ _ hsδ
  have w266882 : w078386 γ (w078386 δ τ) = τ := by
    rw [← w877663 γ hγ, w970137]
    have w206190 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
      ext i j
      simp [toBlocks₁₁, one_apply]
    have h12 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
      ext i j
      simp [toBlocks₁₂, one_apply]
    simp [w078386, w067932, w449512, w206190, h12]
  obtain ⟨k, hk, w860707⟩ := hf _ hsδ
  rw [w266882] at w860707
  have w532320 : k ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hk
    exact w781757.ne_zero hk.symm
  have w812574 := w705278 γ δ τ w971281
  rw [w970137, w449512] at w812574
  have w557112 := congrArg Matrix.det w812574
  rw [det_one, det_mul, ← hk] at w557112
  refine ⟨k⁻¹, ?_, fun d => ?_⟩
  · rw [inv_pow]
    exact inv_eq_of_mul_eq_one_right w557112.symm
  · have e := w860707 (σ.symm d)
    rw [Equiv.apply_symm_apply] at e
    rw [e]
    field_simp [w396909 (σ.symm d), w532320]

private lemma w535471 (hinv : w790342) (hsym : w623742)
    {M : ℕ} (hM : 0 < M) : w076246 g M (J (Fin g) ℤ) := by
  have e1 : exp (Real.pi / 4 * I) ^ 2 = I := by
    rw [← Complex.exp_nat_mul]
    convert Complex.exp_pi_div_two_mul_I using 2
    push_cast
    ring
  set κ : ℂ := exp (Real.pi / 4 * I) ^ g with hκ
  have w336326 : κ ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  have w690720 : κ ^ 2 = I ^ g := by rw [hκ, ← pow_mul, mul_comm g 2, pow_mul, e1]
  have w518619 : κ ^ 8 = 1 := by
    rw [show 8 = 2 * 4 from rfl, pow_mul, w690720, ← pow_mul, mul_comm g 4, pow_mul,
      Complex.I_pow_four, one_pow]
  have hden : ∀ τ, w072645 (J (Fin g) ℤ) τ = τ := by
    intro τ
    simp [w072645, J]
  have hact : ∀ τ, w078386 (J (Fin g) ℤ) τ = -τ⁻¹ := by
    intro τ
    have hm : ((-1 : Matrix (Fin g) (Fin g) ℤ).map (Int.cast : ℤ → ℂ)) = -1 := by
      ext i j
      by_cases h : i = j <;> simp [one_apply, h]
    rw [w078386, hden]
    simp [w067932, J, hm]
  have hdvd : ∀ c : w935068 g M, w451533 M c → ∀ j,
      (M : ℤ) ∣ 4 * ((c.1 j : ℕ) : ℤ) ∧ (M : ℤ) ∣ 4 * ((c.2 j : ℕ) : ℤ) :=
    fun c hc j => ⟨by exact_mod_cast (hc j).1, by exact_mod_cast (hc j).2⟩
  apply w960909 hsym hM _ (fun c j => ((c.2 j : ℕ) : ℤ))
    (fun c j => -((c.1 j : ℕ) : ℤ)) (fun c => κ⁻¹ * exp (2 * Real.pi * I *
      (((fun j => (((c.1 j : ℕ) : ℤ) : ℝ) / M) ⬝ᵥ fun j => (((c.2 j : ℕ) : ℤ) : ℝ) / M : ℝ) : ℂ)))
  · intro c
    rw [mul_pow, w847681 hM, inv_pow, show 8 * M ^ 2 = 8 * M ^ 2 from rfl, pow_mul,
      w518619, one_pow, inv_one, one_mul]
  · intro c c' h1 h2
    refine Prod.ext (funext fun j => ?_) (funext fun j => w420195 (h1 j))
    have := h2 j
    rw [neg_sub_neg] at this
    exact (w420195 this).symm
  · intro c hc j
    refine ⟨(hdvd c hc j).2, ?_⟩
    rw [mul_neg]
    exact (dvd_neg).mpr (hdvd c hc j).1
  · intro c c' hc hc' h1 h2
    rw [w698834]
    refine ⟨fun j => ?_, h1⟩
    have := h2 j
    simp only [mul_neg] at this
    rw [Int.neg_ediv_of_dvd (hdvd c hc j).1, Int.neg_ediv_of_dvd (hdvd c' hc' j).1,
      neg_sub_neg] at this
    exact dvd_sub_comm.mp this
  · intro τ hτ
    obtain ⟨h, hh, hθ⟩ := hinv g τ hτ
    refine ⟨h * κ, ?_, fun c => ?_⟩
    · rw [hden, mul_pow, hh, w690720, det_neg, det_smul, Fintype.card_fin]
      calc (-1 : ℂ) ^ g * (I ^ g * τ.det) * I ^ g = ((-1) * I * I) ^ g * τ.det := by ring
        _ = τ.det := by
          rw [show (-1 : ℂ) * I * I = 1 by rw [mul_assoc, I_mul_I]; ring, one_pow, one_mul]
    · rw [hact, (hsym g).2.2, hθ]
      have hneg : -(fun j => ((c.1 j : ℕ) : ℝ) / M) =
          fun j => ((-((c.1 j : ℕ) : ℤ) : ℤ) : ℝ) / M := by
        funext j
        simp [neg_div]
      rw [hneg, w802449 c.1, w802449 c.2, mul_assoc h κ, ← mul_assoc κ,
        mul_inv_cancel₀ w336326, one_mul]

private lemma w331833 (w592256 : w301118)
    (hsym : w623742) {M : ℕ} (hM2 : 2 ∣ M) (hM : 0 < M)
    (B : Matrix (Fin g) (Fin g) ℤ) (hB : B.IsSymm) :
    w076246 g M (fromBlocks 1 B 0 1) := by
  obtain ⟨m, hm⟩ := hM2
  have w646646 : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have w677183 : (M : ℤ) = 2 * m := by exact_mod_cast hm
  have w944736 : (M : ℝ) = 2 * m := by exact_mod_cast hm
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hden : ∀ τ, w072645 (fromBlocks 1 B 0 1) τ = 1 := by
    intro τ
    simp [w072645]
  have hact : ∀ τ, w078386 (fromBlocks 1 B 0 1) τ = τ + B.map Int.cast := by
    intro τ
    simp [w078386, w067932, hden]
  have hdvd : ∀ c : w935068 g M, w451533 M c → ∀ j,
      (M : ℤ) ∣ 4 * ((c.1 j : ℕ) : ℤ) ∧ (M : ℤ) ∣ 4 * ((c.2 j : ℕ) : ℤ) :=
    fun c hc j => ⟨by exact_mod_cast (hc j).1, by exact_mod_cast (hc j).2⟩
  have w674354 : ∀ c : w935068 g M, w451533 M c → ∀ j,
      (M : ℤ) ∣ 4 * (B *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) j := by
    intro c hc j
    rw [w499064]
    exact w346031 B (fun k => (hdvd c hc k).1) j
  have w172686 : ∀ j, (M : ℤ) ∣ 4 * (m * B j j) := fun j => ⟨2 * B j j, by rw [w677183]; ring⟩
  have hq4 : ∀ c : w935068 g M, w451533 M c → ∀ j,
      4 * (((c.2 j : ℕ) : ℤ) + (B *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) j + m * B j j) / M =
        4 * ((c.2 j : ℕ) : ℤ) / M + (B *ᵥ fun k => 4 * ((c.1 k : ℕ) : ℤ) / M) j + 2 * B j j := by
    intro c hc j
    rw [mul_add, mul_add, Int.add_ediv_of_dvd_right (w172686 j),
      Int.add_ediv_of_dvd_right (w674354 c hc j), w499064,
      w432694 B w646646 (fun k => by exact (hdvd c hc k).1),
      show 4 * ((m : ℤ) * B j j) = M * (2 * B j j) by rw [w677183]; ring,
      Int.mul_ediv_cancel_left _ w646646]
  apply w960909 hsym hM _ (fun c j => ((c.1 j : ℕ) : ℤ))
    (fun c j => ((c.2 j : ℕ) : ℤ) + (B *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) j + m * B j j)
    (fun c => exp (-(Real.pi * I *
      (((fun j => (((c.1 j : ℕ) : ℤ) : ℝ) / M) ⬝ᵥ
          fun i => ((B *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) i : ℝ) / M : ℝ) +
        ((fun j => (((c.1 j : ℕ) : ℤ) : ℝ) / M) ⬝ᵥ fun j => (B j j : ℝ) : ℝ)))))
  · intro c
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    refine w699346 (-(4 * ((fun j => ((c.1 j : ℕ) : ℤ)) ⬝ᵥ
      B *ᵥ fun j => ((c.1 j : ℕ) : ℤ)) + 4 * M * ((fun j => ((c.1 j : ℕ) : ℤ)) ⬝ᵥ
        fun j => B j j))) ?_
    rw [w676251, w580728]
    push_cast
    field_simp
    ring
  · intro c c' h1 h2
    have e1 : c.1 = c'.1 := funext fun j => w420195 (h1 j)
    simp only [e1, add_sub_add_right_eq_sub] at h2
    exact Prod.ext e1 (funext fun j => w420195 (h2 j))
  · intro c hc j
    refine ⟨(hdvd c hc j).1, ?_⟩
    rw [mul_add, mul_add]
    exact dvd_add (dvd_add (hdvd c hc j).2 (w674354 c hc j)) (w172686 j)
  · intro c c' hc hc' h1 h2
    rw [w698834]
    refine ⟨h1, fun j => ?_⟩
    have h2' := h2 j
    rw [hq4 c hc j, hq4 c' hc' j] at h2'
    have w347809 : (2 : ℤ) ∣ (B *ᵥ fun k => 4 * ((c.1 k : ℕ) : ℤ) / M) j -
        (B *ᵥ fun k => 4 * ((c'.1 k : ℕ) : ℤ) / M) j := by
      rw [← Pi.sub_apply, ← mulVec_sub]
      exact w346031 B (fun k => h1 k) j
    have := dvd_sub h2' w347809
    convert this using 1
    ring
  · intro τ hτ
    refine ⟨1, by rw [hden, det_one, one_pow], fun c => ?_⟩
    rw [hact, (hsym g).2.2, w592256 g τ hτ B hB, w802449 c.1, w802449 c.2,
      w503275, one_mul]
    congr 2
    funext j
    simp only [Pi.add_apply]
    push_cast
    have hm0 : (m : ℝ) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at w944736
      exact hMr w944736
    rw [w944736]
    field_simp

private lemma w619737 (huni : w697323)
    (hsym : w623742) {M : ℕ} (hM : 0 < M) (U : Matrix (Fin g) (Fin g) ℤ)
    (hU : IsUnit U.det) : w076246 g M (fromBlocks U 0 0 (U⁻¹)ᵀ) := by
  have w646646 : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have hUinv : U⁻¹ * U = 1 := nonsing_inv_mul U hU
  have w919048 : U * U⁻¹ = 1 := mul_nonsing_inv U hU
  have w693917 : (U⁻¹)ᵀ * Uᵀ = 1 := by rw [← transpose_mul, w919048, transpose_one]
  have hden : ∀ τ, w072645 (fromBlocks U 0 0 (U⁻¹)ᵀ) τ =
      ((U⁻¹)ᵀ).map (Int.cast : ℤ → ℂ) := by
    intro τ
    simp [w072645]
  have hV : (((U⁻¹)ᵀ).map (Int.cast : ℤ → ℂ))⁻¹ = (U.map Int.cast)ᵀ := by
    refine inv_eq_left_inv ?_
    rw [← transpose_map]
    refine (w357599 (R := ℂ) _ _).symm.trans ?_
    rw [← transpose_mul, hUinv, transpose_one, Matrix.map_one] <;> simp
  have hact : ∀ τ, w078386 (fromBlocks U 0 0 (U⁻¹)ᵀ) τ =
      U.map Int.cast * τ * (U.map Int.cast)ᵀ := by
    intro τ
    rw [w078386, hden, hV]
    simp [w067932]
  have hR : (U.map (Int.cast : ℤ → ℝ))⁻¹ = (U⁻¹).map Int.cast := by
    refine inv_eq_left_inv ?_
    refine (w357599 (R := ℝ) _ _).symm.trans ?_
    rw [hUinv, Matrix.map_one] <;> simp
  have w557112 : (((U⁻¹)ᵀ).map (Int.cast : ℤ → ℂ)).det = (((U⁻¹)ᵀ).det : ℂ) :=
    (RingHom.map_det (Int.castRingHom ℂ) ((U⁻¹)ᵀ)).symm
  have hu : IsUnit ((U⁻¹)ᵀ).det := by
    rw [det_transpose]
    exact isUnit_nonsing_inv_det U hU
  obtain ⟨k, w053627, w963490⟩ : ∃ k : ℂ, k ^ 2 = (((U⁻¹)ᵀ).det : ℂ) ∧ k ^ 4 = 1 := by
    rcases Int.isUnit_iff.mp hu with h | h
    · exact ⟨1, by simp [h], by simp⟩
    · exact ⟨I, by simp [h], Complex.I_pow_four⟩
  have w532320 : k ≠ 0 := by
    rintro rfl
    norm_num at w963490
  have hdvd : ∀ c : w935068 g M, w451533 M c → ∀ j,
      (M : ℤ) ∣ 4 * ((c.1 j : ℕ) : ℤ) ∧ (M : ℤ) ∣ 4 * ((c.2 j : ℕ) : ℤ) :=
    fun c hc j => ⟨by exact_mod_cast (hc j).1, by exact_mod_cast (hc j).2⟩
  apply w960909 hsym hM _ (fun c => Uᵀ *ᵥ fun j => ((c.1 j : ℕ) : ℤ))
    (fun c => U⁻¹ *ᵥ fun j => ((c.2 j : ℕ) : ℤ)) (fun _ => k⁻¹)
  · intro c
    rw [inv_pow, show 8 * M ^ 2 = 4 * (2 * M ^ 2) by ring, pow_mul, w963490, one_pow, inv_one]
  · intro c c' h1 h2
    exact Prod.ext (funext fun j => w420195 (w633589 _ _ w693917 h1 j))
      (funext fun j => w420195 (w633589 _ _ w919048 h2 j))
  · intro c hc j
    constructor
    · rw [w499064]
      exact w346031 _ (fun k => (hdvd c hc k).1) j
    · rw [w499064]
      exact w346031 _ (fun k => (hdvd c hc k).2) j
  · intro c c' hc hc' h1 h2
    rw [w698834]
    constructor
    · refine w633589 _ _ w693917 (fun j => ?_)
      have := h1 j
      rwa [w499064, w499064, w432694 _ w646646 (fun k => (hdvd c hc k).1),
        w432694 _ w646646 (fun k => (hdvd c' hc' k).1)] at this
    · refine w633589 _ _ w919048 (fun j => ?_)
      have := h2 j
      rwa [w499064, w499064, w432694 _ w646646 (fun k => (hdvd c hc k).2),
        w432694 _ w646646 (fun k => (hdvd c' hc' k).2)] at this
  · intro τ hτ
    refine ⟨k, by rw [hden, w557112, w053627], fun c => ?_⟩
    rw [hact, (hsym g).2.2, huni g τ hτ U hU, hR, w802449 c.1, w802449 c.2,
      ← transpose_map, w503275, w503275, mul_inv_cancel₀ w532320, one_mul]

theorem w234094 : w634115 := by
  intro hinv w592256 huni hsym hgen hact g M hM2 hM γ hγ
  suffices key : ∀ x : symplecticGroup (Fin g) ℤ, w076246 g M x.1 from key ⟨γ, hγ⟩
  intro x
  have hx : x ∈ Subgroup.closure {γ : symplecticGroup (Fin g) ℤ | γ.1 = J (Fin g) ℤ ∨
      (∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧ γ.1 = fromBlocks 1 B 0 1) ∨
      ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ γ.1 = fromBlocks U 0 0 (U⁻¹)ᵀ} := by
    rw [hgen g]
    exact Subgroup.mem_top x
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with h | ⟨B, hB, h⟩ | ⟨U, hU, h⟩
    · rw [h]
      exact w535471 hinv hsym hM
    · rw [h]
      exact w331833 w592256 hsym hM2 hM B hB
    · rw [h]
      exact w619737 huni hsym hM U hU
  | one => exact w346063 M
  | mul y z _ _ hy hz => exact w065076 hact y.2 z.2 hy hz
  | inv y _ hy =>
    exact w066970 hact hM y.2 (y⁻¹).2 (congrArg Subtype.val (mul_inv_cancel y)) hy

end w439130.w611278
