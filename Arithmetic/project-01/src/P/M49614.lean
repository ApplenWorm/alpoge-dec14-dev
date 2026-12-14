module
public import P.M46673
public import P.M11308
public import P.M59562

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g M : ℕ}

private def w946008 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (I : Option (Fin g) → w935068 g M) : Matrix (Option (Fin g)) (Option (Fin g)) ℂ :=
  Matrix.of fun s t =>
    t.elim (w304546 M τ z (I s)) fun j =>
      fderiv ℂ (fun w => w304546 M τ w (I s)) z (Pi.single j 1)

private def w886936 (a : ℂ) (v : Fin g → ℂ) (A : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Option (Fin g)) (Option (Fin g)) ℂ :=
  Matrix.of fun s t => s.elim (t.elim a v) fun i => t.elim 0 (A i)

private lemma w408868 (a : ℂ) (v : Fin g → ℂ) (A : Matrix (Fin g) (Fin g) ℂ) :
    (w886936 a v A).det = A.det * a := by
  let e : Option (Fin g) ≃ Fin g ⊕ PUnit.{1} := Equiv.optionEquivSumPUnit (Fin g)
  have h : w886936 a v A =
      (fromBlocks A 0 (Matrix.of fun (_ : PUnit.{1}) j => v j)
        (Matrix.of fun (_ : PUnit.{1}) (_ : PUnit.{1}) => a)).submatrix e e := by
    ext s t
    cases s <;> cases t <;> simp [w886936, e]
  rw [h, det_submatrix_equiv_self, det_fromBlocks_zero₁₂]
  simp [Matrix.det_unique]

private lemma w619146 (A : Matrix (Fin g) (Fin g) ℂ) (b z : Fin g → ℂ) :
    HasFDerivAt (fun w => A *ᵥ w + b) (LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)) z :=
  (LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)).hasFDerivAt.add_const b

private lemma w039665 {τ τ' : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ)
    (hτ' : w137641 τ') (A : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ) (u : (Fin g → ℂ) → ℂ)
    (z₀ : Fin g → ℂ) (hu : DifferentiableAt ℂ u z₀)
    (hrel : ∀ z c, w304546 M τ' (A *ᵥ z + b) c = u z * w304546 M τ z c)
    (I : Option (Fin g) → w935068 g M) :
    w938599 M τ' (A *ᵥ z₀ + b) I * A.det = u z₀ ^ (g + 1) * w938599 M τ z₀ I := by
  have hd : ∀ {σ : Matrix (Fin g) (Fin g) ℂ}, w137641 σ → ∀ c : w935068 g M,
      Differentiable ℂ fun w => w304546 M σ w c :=
    fun hσ c => w429382.w093723 hσ.2 c
  have hL : ∀ (c : w935068 g M) (j : Fin g),
      fderiv ℂ (fun z => w304546 M τ' (A *ᵥ z + b) c) z₀ (Pi.single j 1) =
        ∑ i, fderiv ℂ (fun w => w304546 M τ' w c) (A *ᵥ z₀ + b) (Pi.single i 1) * A i j := by
    intro c j
    have h0 := ((hd hτ' c) (A *ᵥ z₀ + b)).hasFDerivAt.comp z₀ (w619146 A b z₀)
    have h1 : HasFDerivAt (fun z => w304546 M τ' (A *ᵥ z + b) c) _ z₀ := h0
    rw [h1.fderiv, ContinuousLinearMap.comp_apply]
    have w573381 : (LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)) (Pi.single j 1) =
        ∑ i, A i j • (Pi.single i (1 : ℂ) : Fin g → ℂ) := by
      ext k
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_apply]
    rw [w573381, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hR : ∀ (c : w935068 g M) (j : Fin g),
      fderiv ℂ (fun z => w304546 M τ' (A *ᵥ z + b) c) z₀ (Pi.single j 1) =
        u z₀ * fderiv ℂ (fun w => w304546 M τ w c) z₀ (Pi.single j 1) +
          w304546 M τ z₀ c * fderiv ℂ u z₀ (Pi.single j 1) := by
    intro c j
    rw [show (fun z => w304546 M τ' (A *ᵥ z + b) c) =
        fun z => u z * w304546 M τ z c from funext fun z => hrel z c,
      fderiv_fun_mul hu ((hd hτ c) z₀)]
    simp
  have w841431 : w946008 M τ' (A *ᵥ z₀ + b) I * w886936 1 0 A =
      w946008 M τ z₀ I *
        w886936 (u z₀) (fun j => fderiv ℂ u z₀ (Pi.single j 1)) (u z₀ • 1) := by
    ext s t
    cases t with
    | none =>
      simp [Matrix.mul_apply, Fintype.sum_option, w886936, w946008, hrel]
      ring
    | some j =>
      have e1 : (w946008 M τ' (A *ᵥ z₀ + b) I * w886936 1 0 A) s (some j) =
          fderiv ℂ (fun z => w304546 M τ' (A *ᵥ z + b) (I s)) z₀ (Pi.single j 1) := by
        rw [hL]
        simp [Matrix.mul_apply, Fintype.sum_option, w886936, w946008]
      have e2 : (w946008 M τ z₀ I *
          w886936 (u z₀) (fun j => fderiv ℂ u z₀ (Pi.single j 1)) (u z₀ • 1)) s (some j) =
          u z₀ * fderiv ℂ (fun w => w304546 M τ w (I s)) z₀ (Pi.single j 1) +
            w304546 M τ z₀ (I s) * fderiv ℂ u z₀ (Pi.single j 1) := by
        simp [Matrix.mul_apply, Fintype.sum_option, w886936, w946008,
          Matrix.one_apply]
        ring
      rw [e1, e2, hR]
  have := congrArg Matrix.det w841431
  rw [det_mul, det_mul, w408868, w408868, det_smul, det_one] at this
  simp only [Fintype.card_fin, mul_one] at this
  change (w946008 M τ' (A *ᵥ z₀ + b) I).det * A.det =
    u z₀ ^ (g + 1) * (w946008 M τ z₀ I).det
  rw [this]
  ring

private def w159408 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (p : Fin g → ℤ)
    (z : Fin g → ℂ) : ℂ :=
  exp (-(Real.pi * I * ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ
      τ *ᵥ fun j => (((M : ℤ) * p j : ℤ) : ℂ))) -
    2 * Real.pi * I * ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ z))

private lemma w265421 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (p : Fin g → ℤ) : Differentiable ℂ (w159408 M τ p) := by
  unfold w159408
  simp only [dotProduct]
  fun_prop

private lemma w251625 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (hM : 0 < M) (p q : Fin g → ℤ) (z : Fin g → ℂ) (c : w935068 g M) :
    w304546 M τ (z + (M : ℂ) • w778996 τ p q) c =
      w159408 M τ p z * w304546 M τ z c := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have w119982 : (M : ℂ) • w778996 τ p q =
      w778996 τ (fun j => (M : ℤ) * p j) (fun j => (M : ℤ) * q j) := by
    ext k
    simp only [w778996, Pi.smul_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
      smul_eq_mul]
    push_cast
    rw [mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [w119982, w925158 g M τ z _ _ c hτ]
  have h1 : ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / M) =
      ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ z) + ((∑ j, p j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) := by
    simp only [dotProduct, mul_add, Finset.sum_add_distrib]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have h2 : ((fun j => ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ fun j => (((M : ℤ) * q j : ℤ) : ℂ)) =
      ((∑ j, ((c.1 j : ℕ) : ℤ) * q j : ℤ) : ℂ) := by
    simp only [dotProduct]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have key : ∀ (a X : ℂ) (n₁ n₂ : ℤ), exp (a - 2 * Real.pi * I * (X + n₁) + 2 * Real.pi * I * n₂) =
      exp (a - 2 * Real.pi * I * X) := by
    intro a X n₁ n₂
    rw [show a - 2 * Real.pi * I * (X + n₁) + 2 * Real.pi * I * n₂ =
        (a - 2 * Real.pi * I * X) + ((n₂ - n₁ : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; ring,
      exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  rw [h1, h2, key]
  rfl

private lemma w884022 {ι : Type} [DecidableEq ι] {γ : Matrix ι ι ℤ}
    (h : w823174 (M * 2) γ) : w823174 M γ :=
  fun i j => dvd_trans (by push_cast; exact Dvd.intro 2 rfl) (h i j)

theorem w326800 (hB : w906586)
    (hE : w533939) (w922230 : w262013) (w147258 : w637888)
    (w776756 : w861045) (hInj : w533293) (w513829 : w364802)
    (hT : w346288) (hC : w712227)
    (hV : w343133) (hS : w502277) :
    w882390 := by
  intro g
  obtain ⟨K₁, hK₁, hN⟩ := w813122 hB hE w922230 w147258 w776756 hInj w513829 g
  obtain ⟨K₂, hK₂, hT'⟩ := hT g 2 le_rfl
  obtain ⟨K₃, hK₃, hS'⟩ := hS g
  refine ⟨2 * K₁ * K₂ * K₃, by positivity,
    fun M hM w157548 I τ₁ τ₂ z₁ z₂ s₁ t₁ s₂ t₂ h₁ h₂ heq => ?_⟩
  have h2 : 2 ∣ M := dvd_trans ⟨K₁ * K₂ * K₃, by ring⟩ w157548
  have hM2 : 2 ≤ M := Nat.le_of_dvd hM h2
  have hs : ∀ c, s₁ * w667951 M τ₁ c = s₂ * w667951 M τ₂ c := fun c => by
    simpa [w011706, w453003] using congrFun heq (Sum.inl c)
  have ht : ∀ c, t₁ * w304546 M τ₁ z₁ c = t₂ * w304546 M τ₂ z₂ c := fun c => by
    simpa [w011706] using congrFun heq (Sum.inr c)
  let c₀ : w935068 g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  have w532567 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → ∃ c, w667951 M τ c ≠ 0 :=
    fun τ hτ =>
    (hC g 2 M τ c₀ le_rfl hM h2 hτ).imp fun _ h => h.2
  have w990265 : ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), w137641 τ →
      ∃ c, w304546 M τ z c ≠ 0 := by
    intro τ z hτ
    by_contra hcon
    simp only [not_exists, ne_eq, not_not] at hcon
    exact hV g M τ z hM2 hτ (funext fun c => by simpa [w352600] using hcon c)
  by_cases hs₁ : s₁ = 0
  · have hs₂ : s₂ = 0 := by
      obtain ⟨c, hc⟩ := w532567 τ₂ h₂
      have := hs c
      rw [hs₁, zero_mul] at this
      exact (mul_eq_zero.mp this.symm).resolve_right hc
    simp [hs₁, hs₂]
  by_cases hs₂ : s₂ = 0
  · obtain ⟨c, hc⟩ := w532567 τ₁ h₁
    have := hs c
    rw [hs₂, zero_mul] at this
    exact absurd ((mul_eq_zero.mp this).resolve_right hc) hs₁
  by_cases ht₁ : t₁ = 0
  · have ht₂ : t₂ = 0 := by
      obtain ⟨c, hc⟩ := w990265 τ₂ z₂ h₂
      have := ht c
      rw [ht₁, zero_mul] at this
      exact (mul_eq_zero.mp this.symm).resolve_right hc
    simp [ht₁, ht₂]
  by_cases ht₂ : t₂ = 0
  · obtain ⟨c, hc⟩ := w990265 τ₁ z₁ h₁
    have := ht c
    rw [ht₂, zero_mul] at this
    exact absurd ((mul_eq_zero.mp this).resolve_right hc) ht₁
  have w347896 : w667951 M τ₂ = (s₁ / s₂) • w667951 M τ₁ := by
    funext c
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hs₂]
    linear_combination (-1 : ℂ) * hs c
  have w031074 : w760747 M τ₁ τ₂ := ⟨s₁ / s₂, div_ne_zero hs₁ hs₂, w347896⟩
  obtain ⟨γ, hγ, hcong, hτ⟩ :=
    hN M hM (dvd_trans ⟨K₂ * K₃, by ring⟩ w157548) τ₁ τ₂ h₁ h₂ w031074
  obtain ⟨ε, w168476, w357381⟩ := hT' M hM (dvd_trans ⟨2 * K₁ * K₃, by ring⟩ w157548) h2 γ hγ hcong
  obtain ⟨A, h, hh, hθ⟩ := w357381 τ₁ h₁
  subst hτ
  have key : ∀ c, h 0 * ε c = s₁ / s₂ := by
    intro c
    obtain ⟨c', w789555, w713276⟩ := hC g 2 M τ₁ c le_rfl hM h2 h₁
    have e₁ := congrFun w347896 c'
    have e₂ := hθ 0 c'
    rw [mulVec_zero] at e₂
    simp only [w667951, Pi.smul_apply, smul_eq_mul] at e₁ w713276
    rw [w168476 c c' w789555]
    apply mul_right_cancel₀ w713276
    rw [← e₁, e₂]
  obtain ⟨u, w428303⟩ : ∃ u : (Fin g → ℂ) → ℂ, u = fun z => h z * (s₁ / s₂ / h 0) := ⟨_, rfl⟩
  have hu : ∀ z c, w304546 M (w004090 γ τ₁) (A *ᵥ z) c =
      u z * w304546 M τ₁ z c := by
    intro z c
    rw [hθ z c, w428303]
    simp only
    rw [← key c]
    field_simp [hh 0]
  have hu0 : u 0 = s₁ / s₂ := by
    rw [w428303]
    simp only
    field_simp [hh 0]
  have w557112 : (s₁ / s₂) ^ 2 * A.det = 1 := by
    have := hS' M hM (dvd_trans ⟨2 * K₁ * K₂, by ring⟩ w157548) γ hγ
      (w884022 hcong) τ₁ h₁ A u hu
    rwa [hu0] at this
  have hdet' : s₁ ^ 2 * A.det = s₂ ^ 2 := by
    rw [div_pow, div_mul_eq_mul_div, div_eq_one_iff_eq (pow_ne_zero 2 hs₂)] at w557112
    exact w557112
  have hA : A.det ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at w557112
    exact zero_ne_one w557112
  have w769121 : ∀ z, u z ≠ 0 := fun z => w428303 ▸
    mul_ne_zero (hh z) (div_ne_zero (div_ne_zero hs₁ hs₂) (hh 0))
  set w := A⁻¹ *ᵥ z₂ with w032782
  have hw : A *ᵥ w = z₂ := by
    rw [w032782, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA), one_mulVec]
  have w895881 : ∀ c, w304546 M τ₁ w c = (t₁ / (t₂ * u w)) * w304546 M τ₁ z₁ c := by
    intro c
    have e := ht c
    rw [← hw, hu] at e
    field_simp [ht₂, w769121 w]
    linear_combination (-1 : ℂ) * e
  obtain ⟨p, q, hpq⟩ := hInj g M τ₁ z₁ w hM2 h₁
    ⟨t₁ / (t₂ * u w), div_ne_zero ht₁ (mul_ne_zero ht₂ (w769121 w)),
      funext fun c => by simpa [w352600] using w895881 c⟩
  have w119982 : ∀ z c, w304546 M τ₁ (1 *ᵥ z + (M : ℂ) • w778996 τ₁ p q) c =
      w159408 M τ₁ p z * w304546 M τ₁ z c := by
    intro z c
    rw [one_mulVec]
    exact w251625 h₁.1 hM p q z c
  have hud : DifferentiableAt ℂ u w := by
    obtain ⟨c, hc⟩ := w990265 τ₁ w h₁
    have w794449 := w429382.w093723 h₁.2 c
    have w703019 := w429382.w093723 h₂.2 c
    have w000881 : ∀ᶠ z in nhds w, w304546 M τ₁ z c ≠ 0 :=
      (w794449 w).continuousAt.eventually_ne hc
    have hq : DifferentiableAt ℂ (fun z => w304546 M (w004090 γ τ₁) (A *ᵥ z) c *
        (w304546 M τ₁ z c)⁻¹) w := by
      have ha : DifferentiableAt ℂ
          (fun z => w304546 M (w004090 γ τ₁) (A *ᵥ z + 0) c) w :=
        (w703019 _).comp w (w619146 A 0 w).differentiableAt
      simp only [add_zero] at ha
      exact ha.mul ((w794449 w).inv hc)
    refine hq.congr_of_eventuallyEq ?_
    filter_upwards [w000881] with z hz
    rw [hu z c, mul_inv_cancel_right₀ hz]
  have w585370 := w039665 h₁ h₂ A 0 u w hud (fun z c => by rw [add_zero]; exact hu z c) I
  have w153466 := w039665 h₁ h₁ 1 ((M : ℂ) • w778996 τ₁ p q) _ z₁
    ((w265421 M τ₁ p) z₁) w119982 I
  rw [add_zero, hw] at w585370
  rw [one_mulVec, ← hpq, det_one, mul_one] at w153466
  have ht' : t₁ = t₂ * u w * w159408 M τ₁ p z₁ := by
    obtain ⟨c, hc⟩ := w990265 τ₁ z₁ h₁
    have e := ht c
    have e2 : w304546 M τ₁ w c = w159408 M τ₁ p z₁ * w304546 M τ₁ z₁ c := by
      rw [hpq]
      exact w251625 h₁.1 hM p q z₁ c
    rw [← hw, hu, e2] at e
    apply mul_right_cancel₀ hc
    linear_combination e
  rw [ht']
  linear_combination (t₂ ^ (g + 1) * w938599 M (w004090 γ τ₁) z₂ I) * hdet' -
    (t₂ ^ (g + 1) * s₁ ^ 2) * w585370 - (t₂ ^ (g + 1) * s₁ ^ 2 * u w ^ (g + 1)) * w153466

end w439130.w611278
