module
public import P.M69478
public import P.M44089

@[expose] public section

noncomputable section

namespace w439130.v262029.v131027

open w351061 w387988 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

namespace w624464

variable {F : Type} [Field F] [NumberField F]

theorem v230108 {K : Type} [Field K] (σ : K →+* ℂ) :
    ∃ ι : AlgebraicClosure K →+* ℂ, ∀ a, ι (algebraMap K _ a) = σ a := by
  let _ := σ.toAlgebra
  exact ⟨(IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ).toRingHom,
    fun a ↦ (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ).commutes a⟩

theorem w950979 (W : WeierstrassCurve F) (φ : F →+* ℂ) :
    1728 * φ W.Δ = φ W.c₄ ^ 3 - φ W.c₆ ^ 2 := by
  have h := congrArg φ W.c_relation
  simpa [map_ofNat] using h

theorem w536339 (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (φ : F →+* ℂ) :
    φ W.c₄ ^ 3 ≠ φ W.c₆ ^ 2 := by
  intro h
  have h1 := w950979 W φ
  rw [h, sub_self, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · norm_num at h1
  · exact hΔ ((map_eq_zero φ).1 h1)

theorem w547951 (W : WeierstrassCurve F) (φ : F →+* ℂ) :
    φ (w420111 W) = 1728 * φ W.c₄ ^ 3 / (φ W.c₄ ^ 3 - φ W.c₆ ^ 2) := by
  rw [← w950979, w420111, map_div₀, map_pow, mul_div_mul_left _ _ (by norm_num : (1728 : ℂ) ≠ 0)]

theorem w943184 (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (φ : F →+* ℂ) (τ : ℍ)
    (μ : ℂ) (hM : w556194 (φ W.c₄) (φ W.c₆) τ μ) :
    φ (w420111 W) * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 := by
  obtain ⟨hμ, h4, w911673⟩ := hM
  have hD : φ W.Δ = μ ^ 12 * ModularForm.discriminant τ := by
    have h1 := w950979 W φ
    rw [h4, w911673, ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq] at *
    linear_combination h1 / 1728
  have w870431 : φ W.Δ ≠ 0 := (map_ne_zero φ).2 hΔ
  have hd : ModularForm.discriminant τ ≠ 0 := by
    intro h; rw [h, mul_zero] at hD; exact w870431 hD
  rw [w420111, map_div₀, map_pow, hD, h4]
  field_simp

theorem w726901 (w : HeightOneSpectrum (𝓞 F)) {p : ℕ} (hp : p.Prime)
    (w573381 : w.valuation F (p : F) < 1) : w698702 w (p : F) ≤ finrank ℚ F := by
  rw [w439130.w290523.w945044.w296757 F w p hp w573381]
  have := w439130.w290523.w945044.w526365.w585164 w hp w573381
  have : Fact p.Prime := ⟨hp⟩
  have : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hp)
  let _ : Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 F)) := Fintype.ofFinite _
  have hsum := Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p : ℤ)}) (𝓞 F)
  rw [NumberField.RingOfIntegers.rank] at hsum
  have hle : w.asIdeal.ramificationIdx ℤ * w.asIdeal.inertiaDeg ℤ ≤ finrank ℚ F := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 F) ↦
      P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ (⟨w.asIdeal, w.isPrime, inferInstance⟩ : (Ideal.span {(p : ℤ)}).primesOver (𝓞 F)))
  have hf : 0 < w.asIdeal.inertiaDeg ℤ := Ideal.inertiaDeg_pos _ ℤ
  have : w.asIdeal.ramificationIdx ℤ ≤ finrank ℚ F := le_trans (Nat.le_mul_of_pos_right _ hf) hle
  exact_mod_cast this

theorem w038942 {x : F} (h : ∀ w : HeightOneSpectrum (𝓞 F), w.valuation F x ≤ 1)
    (v : FinitePlace F) : v x ≤ 1 := by
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply, FinitePlace.norm_embedding,
    HeightOneSpectrum.adicAbv_def]
  exact_mod_cast (WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal _)).2 (h _)

theorem w482676 (w969528 : w087692) (W : WeierstrassCurve F) {p : ℕ}
    (w : HeightOneSpectrum (𝓞 F)) (hΔ : W.Δ ≠ 0) (hp : p.Prime) (w739633 : 20 ≤ p)
    (hd : 2 * finrank ℚ F + 1 < p) (hN : w158996 W p)
    (hj : 1 < w.valuation F (w420111 W)) (w573381 : w.valuation F (p : F) ≠ 1) : False := by
  have hle : w.valuation F (p : F) ≤ 1 := by
    simpa using w.valuation_le_one (K := F) (p : 𝓞 F)
  have hlt := lt_of_le_of_ne hle w573381
  have h1 := w969528 F W p w hΔ hp w739633 hd hN hlt
  have h2 := w726901 w hp hlt
  have h3 : w698702 w (w420111 W) ≤ -1 := by
    have h0 : w.valuation F (w420111 W) ≠ 0 := ne_of_gt (lt_trans zero_lt_one hj)
    have h4 := (WithZero.log_lt_log one_ne_zero h0).2 hj
    rw [WithZero.log_one] at h4
    unfold w698702
    omega
  have hp2 : (20 : ℤ) ≤ p := by exact_mod_cast w739633
  have hd' : 2 * (finrank ℚ F : ℤ) + 1 < p := by exact_mod_cast hd
  have hP : (0 : ℤ) ≤ (p : ℤ) ^ 2 - 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h3 hP]

theorem w161048 {x : F} {M : ℝ} (hfin : ∀ w : HeightOneSpectrum (𝓞 F), w.valuation F x ≤ 1)
    (hinf : ∀ σ : F →+* ℂ, log (max 1 ‖σ x‖) ≤ M) : ht x ≤ M := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hf : ∑ᶠ v : FinitePlace F, log⁺ (v x) = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun v ↦ (posLog_eq_zero_iff _).2 (by
      rw [abs_of_nonneg (apply_nonneg _ _)]; exact w038942 hfin v)
  have hi : ∑ v : InfinitePlace F, (v.mult : ℝ) * log⁺ (v x) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * M := by
    refine Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [posLog_eq_log_max_one (apply_nonneg _ _), ← InfinitePlace.norm_embedding_eq]
    exact hinf _
  have hsum : ∑ v : InfinitePlace F, (v.mult : ℝ) * M = finrank ℚ F * M := by
    rw [← Finset.sum_mul, ← InfinitePlace.sum_mult_eq]
    push_cast
    rfl
  unfold ht
  rw [NumberField.logHeight₁_eq, hf, add_zero, div_le_iff₀ hd, mul_comm]
  exact hi.trans hsum.le

private def w008360 (m : ℕ) : ℕ := 2 ^ m

private theorem w084723 (m : ℕ) (h : 16 ≤ m) : (2 : ℕ) ^ 16 ≤ w008360 m :=
  Nat.pow_le_pow_right (by norm_num) h

theorem w904452 : (2 : ℕ) ^ 16 ≤ w336002 := w084723 (2 ^ 160) (by norm_num)

theorem w242060 {p : ℕ} (hp : w336002 ≤ p) : 8 ≤ log p := by
  have w306891 : (2 : ℝ) ^ 16 ≤ p := by
    exact_mod_cast w904452.trans hp
  have h := Real.log_le_log (by positivity) w306891
  rw [Real.log_pow] at h
  have := Real.log_two_gt_d9
  push_cast at h
  linarith

theorem w858197 {p : ℕ} (hp : w336002 ≤ p) : 20 ≤ p := by
  have := w904452
  omega

theorem w785402 {L : ℝ} (hL : 8 ≤ L) : 7 * L ^ 20 + 100 ≤ L ^ 21 := by
  have h1 : (100 : ℝ) ≤ L ^ 20 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL 20)
  have h2 : 8 * L ^ 20 ≤ L * L ^ 20 := mul_le_mul_of_nonneg_right hL (by positivity)
  have h3 : L ^ 21 = L * L ^ 20 := by ring
  linarith

theorem w661790 {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) :
    ρ (-1) * ρ (-1) = 1 := by
  rw [← map_mul]; simp

theorem w917472 {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (g : SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) (c : ℂ) (x : Fin 3 → ZMod p) :
    w849359 ρ g (fun y ↦ φ y * c) x = w849359 ρ g φ x * c := by
  simp only [w849359, Finset.sum_mul, mul_assoc]

theorem w017991 {p n s k : ℕ} [Fact p.Prime] (hMod : w308295) {κ : (Fin 3 → ℤ) → ℤ}
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (w739633 : 20 ≤ p) (hT : w629690 p n s k)
    (hS : w787283 n κ) (hW : w106290 ρ) (τ : ℍ) :
    w849359 ρ (-1) (w453003 κ τ) = w453003 κ τ := by
  have hk : Even k := by
    rcases hT.2.2 with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> decide
  funext x
  have h := (hMod p n s k κ ρ w739633 hT hS hW).1 (-1) τ x
  have hη : ModularForm.eta τ ^ s ≠ 0 := pow_ne_zero _ (ModularForm.eta_ne_zero τ.2)
  have hl : ((fun τ ↦ w349535 κ s τ x) ∣[(k : ℤ)] (-1 : SL(2, ℤ))) τ = w349535 κ s τ x := by
    have hd : denom (SpecialLinearGroup.toGL (-1 : SL(2, ℤ))) (τ : ℂ) = -1 := by
      simp [denom, SpecialLinearGroup.toGL]
    have hz : (-1 : ℂ) ^ (-(k : ℤ)) = 1 := by
      rw [_root_.zpow_neg, zpow_natCast, hk.neg_one_pow, inv_one]
    rw [ModularForm.SL_slash_apply, hd, ModularGroup.SL_neg_smul, one_smul, hz, mul_one]
  have hm : SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (-1 : SL(2, ℤ)) = -1 := by
    ext i j; simp
  rw [hl, hm] at h
  have h' := w917472 ρ (-1) (w453003 κ τ) (ModularForm.eta τ ^ s) x
  have h'' : w453003 κ τ x * ModularForm.eta τ ^ s =
      w849359 ρ (-1) (w453003 κ τ) x * ModularForm.eta τ ^ s := by
    rw [← h']; exact h
  exact (mul_right_cancel₀ hη h'').symm

end w624464

open w624464 in
theorem w576248 : w624464 := by
  intro w674138 w969528 w660189 hMod w112154 F _ _ W p n s k _ κ ρ hΔ w285666 hd hN hT hS hW
  have w739633 := w858197 w285666
  have hp : p.Prime := Fact.out
  by_cases w937357 : ∃ w : HeightOneSpectrum (𝓞 F), 1 < w.valuation F (w420111 W)
  · obtain ⟨w, hw⟩ := w937357
    by_cases w573381 : w.valuation F (p : F) = 1
    · right
      obtain ⟨ι, -⟩ := v230108 (Classical.arbitrary (InfinitePlace F)).embedding
      obtain ⟨τ, μ, hτ, hM, -, -⟩ := hMod (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆))
        (w536339 W hΔ (ι.comp (algebraMap F _)))
      exact ⟨ι, τ, μ, hτ, hM, fun J w513829 ↦ w674138 p n s k κ ρ J F (ι.comp (algebraMap F _)) (w420111 W) τ w
        w285666 hT hS hW w513829 (w943184 W hΔ (ι.comp (algebraMap F _)) τ μ hM) hw w573381⟩
    · exact (w482676 w969528 W w hΔ hp w739633 hd hN hw w573381).elim
  · push Not at w937357
    by_cases w740289 : ∀ σ : F →+* ℂ, log (max 1 ‖σ (w420111 W)‖) ≤ 7 * log p ^ 20 + 100
    · exact Or.inl ((w161048 w937357 w740289).trans (w785402 (w242060 w285666)))
    · right
      push Not at w740289
      obtain ⟨σ, hσ⟩ := w740289
      obtain ⟨ι, hι⟩ := v230108 σ
      obtain ⟨τ, μ, hτ, hM, -, w463900⟩ := hMod (σ W.c₄) (σ W.c₆) (w536339 W hΔ σ)
      rw [← w547951] at w463900
      have w588651 : log p ^ 20 ≤ τ.im := by linarith
      refine ⟨ι, τ, μ, hτ, by rw [hι, hι]; exact hM, fun J w513829 ↦ ?_⟩
      exact w660189 p n κ ρ J τ w285666 hT.1 hS hW (w661790 ρ) (w017991 w112154 w739633 hT hS hW τ)
        w513829 hτ w588651

end w439130.v262029.v131027
