import P.M20963

set_option autoImplicit false
open w399838.w020585 (w856897 w314287 w255117 w654380 w122821 w388578 w443216)
variable {R₀ : ℕ} (B₀ : w399838.w524132 R₀)

section

set_option autoImplicit false
noncomputable section
namespace w581521.R
open Matrix w810138
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ}
theorem w564153 {κ : Type} [Fintype κ] [DecidableEq κ] {c C : ℝ} (H : w399838.w020585.w971958 κ c C) : w399838.w020585.w840906 κ c C := by
  intro Q A P P' χ ν e w d s h0 t
  have e1 : w163463 P * w163463 P' = 1 := by rw [← w064204, e]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have e2 : ∀ X, w163463 P * (w163463 P' * X) = X := fun X => by rw [← mul_assoc, e1, one_mul]
  have w694113 : ∀ X, (w163463 P')ᵀ * ((w163463 P)ᵀ * X) = X := fun X => by rw [← mul_assoc, ← transpose_mul, e1, transpose_one, one_mul]
  have u : IsUnit ((w163463 P)ᵀ * Q * w163463 P).det := by
    have := isUnit_det_of_right_inverse e1
    rw [det_mul, det_mul, det_transpose]; exact (this.mul d.isUnit).mul this
  have s' : (w163463 (P' * A * P))ᵀ * ((w163463 P)ᵀ * Q * w163463 P) = (w163463 P)ᵀ * Q * w163463 P * w163463 (P' * A * P) := by
    simp only [w064204, transpose_mul, mul_assoc, e2, w694113]
    rw [← mul_assoc _ Q, s, mul_assoc]
  refine H _ χ ν {P' * A * P} w h0 (fun _ h => ?_) _ rfl (Submodule.subset_span ⟨_, rfl, ?_⟩)
  · rw [h, s', trace_mul_comm, mul_assoc _ _ (w163463 (P' * A * P)), nonsing_inv_mul_cancel_left _ _ u]
    simp only [w064204, mul_assoc, e2]
    rwa [trace_mul_comm, mul_assoc, mul_assoc, e1, mul_one]
  · rw [mul_assoc _⁻¹, s', nonsing_inv_mul_cancel_left _ _ u]
end w581521.R
end
end
section

set_option autoImplicit false
noncomputable section
namespace w581521.w418758
open Matrix Complex w810138 w810138.w645496 IntermediateField
variable {g : ℕ}
open w230523 in
theorem w464987 (w079641 : v972529) (w560602 : w347176) (d : w514288) (c2 : w230523.w817818) {g M : ℕ} {c₁ : ℝ} {𝒯 : _} (hM : 0 < M) (w258653 : 4 ∣ M) (B : Base g M c₁ 𝒯)
    (a1 : w818897 g M) : ∀ (τ : w300491 g) k σ, w231743 M k τ → v050344 k σ → ∃ u, w180751 σ τ τ u ∧ w810138.w217070 M (u M) 1 := by
  intro τ k σ hk hσ
  obtain ⟨τ', u, mk, l, hu, hl⟩ := a1 σ τ hk.1
  have z : IsPrimitiveRoot (ex (1 / (2 * M ^ 2))) (2 * M ^ 2) := by
    exact_mod_cast w922891 (n := 2 * M ^ 2) (by positivity)
  rw [hσ _ (w414807 hM hk.2.2.1 ((z.pow_eq_one_iff_dvd _).2 ⟨4, by ring⟩)), w416358] at hl
  have dl := (z.zpow_eq_one_iff_dvd (l - 1)).1 (by
    rw [zpow_sub_one₀ (z.ne_zero (by positivity)), ← hl, mul_inv_cancel₀ (z.ne_zero (by positivity))])
  have u1 : w810138.w217070 (2 * M ^ 2) (u (2 * M ^ 2)) 1 := by
    rw [hu, ← fromBlocks_one]
    rintro (i | i) (j | j)
    · exact (dl.mul_right ((1 : Matrix _ _ ℤ) i j)).trans (dvd_of_eq (sub_one_mul _ _))
    all_goals simp [-fromBlocks_one]
  obtain ⟨κ, w269957, h⟩ := mk.val
  replace h : ∀ c, σ (w814753 M τ c) = κ * w814753 M τ' c := fun c => by
    have p := (c2 _ _ _ _ ((d g).2 τ' mk.tgt).1).1 M hM 0
    rw [w540329] at p
    rw [w991726 d hk.1, w991726 d mk.tgt, ← w698239 d hk.1, h M _ (by positivity) dvd_rfl, w698239 d mk.tgt, ← p, ← p]
    obtain ⟨m, hm⟩ := w230523.w343131.1 u1
    congr 2
    ext i
    rw [hm, add_mulVec, smul_mulVec, one_mulVec, v040221, v040221, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
      Int.cast_mul, Int.cast_natCast (2 * M ^ 2), ZMod.natCast_self, zero_mul, add_zero]
  obtain ⟨T, hT, w744651⟩ := B.w344779 τ hk.1
  obtain ⟨c₀, hc⟩ := Finset.card_pos.1 (B.card T hT ▸ (by positivity) : 0 < T.card)
  have n0 := Finset.prod_ne_zero_iff.1 w744651 c₀ hc
  have n1 := (map_ne_zero σ).2 n0
  obtain ⟨γ, hγ, rfl⟩ := B.sep τ' mk.tgt τ hk.1 ⟨κ * w814753 M τ c₀ / σ (w814753 M τ c₀), div_ne_zero (mul_ne_zero w269957 n0) n1, funext fun c => by
    have := hσ _ (hk.2.2.2 c₀ c)
    rw [v455516, map_div₀, h c, div_eq_div_iff n1 n0] at this
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -this⟩
  have w545248 := (B.w602365 γ hγ).imp (w628060 (w258653.mul_left 2)) (w628060 (w258653.mul_left 2))
  have w485701 : M ∣ 2 * M ^ 2 := (dvd_pow_self M two_ne_zero).mul_left 2
  have u4 := (w205267.1 (mk.w555095 M _ (by positivity) w485701)).trans (w205267.1 (w628060 w485701 u1))
  have m1 := (w560602 g).1 σ _ _ _ _ _ _ mk ((w560602 g).2 γ τ' mk.tgt w545248)
  obtain e | e := (B.w602365 γ hγ).imp (w628060 (Dvd.intro_left 2 rfl)) (w628060 (Dvd.intro_left 2 rfl))
  · exact ⟨_, m1, by simpa only [w205267, map_mul, u4, map_one, mul_one] using e⟩
  · have w066881 := (w560602 g).2 ⟨-1, SymplecticGroup.neg_mem (one_mem _)⟩ _ hk.1 (.inr (w205267.2 rfl))
    rw [(w079641 g).1 (Subtype.val (⟨-1, _⟩ : w467740 g)), show v886128 (-1 : v460876 g ℤ) = -1 from (w589972 _).trans (congrArg _ w005516),
      ((w079641 g).2.2.1 _).2] at w066881
    exact ⟨_, (w560602 g).1 σ _ _ _ _ _ _ m1 w066881, by
      simp only [w205267, map_mul, u4, w205267.1 e, map_one, map_neg, mul_one, neg_mul_neg]⟩
end w581521.w418758
end
end
section

set_option autoImplicit false
noncomputable section
namespace w581521.w418758.w307310
open Matrix
open w810138 (v460876 w300491 w613553 ex v886128)
theorem w707451 {g M : ℕ} (hM : 0 < M) (d3 : 3 ∣ M) (H : w810138.w818897 g M) : w399838.w020585.w425146 g (ex (1 / (2 * M ^ 2))) := by
  have n0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  refine ⟨IsIntegral.of_pow (n := 2 * M ^ 2) (by positivity) ?_, fun σ s τ t => ?_⟩
  · have : ((2 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (1 / (2 * M ^ 2))) = 2 * Real.pi * Complex.I := by
      push_cast; field_simp
    rw [ex, ← Complex.exp_nat_mul, this, Complex.exp_two_pi_mul_I]; exact isIntegral_one
  obtain ⟨τ', v, m, k, e1, e2⟩ := H σ τ t
  rw [s, ex, ex, Complex.exp_eq_exp_iff_exists_int] at e2
  obtain ⟨j, e2⟩ := e2
  have w694113 : (1 : ℂ) = k + j * (2 * M ^ 2) := by
    have := mul_left_cancel₀ Complex.two_pi_I_ne_zero
      (e2.trans (show _ = 2 * Real.pi * Complex.I * (k / (2 * M ^ 2) + j) by ring))
    field_simp at this; linear_combination this
  have w033666 : (1 : ℤ) = k + j * (2 * M ^ 2) := by exact_mod_cast w694113
  refine ⟨τ', v, m, fun a b => ?_⟩
  have c := m.w555095 3 (2 * M ^ 2) (by positivity) (Dvd.dvd.mul_left (dvd_pow d3 two_ne_zero) 2) a b
  obtain ⟨r, rfl⟩ := d3
  have d : (3 : ℤ) ∣ k - 1 := ⟨-(j * 6 * r ^ 2), by push_cast at w033666; linear_combination -w033666⟩
  have : ((3 : ℕ) : ℤ) ∣ (fromBlocks (k • 1) 0 0 1 - 1 : v460876 g ℤ) a b := by
    rcases a with a | a <;> rcases b with b | b
    · by_cases h : a = b
      · subst h; simpa only [Matrix.sub_apply, fromBlocks_apply₁₁, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, Nat.cast_ofNat] using d
      · simp only [Matrix.sub_apply, fromBlocks_apply₁₁, Matrix.smul_apply, one_apply_ne h, one_apply_ne (Sum.inl_injective.ne h), smul_zero, sub_zero, dvd_zero]
    all_goals simp [one_apply]
  rw [e1] at c
  simpa only [Matrix.sub_apply, sub_add_sub_cancel] using dvd_add c this
end w581521.w418758.w307310
end
end
include B₀
section

set_option autoImplicit false
noncomputable section
namespace w581521.w418758
open Matrix w810138 w810138.w994896
open scoped Kronecker
variable {g : ℕ}
theorem w636680 (l1 : v804937) (w079641 : v972529) (w624511 : w831177) {g : ℕ} (z₀ : w399838.w020585.w421579 g R₀) : w856897 20 R₀ (w399838.w020585.w642421 g) := by
  obtain ⟨c₀, c₁, c₂, C, ⟨c0, red⟩, ⟨c1, w886459⟩, ⟨c2, s1⟩, w537118, hA⟩ := z₀.red
  have w915672 := lt_min c1 c2
  replace w537118 := w581521.R.w564153 w537118
  have io := z₀.io
  obtain ⟨A, hA, w604354⟩ : ∃ A : ℕ, C ≤ A ∧ A ≤ R₀ := ⟨_, hA, le_rfl⟩
  obtain ⟨c, hc, w246440⟩ : ∃ c, (∀ x : ℕ, ((2 * (A * (x * (x * Fintype.card (w613553 g × w613553 g)) + 1)) + 1) ^ Fintype.card (w613553 g × w613553 g)) ^
      Fintype.card (w613553 g × w613553 g) ≤ (x + 2) ^ c) ∧ c ≤ w399838.A 20 R₀ :=
    ⟨_, fun x => w122821 (w122821 (w255117 (w654380 (w443216 2) (w654380 (w443216 A) (w255117 (w654380 w388578 (w654380 w388578 (w443216 _))) (w443216 1)))) (w443216 1)) _) _, by
      rw [Fintype.card_prod]; exact (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | with_reducible (first | apply w399838.w693945.ad B₀ | apply w399838.w693945.v665522 B₀ | apply w399838.w693945.w857491 B₀ | apply w399838.w693945.w249014 B₀ | apply w399838.w020585.v662648) | exact w399838.w693945.w220534 B₀ (by decide))⟩
  refine ⟨c, w246440, fun δ d0 τ₁ h₁ => ?_⟩
  obtain ⟨γ₁, r₁⟩ := red τ₁ h₁
  suffices H : w775528 _ fun τ => v354052 c₀ τ ∧ w367322 δ (w810138.v089970 γ₁.1 τ₁) τ by
    obtain ⟨F, a, b⟩ := H
    exact ⟨F, a.trans (hc δ), fun τ₂ h₂ i => (red τ₂ h₂).imp fun γ r => b _ ⟨r, i.v089970 w079641 h₁ h₂ _ _⟩⟩
  generalize w810138.v089970 γ₁.1 τ₁ = τ₁ at r₁
  generalize hX : A * (δ * (δ * Fintype.card (w613553 g × w613553 g)) + 1) = X
  have : ∀ τ, v354052 c₀ τ ∧ w367322 δ τ₁ τ → ∃ M : Matrix (w613553 g × w613553 g) (w613553 g × w613553 g) ℤ, (∀ p q, M p q ∈ Finset.Icc (-X : ℤ) X) ∧
      (∀ T w, w163463 M *ᵥ w = w340883 T → T * w040329 τ₁ = w040329 τ * T) ∧ ∃ φ w, IsUnit φ ∧ w163463 M *ᵥ w = w340883 φ := by
    rintro τ ⟨r, 𝔞, ⟨φ₀, a, u⟩, b, e⟩
    choose φ e1 e2 w694113 using fun q : w613553 g × w613553 g => e (w622489 (single q.1 q.2 1)) (w108499 _)
    choose Z w512847 using fun q => (e2 q).ex
    obtain ⟨P, hP⟩ : ∃ P : Matrix (w613553 g × w613553 g) (w613553 g × w613553 g) ℝ, P = Matrix.of fun p q => w340883 (w342685 ℝ (φ q)) p := ⟨_, rfl⟩
    have m1 : w163463 (Matrix.of fun p q : w613553 g × w613553 g => Z q p.1 p.2) = (δ : ℝ) • P := by
      ext p q
      simpa [w163463, w622489, hP, w340883] using congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun (w512847 q) p.1) p.2)
    have p1 := ((l1 g).1 _ r₁.1).2.2.1
    have w := ((w624511 _ (w613553 g) _ _ _ w915672 ((w624511 _ (w613553 g) _ _ _ c1 (w886459 τ r).1).1 _ w915672 (min_le_left _ _))).2 _ _
      ((w624511 _ (w613553 g) _ _ _ c2 (s1 _ _ (w886459 τ₁ r₁).1).2).1 _ w915672 (min_le_right _ _))).1
    have w076372 := ((l1 g).1 _ r.1).2.2.1.kronecker p1.inv
    have k : ∀ ψ ∈ 𝔞, w340883 (w342685 ℝ ψ) ᵥ* (w814766 τ ⊗ₖ (w814766 τ₁)⁻¹ * P) = w340883 (w342685 ℝ ψ) ᵥ* (w814766 τ ⊗ₖ (w814766 τ₁)⁻¹) := fun ψ m => funext fun q => by
      have := w983309 p1 (w404164 l1 r₁.1 r.1 (b ψ m))
      rw [hP]
      refine (this (w342685 ℝ (φ q))).trans ?_
      rw [← w762776, ← map_mul, w012431, w694113 q ψ m, ← w012431, map_mul, w762776, ← this,
        show w340883 (w342685 ℝ (w622489 (single q.1 q.2 1))) = Pi.single q 1 by
          ext p
          by_cases o : q = p
          · subst o; simp [w340883, w622489]
          · have n : ¬(q.1 = p.1 ∧ q.2 = p.2) := fun k => o (Prod.ext k.1 k.2)
            simp [w340883, w622489, single_apply, n, Pi.single_eq_of_ne' o], mulVec_single_one]
      rfl
    generalize w814766 τ ⊗ₖ (w814766 τ₁)⁻¹ = G at w w076372 k
    have s : Gᵀ = G := w076372.1
    have w456038 : Pᵀ * (G * P) = Pᵀ * G := Matrix.ext fun p q => by
      have := congrFun (k _ (e1 p)) q
      rw [hP] at this ⊢; exact this
    have w475049 : Pᵀ * G = G * P := by
      have := congrArg transpose w456038
      rwa [transpose_mul, transpose_mul, transpose_transpose, s, mul_assoc, w456038, transpose_mul, s, transpose_transpose] at this
    obtain ⟨j, w630743, w367541⟩ := w581521.R.w075301 (w076372.isUnit.mul_left_cancel (by rw [← mul_assoc, ← w475049, mul_assoc, w456038]) : P * P = P)
    have w303567 : P * P = P := w076372.isUnit.mul_left_cancel (by rw [← mul_assoc, ← w475049, mul_assoc, w456038])
    have d1 : (δ : ℝ) ≠ 0 := by positivity
    refine ⟨Matrix.of fun p q => Z q p.1 p.2, fun p q => Finset.mem_Icc.2 (abs_le.1 ?_), fun T v h => ?_, _,
      (δ : ℝ)⁻¹ • w340883 (w342685 ℝ φ₀), u.map (w342685 ℝ), ?_⟩
    · have := w537118 G _ 1 1 _ (δ * (δ * Fintype.card (w613553 g × w613553 g)) + 1) (one_mul 1) (by simpa [w163463] using w) w076372.det_pos.ne'
        (by rw [m1, transpose_smul, smul_mul_assoc, w475049, mul_smul_comm]) (by positivity) (by
          rw [m1, smul_mul_assoc, mul_smul_comm, w303567, trace_smul, trace_smul, w367541, smul_eq_mul, smul_eq_mul]
          refine le_trans ?_ (le_add_of_nonneg_right zero_le_one); gcongr) p q
      rw [one_mul, mul_one] at this
      rw [← hX]
      exact_mod_cast this.trans (mul_le_mul_of_nonneg_right hA (by positivity))
    · have : T = ∑ q, (δ * v q) • w342685 ℝ (φ q) := Matrix.ext fun a b => (congrFun h (a, b)).symm.trans (by
        simp only [m1, hP, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, of_apply, w340883, smul_eq_mul, mul_right_comm])
      simp only [this, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, b _ (e1 _)]
    · rw [m1, smul_mulVec, mulVec_smul, smul_inv_smul₀ d1]
      have := k φ₀ a
      rw [← w475049, ← vecMul_vecMul, vecMul_transpose] at this
      exact vecMul_injective_of_isUnit w076372.isUnit this
  choose! f f1 f2 w207706 using this
  refine w618912 (w566025 fun _ => w566025 fun _ => ⟨Finset.Icc (-X : ℤ) X, by rw [Int.card_Icc]; omega, fun _ => id⟩) f f1
    fun τ τ' a b e => (l1 g).2.1 a.1.1 b.1.1 ?_
  obtain ⟨φ, w, u, k⟩ := w207706 τ a
  exact u.mul_right_cancel ((f2 τ a φ w k).symm.trans (f2 τ' b φ w (e ▸ k)))
end w581521.w418758
end
end
section

set_option autoImplicit false
noncomputable section
namespace w581521.w418758
open Matrix Complex w810138 w810138.w645496 IntermediateField
variable {g : ℕ}
open w810138.w645496.T in
theorem w521678 (h2 : v972529) (d1 : w514288) (f1 : w230523.w459039) {M : ℕ} {c : ℝ} {𝒯 : _} (b : Base g M c 𝒯) (hM : 0 < M) (m₀ : M ≤ R₀)
    (io : Fintype.card (w613553 g) ≤ R₀) : w856897 9 R₀ (w399838.w020585.w868115 g M) := by
  classical
  have w561542 : 0 < 8 * M ^ 2 := by positivity
  let F := (Finset.univ : Finset (w529675 g M → w529675 g M)) ×ˢ
    Fintype.piFinset fun _ : w529675 g M => Polynomial.nthRootsFinset (8 * M ^ 2) (1 : ℂ)
  refine ⟨F.card, by
    simp only [F, Finset.card_product, Finset.card_univ, Fintype.card_piFinset, Finset.prod_const, Fintype.card_fun,
      Fintype.card_fin, (w143326 hM).card_nthRootsFinset]
    exact (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | with_reducible (first | apply w399838.w693945.ad B₀ | apply w399838.w693945.v665522 B₀ | apply w399838.w693945.w857491 B₀ | apply w399838.w693945.w249014 B₀ | apply w399838.w020585.v662648) | exact w399838.w693945.w220534 B₀ (by decide)), fun τ k S hk hζ H => ?_⟩
  obtain ⟨_, _, -, m, -⟩ := H (RingEquiv.refl ℂ) fun _ _ => rfl
  obtain ⟨k₁, a1, a2, a3, w560602⟩ := f1 k (w529675 g M × w529675 g M) (fun p => v455516 M p.1 τ p.2) ((F ×ˢ S).image
    fun w p => w.1.2 p.2 * w814753 M w.2 (w.1.1 p.2) / (w.1.2 p.1 * w814753 M w.2 (w.1.1 p.1))) fun σ hσ => by
      obtain ⟨τ', u, γ, m, hS⟩ := H σ hσ
      obtain ⟨κ, w269957, v⟩ := m.val
      obtain ⟨π, ζ, w617143, -, w020316⟩ := b.mono γ
      obtain ⟨s, s1, s2⟩ := w020316 τ' m.tgt
      have s0 : s ≠ 0 := fun h => (((h2 g).2.1 γ).2 τ' m.tgt).1 (pow_eq_zero_iff w561542.ne' |>.1 (by
        rw [← s1, h, zero_pow (by positivity)]))
      choose f ξ x1 w838305 using fun c : w529675 g M => shift d1 hM m.tgt (u (2 * M ^ 2) *ᵥ fun i => (c i : ℕ))
      have k : ∀ c, σ (w814753 M τ c) = κ / s * (ξ c / ζ (f c) * w814753 M (w810138.v089970 γ.1 τ') (π (f c))) := fun c => by
        have := v M _ (by positivity) dvd_rfl fun i => (c i : ℕ)
        have z0 : ζ (f c) ≠ 0 := fun h => by simpa [h, hM.ne'] using w617143 (f c)
        rw [w838305] at this
        rw [s2, show σ (w814753 M τ c) = _ from this]
        field_simp
      refine Finset.mem_image.2 ⟨((fun c => π (f c), fun c => ξ c / ζ (f c)), w810138.v089970 γ.1 τ'),
        Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Fintype.mem_piFinset.2 fun c =>
          (Polynomial.mem_nthRootsFinset w561542 _).2 (by rw [div_pow, x1, w617143, div_one])⟩, hS⟩,
        funext fun p => ?_⟩
      rw [v455516, map_div₀, k, k, mul_div_mul_left _ _ (div_ne_zero w269957 s0)]
  exact ⟨k₁, a2, ⟨m.src, a1, a2 hζ, fun c₀ c => w560602 (c₀, c)⟩, a3.trans (Nat.mul_le_mul_left _
    (Finset.card_image_le.trans (Finset.card_product _ _).le))⟩
end w581521.w418758
end
end
section

set_option autoImplicit false
noncomputable section
namespace w581521.w418758
open Matrix Complex w810138 w810138.w645496 IntermediateField
variable {g : ℕ}
theorem w358317 (l1 : v804937) (w079641 : v972529) (w271599 : w514288) (c2 : w230523.w817818) (f1 : w230523.w459039) {g : ℕ} (z₀ : w399838.w020585.w421579 g R₀) : w856897 10 R₀ (w399838.w020585.w339455 g) := by
  obtain ⟨M, m₀, hM, d, ⟨_, 𝒯, b⟩, a1, -⟩ := z₀.w499190
  have d3 : 3 ∣ M := dvd_trans ⟨4, rfl⟩ d
  have w731638 := w464987 w079641 (w994896.w149037 l1 w079641) w271599 c2 hM (dvd_trans ⟨3, rfl⟩ d) b a1
  obtain ⟨C, w246440, w748634⟩ := w521678 B₀ w079641 w271599 f1 b hM m₀ z₀.io
  have w174531 : IsIntegral ℚ _ := ((w143326 hM).isIntegral (by positivity)).tower_top
  have := adjoin.finiteDimensional w174531
  refine ⟨Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C, w399838.w693945.v665522 B₀ ((w399838.w020585.v099498 (w143326 hM) (by positivity)).trans (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | with_reducible (first | apply w399838.w693945.ad B₀ | apply w399838.w693945.v665522 B₀ | apply w399838.w693945.w857491 B₀ | apply w399838.w693945.w249014 B₀ | apply w399838.w020585.v662648) | exact w399838.w693945.w220534 B₀ (by decide))) w246440,
    fun k τ S f h => ?_⟩
  obtain ⟨k₁, a, b, c⟩ := w748634 τ (ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k) S inferInstance (le_sup_left (b := k) (mem_adjoin_simple_self _ _))
    fun σ s => h σ fun a m => s a (le_sup_right (b := k) m)
  refine ⟨k₁, le_sup_right.trans a, b.2.1, c.trans ?_, fun σ s => ?_⟩
  · exact (Nat.mul_le_mul_right _ (finrank_sup_le _ k)).trans (le_of_eq (by ring))
  · obtain ⟨v, x, y⟩ := w731638 τ k₁ σ b s
    exact ⟨v, x, w205267.2 ((w205267.1 (x.w555095 3 M hM d3)).trans (w205267.1 (w628060 d3 y)))⟩
end w581521.w418758
end
end
section

set_option autoImplicit false
noncomputable section
namespace w581521.w418758
open Matrix Complex w810138 w810138.w994896 IntermediateField
open w810138.w645496 (w870640 w231743 w276988 w258983 w143326)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem w580536 {g M : ℕ} (hM : 0 < M) (m₀ : M ≤ R₀) (w748634 : w856897 9 R₀ (w399838.w020585.w868115 g M)) : w856897 10 R₀ fun C => ∀ (k : w870640) (τ : w300491 g),
    FiniteDimensional ℚ k → (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → w339653 σ τ) →
      ∃ k₁, w231743 M k₁ τ ∧ Module.finrank ℚ k₁ ≤ C * Module.finrank ℚ k := by
  obtain ⟨C, w246440, w748634⟩ := w748634
  have w174531 : IsIntegral ℚ _ := ((w143326 hM).isIntegral (by positivity)).tower_top
  have := adjoin.finiteDimensional w174531
  refine ⟨Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C, w399838.w693945.v665522 B₀ ((w399838.w020585.v099498 (w143326 hM) (by positivity)).trans (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | with_reducible (first | apply w399838.w693945.ad B₀ | apply w399838.w693945.v665522 B₀ | apply w399838.w693945.w857491 B₀ | apply w399838.w693945.w249014 B₀ | apply w399838.w020585.v662648) | exact w399838.w693945.w220534 B₀ (by decide))) w246440,
    fun k τ f h => ?_⟩
  obtain ⟨k₁, -, a, b⟩ := w748634 τ (ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k) {τ} inferInstance (le_sup_left (b := k) (mem_adjoin_simple_self _ _))
    fun σ s => by
      obtain ⟨τ', u, γ, x, y⟩ := h σ fun a m => s a (le_sup_right (b := k) m)
      exact ⟨τ', u, γ, x, Finset.mem_singleton.2 y⟩
  refine ⟨k₁, a, b.trans ?_⟩
  rw [Finset.card_singleton, mul_one, mul_right_comm]
  exact Nat.mul_le_mul_right _ (finrank_sup_le _ _)
end w581521.w418758
end
end
section

set_option autoImplicit false
noncomputable section
namespace w581521.w418758
open Matrix Complex w810138 w810138.w994896 IntermediateField
open w810138.w645496 (w870640 w231743 w276988 w258983 w143326)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem w275838 (w079641 : v972529) (w285968 : w129794) (w497427 : w973823) (w485162 : w814132) (w811016 : w753698) (w271599 : w645496.w514288) (f1 : w230523.w459039) {g : ℕ} (z₀ : w399838.w020585.w421579 g R₀) :
    w856897 25 R₀ (w399838.w020585.w013645 g) := by
  obtain ⟨M, m₀, hM, -, ⟨_, 𝒯, w128421⟩, -, a, a₀, b, b₀, w246440⟩ := z₀.w499190
  obtain ⟨C, c₀, dg⟩ := w580536 B₀ hM m₀ (w521678 B₀ w079641 w271599 f1 w128421 hM m₀ z₀.io)
  obtain ⟨e, e₀, w001567⟩ := z₀.w001567
  obtain ⟨c, hc, c₁⟩ : ∃ c, (∀ x : ℕ, ((a * (C * x) ^ b + 2) ^ e + 2) ^ e ≤ (x + 2) ^ c) ∧ c ≤ w399838.A 25 R₀ :=
    ⟨_, fun x => w122821 (w255117 (w122821 (w255117 (w654380 (w443216 a) (w122821 (w654380 (w443216 C) w388578) b)) (w443216 2)) e) (w443216 2)) e, (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | with_reducible (first | apply w399838.w693945.ad B₀ | apply w399838.w693945.v665522 B₀ | apply w399838.w693945.w857491 B₀ | apply w399838.w693945.w249014 B₀ | apply w399838.w020585.v662648) | exact w399838.w693945.w220534 B₀ (by decide))⟩
  refine ⟨c, c₁, fun k τ 𝔩 f s t m => ?_⟩
  obtain ⟨k₁, i, d⟩ := dg k τ f s
  obtain ⟨𝔥, N, h1, h2, h3, h4⟩ := w246440 _ τ i.1 (w202212 i)
  obtain ⟨m1, w066881⟩ := (w285968 g).2.2.2.2 τ i.1
  have n1 := ((w811016 g τ).2.1 _ h1).1
  have w570428 := ((w811016 g τ).2.1 _ m1).1
  have mono : ∀ {x y : Lie g}, x ≤ y → v460018 x τ ⊆ v460018 y τ := fun l _ p =>
    ⟨p.1, Submodule.span_mono (Set.image_mono l) p.2⟩
  have w : v460018 (w810138.v804134 τ) τ = v460018 𝔥 τ := ((((w497427 g _ τ w570428).2.2.2.1 _ n1).2 (mono (w066881 _ h1.2.2))).2 h2.le)
  obtain ⟨w368453, w802905, w538570, w179563, w413218⟩ := (w485162 g 𝔥 τ).1 n1
  obtain ⟨-, p1, p2⟩ := (w485162 g w368453 τ).2 w538570
  obtain ⟨-, w087246, w105579⟩ := (w485162 g 𝔩 τ).2 t
  obtain ⟨N₁, r1, r2⟩ := w001567 𝔥 w368453 τ N n1 w538570.1 w802905 w413218 p1 h3
  obtain ⟨N₂, w080042, w773159⟩ := w001567 w368453 𝔩 τ N₁ w538570.1 t.1 (w105579 _ τ w538570.1 (by rw [w179563, ← w]; exact mono m))
    ((p2 _ τ w570428 (by rw [w179563, w])).trans (w066881 _ (((w285968 g).2.2.1 𝔩 _).2 t.1.2.2))) w087246 r2
  refine ⟨N₂, w080042.trans (le_trans ?_ (hc _)), w773159⟩
  gcongr
  refine r1.trans ?_
  gcongr
  refine h4.trans ?_
  gcongr
end w581521.w418758
end
end
section

set_option autoImplicit false
noncomputable section
namespace w581521.w418758
open Matrix Complex w810138 w810138.w994896
open w810138.w645496 (w870640 w276988 w514288 w458269 w258983)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} (k : w870640) (τ : w300491 g) {N N' : ℕ}
variable {k τ}
theorem w442201 (l1 : v804937) (w079641 : v972529) (w285968 : w129794) (w924829 : w311857) (w497427 : w973823) (w485162 : w814132) (w811016 : w753698) (w599009 : w997614) (a1 : w496287) (w271599 : w514288)
    (c2 : w230523.w817818) (f1 : w230523.w459039) {g : ℕ} (z₀ : w399838.w020585.w421579 g R₀) (z₁ : w399838.w020585.w421579 (w997872 g) R₀) : w856897 30 R₀ (w399838.w020585.w447599 g) := by
  obtain ⟨c, c₀, d1⟩ := w275838 B₀ w079641 w285968 w497427 w485162 w811016 w271599 f1 z₀
  obtain ⟨e, e₀, d2⟩ := w275838 B₀ w079641 w285968 w497427 w485162 w811016 w271599 f1 z₁
  obtain ⟨C, C₀, d3⟩ := w358317 B₀ l1 w079641 w271599 c2 f1 z₀
  obtain ⟨c', hc, c₁⟩ : ∃ c, (∀ x : ℕ, (C * x + 2) ^ e ≤ (x + 2) ^ c) ∧ c ≤ w399838.A 29 R₀ :=
    ⟨_, fun x => w122821 (w255117 (w654380 (w443216 C) w388578) (w443216 2)) e, (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | with_reducible (first | apply w399838.w693945.ad B₀ | apply w399838.w693945.v665522 B₀ | apply w399838.w693945.w857491 B₀ | apply w399838.w693945.w249014 B₀ | apply w399838.w020585.v662648) | exact w399838.w693945.w220534 B₀ (by decide))⟩
  refine ⟨c' + c, (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | with_reducible (first | apply w399838.w693945.ad B₀ | apply w399838.w693945.v665522 B₀ | apply w399838.w693945.w857491 B₀ | apply w399838.w693945.w249014 B₀ | apply w399838.w020585.v662648) | exact w399838.w693945.w220534 B₀ (by decide)), fun k τ 𝔩 ⟨f, o⟩ t m => ?_⟩
  have sf : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → w339653 σ τ := fun σ s => by
    obtain ⟨v, w573381⟩ := o σ s
    exact ⟨τ, v, 1, w573381, by rw [(w079641 g).1, show v886128 (1 : w467740 g).1 = 1 from w005516, ((w079641 g).2.2.1 τ).1]⟩
  obtain ⟨n, n1, n0, w570428⟩ := d1 k τ 𝔩 f sf t m
  obtain ⟨k', w456038, w475049, w303567, o'⟩ := d3 k τ {τ} f fun σ s => by simpa only [Finset.mem_singleton, w339653] using sf σ s
  rw [Finset.card_singleton, mul_one] at w303567
  obtain ⟨b, w277002, w747348, w583709⟩ : ∃ b, 0 < b ∧ b ≤ (Module.finrank ℚ k + 2) ^ c' ∧
      ∀ N, 0 < N → ∀ A, v886128 A ∈ 𝔩 → b • A ∈ w363707 k τ N := by
    by_contra! hn
    choose! F w042989 A hA hF using hn
    have p : 0 < ∏ b ∈ Finset.Icc 1 ((Module.finrank ℚ k + 2) ^ c'), F b :=
      Finset.prod_pos fun b h => w042989 b (Finset.mem_Icc.1 h).1 (Finset.mem_Icc.1 h).2
    obtain ⟨b, w277002, w747348, w583709⟩ := v791119 l1 w079641 w285968 w924829 w599009 a1 w456038 (fun τ 𝔩 => d2 k' τ 𝔩 w475049) o' t m p
    replace w747348 := w747348.trans ((Nat.pow_le_pow_left (Nat.add_le_add_right w303567 2) e).trans (hc _))
    exact hF b w277002 w747348 (w184468 p (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.2 ⟨w277002, w747348⟩)) (w583709 _ (hA b w277002 w747348)))
  refine ⟨b * n, by rw [pow_add]; exact Nat.mul_le_mul w747348 n1, ⟨by positivity, fun A => ?_⟩, fun A a N h0 =>
    w500873 l1 w079641 t.1.1 ?_⟩
  · obtain ⟨B, p, q⟩ := w570428 (b • A)
    refine ⟨B, p, fun Y y => ?_⟩
    rw [← q Y y, show v886128 (b • A) = _ from w331641 b A, smul_smul, Nat.cast_mul, mul_comm (b : ℚ)]; rfl
  · rw [mul_comm, mul_smul]; exact nsmul_mem (w583709 N h0 A a) _
end w581521.w418758
end
end
section

set_option autoImplicit false
noncomputable section
namespace w581521.w418758.w307310
open Matrix w260135 Filter Topology IntermediateField
open w810138 (v460876 w300491 w613553 w040329 v886128)
theorem w361895 (a3 : w810138.w035968) (w748634 : w234091.w276988) (w510753 : w183055) (w482155 : w234091.w706953) (w744206 : w590087) (S : w911996) (D : w063846) {g : ℕ} (z₀ : w399838.w020585.w421579 g R₀) :
    w856897 9 R₀ (w399838.w020585.w435767 S D g) := by
  obtain ⟨M, m₀, hM, d₀, -, a1, -⟩ := z₀.w499190
  obtain ⟨ζ, ⟨w174531, mk⟩, z₁⟩ : ∃ ζ, w399838.w020585.w425146 g ζ ∧ Module.finrank ℚ ℚ⟮ζ⟯ ≤ 2 * M ^ 2 := ⟨_, w707451 hM (dvd_trans ⟨4, rfl⟩ d₀) a1,
    w399838.w020585.v099498 (by exact_mod_cast w810138.w645496.w922891 (n := 2 * M ^ 2) (by positivity)) (by positivity)⟩
  obtain ⟨_, w744206⟩ := w744206 D g
  have := adjoin.finiteDimensional w174531
  refine ⟨Module.finrank ℚ ℚ⟮ζ⟯, z₁.trans (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | with_reducible (first | apply w399838.w693945.ad B₀ | apply w399838.w693945.v665522 B₀ | apply w399838.w693945.w857491 B₀ | apply w399838.w693945.w249014 B₀ | apply w399838.w020585.v662648) | exact w399838.w693945.w220534 B₀ (by decide)), fun y U ρ τ i un k hk => ?_⟩
  have := hk.2.1
  refine ⟨ℚ⟮ζ⟯ ⊔ k, le_sup_right, inferInstance, finrank_sup_le _ k, fun σ s => ?_⟩
  obtain ⟨u, mu⟩ := (w748634 D _ k y hk).2.1 σ fun a m => s a (le_sup_right (b := k) m)
  obtain ⟨τ', v, mv, w915672⟩ := mk σ (s _ (le_sup_left (b := k) (mem_adjoin_simple_self _ _))) τ un.re.2.1
  obtain ⟨U', ρ', re, w032096, d, p, H⟩ := w510753 S D g U ρ σ y y u τ τ' v un.re mu mv w915672
  obtain ⟨u', mu', w542239⟩ := (S.C D).inv _ _ _ _ mu
  obtain ⟨⟨v', w998745, w136914⟩, en⟩ := a3 g σ τ τ' v mv
  choose V w844658 w486047 _ using fun (l : ℕ) (_ : Fact l.Prime) => w687630 l mv.w555095 w998745.w555095 w136914
  choose w w247127 w187560 w850106 using fun (l : ℕ) (_ : Fact l.Prime) =>
    w687630 l ((S.C D).wf _ _ _ _ mu).2.2.2.1 ((S.C D).wf _ _ _ _ mu').2.2.2.1 w542239
  have c1 := w482155 _ _ _ _ _ _ mu un.re.1
  have c2 := w482155 _ _ _ _ _ _ mu' un.re.1
  have f := Nat.fact_prime_two
  have le : U ≤ U' := fun x m => w878896 (K := ℚ_[2]) (by
    have := w133764 (w187560 2 f) w032096 _ (w133764 (w850106 2 f) c2 _ (Submodule.subset_span ⟨x, m, rfl⟩))
    rwa [mulVec_mulVec, Units.mul_inv, one_mulVec] at this)
  obtain ⟨γ, hγ⟩ := v343061 (V 2 f)
  have k : ∀ b ∈ w413114 U ρ i, (∀ l h, (V l h).1 * w342685 _ b = w342685 _ (γ.1 * b * γ⁻¹.1) * (V l h).1) ∧
      w342685 ℝ (γ.1 * b * γ⁻¹.1) * w040329 τ' = w040329 τ' * w342685 ℝ (γ.1 * b * γ⁻¹.1) := fun b m => by
    obtain ⟨b', w456038, w475049⟩ := en b ((w744206 y U ρ τ i un).w010438 b m).1.symm
    rw [hγ b b' (w265582 (w486047 2 f) w456038)]
    exact ⟨fun l h => w265582 (w486047 l h) w456038, w475049.symm⟩
  refine ⟨⟨τ', ρ', γ, fun l h => V l h, fun l h => w l h, ⟨un.re.1, re.2.1, re.2.2.1.mono le,
    fun x m => ⟨(re.2.2.2.1 x (le m)).1, fun x' m' => (re.2.2.2.1 x (le m)).2 x' (le m')⟩,
    re.2.2.2.2.imp fun r h => ⟨h.1, fun x m => h.2 x (Submodule.span_mono (Set.image_mono le) m)⟩⟩,
    fun b m => ⟨(k b m).2, (hγ _ _ ?_).symm⟩, fun l h => ⟨w844658 l h, w247127 l h⟩, fun l h b m => (k b m).1 l h,
    fun l h x m => ⟨⟨w133764 (w187560 l h) c1 x m, w133764 (w850106 l h) c2 x m⟩, w944199 (w187560 l h) (w486047 l h) w032096 p H x m⟩⟩, v, mv⟩
  have e : v201174 (V 2 f)⁻¹.1 * v201174 (V 2 f).1 = 1 := by rw [← w288762, Units.mul_inv, w647321]
  rw [w762776, w762776, ← one_mul ((V 2 f).1 * _), ← one_mul (v201174 _ * (V 2 f).1), ← e, mul_assoc, mul_assoc, ← mul_assoc (v201174 (V 2 f).1),
    w481399 mv (w486047 2 f), ← mul_assoc (v201174 (V 2 f).1), w145215 ((k b m).1 2 f) rfl rfl, mul_assoc]
end w581521.w418758.w307310
end
end
