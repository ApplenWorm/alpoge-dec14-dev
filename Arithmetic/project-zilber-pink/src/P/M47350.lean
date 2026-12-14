import P.M32643
import P.M05918
import P.M49642
import P.M27053
import P.M63649

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.T
open Matrix Complex w810138
open w810138.w994896 hiding w871141 w093127 w684624
open W (w134706 v413262)
open W.w249835
variable {g : ℕ} {τ : w300491 g} {s : ℂ} {B : ℝ}

theorem w891608 (A : v460876 g ℤ) {K : ℤ} (hK : K ≠ 0) (h : Aᵀ * J (Fin g) ℤ * A = K • J (Fin g) ℤ) :
    ∃ γ : w810138.w467740 g, (γ.1 * A).toBlocks₂₁ = 0 := by
  rw [← fromCols_toCols A] at h ⊢
  generalize A.toCols₁ = V at h ⊢
  generalize A.toCols₂ = W at h ⊢
  rw [transpose_fromCols, fromRows_mul, fromRows_mul_fromCols, show K • J (Fin g) ℤ = fromBlocks 0 (-K • 1) (K • 1) 0 by
    simp [J, fromBlocks_smul], fromBlocks_inj] at h
  obtain ⟨h1, h2, -⟩ := h
  have h3 : Vᵀ * J (Fin g) ℤ * (J (Fin g) ℤ * (Vᵀ * J (Fin g) ℤ)ᵀ) = 0 := by
    rw [transpose_mul, transpose_transpose, J_transpose, ← Matrix.mul_assoc (J _ _), Matrix.mul_neg, J_squared, neg_neg,
      Matrix.one_mul, h1]
  generalize Vᵀ * J (Fin g) ℤ = F at h1 h2 h3
  have hr : Module.finrank ℤ (LinearMap.range F.mulVecLin) = g := by
    refine le_antisymm (by simpa using (LinearMap.range F.mulVecLin).finrank_le) ?_
    have := LinearMap.finrank_le_finrank_of_injective (f := F.mulVecLin.rangeRestrict ∘ₗ W.mulVecLin) fun x y e => by
      have : F *ᵥ W *ᵥ x = F *ᵥ W *ᵥ y := congrArg Subtype.val e
      rw [mulVec_mulVec, mulVec_mulVec, h2, smul_mulVec, smul_mulVec, one_mulVec, one_mulVec] at this
      exact smul_right_injective _ (neg_ne_zero.2 hK) this
    simpa using this
  let d := Module.finBasisOfFinrankEq ℤ _ hr
  let c := d.equivFun.toLinearMap ∘ₗ F.mulVecLin.rangeRestrict
  have hc : Function.Surjective c := d.equivFun.surjective.comp F.mulVecLin.surjective_rangeRestrict
  have hC : ∀ x, LinearMap.toMatrix' c *ᵥ x = c x := fun x => by rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  have kill : ∀ U : Matrix (w613553 g) (Fin g) ℤ, F * U = 0 → LinearMap.toMatrix' c * U = 0 := fun U hU => by
    ext i j
    have : F.mulVecLin.rangeRestrict (fun k => U k j) = 0 := Subtype.ext (funext fun l => congrFun (congrFun hU l) j)
    exact congrFun ((hC fun k => U k j).trans ((congrArg d.equivFun this).trans (map_zero _))) i
  choose f hf using fun j => hc (Pi.single j 1)
  have cf : LinearMap.toMatrix' c * (Matrix.of f)ᵀ = 1 := by
    ext i j
    change (LinearMap.toMatrix' c *ᵥ f j) i = _
    rw [hC, hf, one_apply, Pi.single_apply]
  generalize LinearMap.toMatrix' c = C at kill cf
  have tr : ∀ X Y : Matrix (Fin g) (w613553 g) ℤ, X * J (Fin g) ℤ * Yᵀ = -(Y * J (Fin g) ℤ * Xᵀ)ᵀ := fun X Y => by
    rw [transpose_mul, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  have cc : C * J (Fin g) ℤ * Cᵀ = 0 := by
    rw [Matrix.mul_assoc, kill]
    rw [← Matrix.mul_assoc, tr, Matrix.mul_assoc, kill _ h3, transpose_zero, neg_zero]
  obtain ⟨X, hX⟩ : ∃ X, C * J (Fin g) ℤ * Xᵀ = 1 := ⟨Matrix.of f * J (Fin g) ℤ, by
    rw [transpose_mul, J_transpose, ← Matrix.mul_assoc, Matrix.mul_assoc C, Matrix.mul_neg, J_squared, neg_neg, Matrix.mul_one, cf]⟩
  obtain ⟨T, hT⟩ : ∃ T : Matrix (Fin g) (Fin g) ℤ, X * J (Fin g) ℤ * Xᵀ = T - Tᵀ := by
    have hs := tr X X
    generalize X * J (Fin g) ℤ * Xᵀ = S at hs
    refine ⟨Matrix.of fun i j => if i < j then S i j else 0, ?_⟩
    ext i j
    have h1 : S i j = -S j i := congrFun (congrFun hs i) j
    simp only [Matrix.sub_apply, transpose_apply, of_apply]
    rcases lt_trichotomy i j with a | rfl | a
    · simp [a, a.not_gt]
    · simp; omega
    · simp [a, a.not_gt, h1]
  have c1 : C * J (Fin g) ℤ * (X - T * C)ᵀ = 1 := by
    rw [transpose_sub, Matrix.mul_sub, hX, transpose_mul, ← Matrix.mul_assoc, cc, Matrix.zero_mul, sub_zero]
  refine ⟨⟨fromRows (X - T * C) C, SymplecticGroup.mem_iff.2 ?_⟩, by
    rw [fromRows_mul_fromCols, toBlocks_fromBlocks₂₁, kill _ h1]⟩
  rw [transpose_fromRows, fromRows_mul, fromRows_mul_fromCols, c1, cc, tr _ C, c1, transpose_one, Matrix.sub_mul, Matrix.sub_mul,
    Matrix.mul_assoc T, Matrix.mul_assoc T, c1, transpose_sub, Matrix.mul_sub, hT, transpose_mul, ← Matrix.mul_assoc, tr X C, hX]
  simp [J]

theorem clear {a b : Type} {N : ℕ} {α : Matrix a b ℚ} (h : ∀ i j, (α i j).den ∣ N) :
    ∃ A : Matrix a b ℤ, A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • α := by
  choose m hm using h
  refine ⟨Matrix.of fun i j => (α i j).num * m i j, Matrix.ext fun i j => ?_⟩
  rw [Matrix.smul_apply, hm i j, map_apply, of_apply]
  push_cast
  rw [← Rat.mul_den_eq_num, smul_eq_mul]
  ring
theorem w709852 {a b c : Type} [Fintype b] (A : Matrix a b ℚ) (C : Matrix b c ℚ) : w871141 (A * C) = w871141 A * w871141 C :=
  Matrix.map_mul (f := Rat.castHom ℂ)
theorem w946478 {a b : Type} (q : ℚ) (A : Matrix a b ℚ) : w871141 (q • A) = (q : ℂ) • w871141 A := by ext; simp [w871141]
theorem w345741 (A : v460876 g ℤ) : w871141 (v886128 A) = w994896.w871141 A := by ext; simp [w871141, v886128, w994896.w899086]

theorem v343061 {M N : ℕ} {c : ℝ} {𝒯 : _} (b : Base g M c 𝒯) (hM : 0 < M) (hN : 0 < N) (hτ : τ ∈ w499241 g) (s0 : s ≠ 0) (h : v783589 s B τ)
    {α : v460876 g ℚ} (hα : α ∈ symplecticGroup (Fin g) ℚ) (hd : ∀ i j, (α i j).den ∣ N) : ∃ s' ≠ 0, ∀ i,
      w134706 (3 * g * N + 4 * g * (2 * N ^ 4 * M ^ 2 : ℕ) + 2 * B) (s' * Sum.elim (fun i => w814753 M (w913766 α τ) i ^ 2)
        (fun i => ((w871141 α).toBlocks₂₁ * τ + (w871141 α).toBlocks₂₂).det * w814753 M τ i ^ 2) i) := by
  have n0 : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have n1 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨A, hA : v886128 A = _⟩ := clear hd
  have sp : ∀ (α : v460876 g ℚ) (A : v460876 g ℤ), α ∈ symplecticGroup (Fin g) ℚ → v886128 A = (N : ℚ) • α →
      Aᵀ * J (Fin g) ℤ * A = (N : ℤ) ^ 2 • J (Fin g) ℤ := fun α A hα hA => w423111 (by
    rw [w231131, w231131, w466126, w475960, w851439, hA, transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
      SymplecticGroup.mem_iff'.1 hα, smul_smul, ← sq]; norm_cast)
  obtain ⟨γ, hγ⟩ := w891608 A (by positivity) (sp α A hα hA)
  obtain ⟨l1, w079641, -, w166225⟩ := w465531 g
  have hp := mul_mem (w079641 γ).1 hα
  have hP : v886128 (γ.1 * A) = (N : ℚ) • (v886128 γ.1 * α) := by rw [w231131, hA, mul_smul_comm]
  have ha : α = v886128 γ⁻¹.1 * (v886128 γ.1 * α) := by
    rw [← mul_assoc, ← w231131, ← Submonoid.coe_mul, inv_mul_cancel]
    simp [v886128]
  have hs := sp _ _ hp hP
  rw [← fromBlocks_toBlocks (γ.1 * A), hγ] at hP hs
  generalize (γ.1 * A).toBlocks₁₁ = a, (γ.1 * A).toBlocks₁₂ = b', (γ.1 * A).toBlocks₂₂ = d, v886128 γ.1 * α = p, γ⁻¹ = δ at hP hs hp ha
  have ad : aᵀ * d = (N : ℤ) ^ 2 • 1 := by
    have := congrArg toBlocks₁₂ hs
    simpa [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul] using this
  have w653472 : ((N : ℂ)⁻¹ • (w994896.w871141 a)ᵀ) * ((N : ℂ)⁻¹ • w994896.w871141 d) = 1 := by
    rw [smul_mul_smul_comm, ← w425287, ← map_mul, ad, w994896.w946478, map_one, smul_smul]
    convert one_smul ℂ _; push_cast; field_simp
  have mp : w871141 p = fromBlocks ((N : ℂ)⁻¹ • w994896.w871141 a) ((N : ℂ)⁻¹ • w994896.w871141 b') 0 ((N : ℂ)⁻¹ • w994896.w871141 d) := by
    have := congrArg w871141 hP
    rw [w946478, w345741, Rat.cast_natCast, ← inv_smul_eq_iff₀ n1] at this
    rw [← this]
    ext (i | i) (j | j) <;> simp [w994896.w899086]
  have ap : w913766 p τ = ((N : ℂ)⁻¹ • w994896.w871141 a * τ + (N : ℂ)⁻¹ • w994896.w871141 b') * ((N : ℂ)⁻¹ • (w994896.w871141 a)ᵀ) := by
    change ((w871141 p).toBlocks₁₁ * τ + (w871141 p).toBlocks₁₂) * ((w871141 p).toBlocks₂₁ * τ + (w871141 p).toBlocks₂₂)⁻¹ = _
    rw [mp, ← inv_eq_left_inv w653472]
    simp
  obtain ⟨p1, -, p2⟩ := (w166225 p hp).2 τ hτ
  have w807418 : (w871141 α).toBlocks₂₁ * τ + (w871141 α).toBlocks₂₂ = den δ.1 (w913766 p τ) * ((N : ℂ)⁻¹ • w994896.w871141 d) := by
    rw [ha, w709852, w345741, ← fromBlocks_toBlocks (w994896.w871141 δ.1), mp, fromBlocks_multiply, ap, den, Matrix.add_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, w653472, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, Matrix.mul_zero, add_zero,
      Matrix.mul_one, Matrix.mul_add, Matrix.mul_assoc, add_assoc]
    rfl
  have t1 := w881442 hτ h hN hM aᵀ d (b' * aᵀ) ad p1 (by
    rw [ap, map_mul, w425287, transpose_transpose, smul_mul_assoc, ← smul_add, smul_mul_smul_comm, Matrix.add_mul, sq, mul_inv])
  obtain ⟨π, ζ, w617143, -, w020316⟩ := b.mono δ
  obtain ⟨t, t2, w823203⟩ := w020316 _ p1
  have d0 := ((w079641 δ).2 _ p1).1
  have w669257 : 0 < 2 * N ^ 4 * M ^ 2 := by positivity
  rw [w807418, ha, p2 _ (w079641 δ).1, ← l1, det_mul, det_smul, Fintype.card_fin]
  generalize 2 * N ^ 4 * M ^ 2 = R, (den δ.1 (w913766 p τ)).det = Δ at *
  have w588463 : (R : ℂ) ≠ 0 := by exact_mod_cast w669257.ne'
  refine ⟨(R ^ g * s) ^ 2 * N ^ g / Δ, by simp [w588463, s0, n1, d0], ?_⟩
  rintro (i | i)
  · obtain ⟨i, rfl⟩ := π.surjective i
    convert mul (mul (w316937 N g) (w938261 (z := t ^ 2 / Δ * ζ i ^ 2) (n := 8 * M ^ 2) (by positivity) ?_)) (pow (t1 i) 2) using 1
    · push_cast; ring
    · rw [Sum.elim_inl, w823203]; ring
    · rw [mul_pow, div_pow, ← t2, pow_right_comm (ζ i), w617143, ← pow_mul, show 2 * (8 * M ^ 2) = 16 * M ^ 2 by ring, div_self, one_pow,
        one_mul]
      rw [t2]; exact pow_ne_zero _ d0
  · have w396367 : |((d.det : ℤ) : ℝ)| ≤ Real.exp ((2 * g : ℕ) * N) := by
      have := congrArg det ad
      rw [det_mul, det_smul, det_one, mul_one, Fintype.card_fin, ← pow_mul] at this
      refine le_trans ?_ (w919658 N _)
      exact_mod_cast Int.le_of_dvd (by positivity) ((abs_dvd _ _).2 (Dvd.intro_left _ this))
    refine mono (x := _) (by
      convert mul (mul (w316937 R (2 * g)) (w183284 _ w396367)) (pow (h fun j => ((i j : ℕ) : ℚ) / M) 2) using 1
      rw [Sum.elim_inr, show (w994896.w871141 d).det = d.det from ((Int.castRingHom ℂ).map_det d).symm, w814753, inv_pow]
      field_simp
      ring) ?_
    push_cast
    nlinarith [show (0 : ℝ) ≤ g * N by positivity, show (0 : ℝ) ≤ g * R by positivity]

theorem w693858 {M : ℕ} {c : ℝ} {𝒯 : _} (b : Base g M c 𝒯) (hτ : τ ∈ w499241 g) : ∃ i, w814753 M τ i ≠ 0 := by
  obtain ⟨T, hT, h⟩ := b.w344779 τ hτ
  obtain ⟨i, hi⟩ := Finset.card_pos.1 ((b.card T hT).symm ▸ (by positivity : 0 < 4 ^ g))
  exact ⟨i, Finset.prod_ne_zero_iff.1 h i hi⟩

theorem w456816 (base : w810138.w006228) : w015360 := fun g => by
  obtain ⟨M₀, m0, H⟩ := base g 1 one_pos
  refine ⟨M₀, m0, fun M hM hd => ⟨15 * g + 8 * g * M ^ 2 + 2 + 4, fun τ hτ B N hB hN ⟨_, s, s0, hs⟩ => ?_⟩⟩
  obtain ⟨⟨m, hm⟩, 𝒯, b⟩ := H M hM hd
  obtain ⟨m', w942810, b'⟩ := H (M * N) (by positivity) (hd.mul_right N)
  have a : v783589 (2 ^ g * s) (6 * g + B) τ := by
    obtain rfl : M = 2 * (2 * m) := by omega
    exact all (w645496.w307556 w550940 base (w645496.v560712 w550940)) hτ (by omega) s0 hs
  have s1 : 2 ^ g * s ≠ 0 := by simp [s0]
  have w838305 : 2 ≤ B + N + 2 := by have : (0 : ℝ) ≤ N := N.cast_nonneg; linarith
  have w236842 : 3 * g * N + 4 * g * (2 * N ^ 4 * M ^ 2 : ℕ) + 2 * (6 * g + B) ≤ (B + N + 2) ^ (15 * g + 8 * g * M ^ 2 + 2 + 4) := by
    refine le_trans ?_ (v185148 _ 4 w838305)
    have h1 := le_self_pow₀ (one_le_two.trans w838305) four_ne_zero
    have h2 := pow_le_pow_left₀ N.cast_nonneg (show (N : ℝ) ≤ B + N + 2 by linarith) 4
    have h3 : (0 : ℝ) ≤ N := N.cast_nonneg
    generalize (B + N + 2) ^ 4 = y at h1 h2
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ g * M ^ 2 by positivity),
      mul_le_mul_of_nonneg_left (show (N : ℝ) ≤ y by linarith) (show (0 : ℝ) ≤ g by positivity),
      mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ y by linarith) (show (0 : ℝ) ≤ g by positivity)]
  refine ⟨⟨Function.ne_iff.2 (w693858 b' hτ), _, s1, fun i => mono (a _) (le_trans ?_ w236842)⟩, fun α hα hn => ?_⟩
  · have : (0 : ℝ) ≤ 3 * g * N + 4 * g * (2 * N ^ 4 * M ^ 2 : ℕ) + (6 * g + B) := by positivity
    linarith
  · obtain ⟨s', h0, h1⟩ := v343061 b hM hN hτ s1 a hα hn
    obtain ⟨i, hi⟩ := w693858 b (w982188 w465531 hα hτ).1
    exact ⟨Function.ne_iff.2 ⟨.inl i, pow_ne_zero 2 hi⟩, s', h0, fun i => mono (h1 i) w236842⟩

theorem w995356 (base : w810138.w006228) : w224452 := fun g => by
  obtain ⟨M₀, m0, H⟩ := base g 1 one_pos
  refine ⟨M₀, m0, fun M hM hd => ?_⟩
  obtain ⟨-, 𝒯, b⟩ := H M hM hd
  refine ⟨⟨8 * M ^ 2 * Fintype.card (Equiv.Perm (w529675 g M)), by have := Fintype.card_pos (α := Equiv.Perm (w529675 g M)); positivity,
    fun δ s τ hτ _ h => ?_⟩, fun δ h => Subgroup.subset_closure fun τ hτ => ?_⟩
  · obtain ⟨π, ζ, w617143, -, w020316⟩ := b.mono δ
    obtain ⟨t, t2, w823203⟩ := w020316 _ hτ
    obtain ⟨i, hi⟩ := w693858 b hτ
    have k : ∀ k : ℕ, (s ^ (8 * M ^ 2)) ^ k * w814753 M τ ((π ^ k : Equiv.Perm _) i) ^ (8 * M ^ 2) =
        (t ^ (8 * M ^ 2)) ^ k * w814753 M τ i ^ (8 * M ^ 2) := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        have := congrArg (· ^ (8 * M ^ 2)) (w823203 ((π ^ k : Equiv.Perm _) i))
        simp only [h, Pi.smul_apply, smul_eq_mul, mul_pow, w617143, mul_one] at this
        rw [pow_succ' π, Equiv.Perm.mul_apply, pow_succ, mul_assoc, this, mul_left_comm, ih, pow_succ' _ k, mul_assoc]
    have := k (Fintype.card (Equiv.Perm (w529675 g M)))
    rw [pow_card_eq_one, Equiv.Perm.one_apply, mul_left_inj' (pow_ne_zero _ hi)] at this
    rw [pow_mul', pow_mul, this, pow_mul _ (8 * M ^ 2), ← t2]
    ring
  · obtain ⟨κ, w450000, v⟩ := (w158508 w550940 w465531 δ hτ (w086589 w550940 (Or.inl h))).val
    refine ⟨κ⁻¹, inv_ne_zero w450000, funext fun c => ?_⟩
    obtain ⟨n, hn⟩ := w954241.w199050 h (w954241.w151872 c)
    have := v M _ (by positivity) dvd_rfl (w954241.w151872 c)
    rw [hn, show ((2 * M ^ 2 : ℕ) : ℤ) • n = ((2 * M : ℕ) : ℤ) • (M : ℤ) • n by rw [smul_smul]; congr 1; push_cast; ring,
      w954241.w579209 _ _ _ hM, ← w954241.w243383, ← w954241.w243383, w527224.v657442, smul_dotProduct, smul_eq_mul, Int.cast_mul, Int.cast_natCast,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hM.ne'), w158689, one_mul, RingEquiv.refl_apply] at this
    rw [Pi.smul_apply, this, smul_eq_mul, inv_mul_cancel_left₀ w450000]

end w581521.w926680.T
