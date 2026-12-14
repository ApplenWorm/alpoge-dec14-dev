module

public import P.M37677
public import P.M83496
public import P.M11308
public import P.M15187

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex MvPolynomial

private lemma w099474 {g : ℕ} (L : ℕ) (hL : 0 < L) :
    ∃ R : Finset (Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ),
      (∀ ρ ∈ R, ρ ∈ symplecticGroup (Fin g) ℤ) ∧
      ∀ γ ∈ symplecticGroup (Fin g) ℤ, ∃ ρ ∈ R, w823174 L (ρ * γ) := by
  classical
  have : NeZero L := ⟨hL.ne'⟩
  set red := (Int.castRingHom (ZMod L)).mapMatrix (m := Fin g ⊕ Fin g) with w418967
  let pick : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) (ZMod L) →
      Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := fun m =>
    if h : ∃ ρ ∈ symplecticGroup (Fin g) ℤ, red ρ = m then h.choose else 0
  refine ⟨(Finset.univ.filter fun m => ∃ ρ ∈ symplecticGroup (Fin g) ℤ, red ρ = m).image pick,
    ?_, ?_⟩
  · intro ρ hρ
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hρ
    have h := (Finset.mem_filter.1 hm).2
    simp only [pick, h, ↓reduceDIte]
    exact h.choose_spec.1
  · intro γ hγ
    let γi : symplecticGroup (Fin g) ℤ := (⟨γ, hγ⟩ : symplecticGroup (Fin g) ℤ)⁻¹
    have hinv : (γi : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) * γ = 1 := by
      exact congrArg Subtype.val (inv_mul_cancel (⟨γ, hγ⟩ : symplecticGroup (Fin g) ℤ))
    have hex : ∃ ρ ∈ symplecticGroup (Fin g) ℤ, red ρ = red γi := ⟨γi, γi.2, rfl⟩
    refine ⟨pick (red γi), Finset.mem_image.2 ⟨red γi, Finset.mem_filter.2
      ⟨Finset.mem_univ _, hex⟩, rfl⟩, ?_⟩
    have w816570 : red (pick (red γi)) = red γi := by
      simp only [pick, hex, ↓reduceDIte]
      exact hex.choose_spec.2
    have w579418 : red (pick (red γi) * γ - 1) = 0 := by
      rw [map_sub, map_mul, map_one, w816570, ← map_mul, hinv, map_one, sub_self]
    intro i j
    have := congrFun (congrFun w579418 i) j
    simp only [w418967, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply,
      eq_intCast] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ L).1 this

private lemma w483808 {g : ℕ} {c : ℝ} (hc : 0 < c)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hs : τ.IsSymm) (hr : w700251 c τ) : w137641 τ := by
  refine ⟨hs, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_⟩
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [Matrix.map_apply, star_trivial]
    rw [hs.apply i j]
  · intro x hx
    simp only [star_trivial]
    obtain ⟨h1, -, h3, -⟩ := hr
    have key := h3 x
    have hpos : 0 < c * ∑ i, (τ i i).im * x i ^ 2 := by
      apply mul_pos hc
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum
        (f := fun i => (τ i i).im * x i ^ 2)
        (fun i _ => mul_nonneg (hc.le.trans (h1 i)) (sq_nonneg _)) (Finset.mem_univ k))
      exact mul_pos (hc.trans_le (h1 k)) (by simpa using sq_pos_of_ne_zero hk)
    linarith

private lemma w960635 {g : ℕ} {c : ℝ} (hc : 0 < c) (B : ℝ) :
    IsCompact {τ : Matrix (Fin g) (Fin g) ℂ |
      τ.IsSymm ∧ w700251 c τ ∧ ∑ i, (τ i i).im ≤ B} := by
  have w023342 : ∀ i j, Continuous fun τ : Matrix (Fin g) (Fin g) ℂ => τ i j := fun i j =>
    (continuous_apply j).comp (continuous_apply i)
  have w005232 : IsClosed {τ : Matrix (Fin g) (Fin g) ℂ |
      τ.IsSymm ∧ w700251 c τ ∧ ∑ i, (τ i i).im ≤ B} := by
    simp only [w700251, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter ?_ (IsClosed.inter (IsClosed.inter ?_ (IsClosed.inter ?_
      (IsClosed.inter ?_ ?_))) ?_)
    · exact isClosed_eq continuous_id.matrix_transpose continuous_id
    · exact isClosed_iInter fun i => isClosed_le continuous_const
        (Complex.continuous_im.comp (w023342 i i))
    · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le
        (continuous_const.mul (Complex.continuous_im.comp (w023342 i j)).abs)
        ((Complex.continuous_im.comp (w023342 i i)).min (Complex.continuous_im.comp (w023342 j j)))
    · exact isClosed_iInter fun m => isClosed_le
        (continuous_const.mul (continuous_finsetSum _ fun i _ =>
          (Complex.continuous_im.comp (w023342 i i)).mul continuous_const))
        (continuous_const.dotProduct
          ((continuous_id.matrix_map Complex.continuous_im).matrix_mulVec continuous_const))
    · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le
        (Complex.continuous_re.comp (w023342 i j)).abs continuous_const
    · exact isClosed_le (continuous_finsetSum _ fun i _ => Complex.continuous_im.comp (w023342 i i))
        continuous_const
  refine (isCompact_univ_pi fun i => isCompact_univ_pi fun j =>
    isCompact_closedBall (0 : ℂ) (1 / 2 + |B| / c)).of_isClosed_subset w005232 ?_
  rintro τ ⟨-, ⟨h1, h2, -, h4⟩, w592256⟩ i - j -
  rw [Metric.mem_closedBall, dist_zero_right]
  have hdiag : ∀ k, (τ k k).im ≤ |B| := by
    intro k
    refine le_trans ?_ (w592256.trans (le_abs_self B))
    exact Finset.single_le_sum (f := fun i => (τ i i).im)
      (fun i _ => hc.le.trans (h1 i)) (Finset.mem_univ k)
  have w588651 : |(τ i j).im| ≤ |B| / c := by
    rw [le_div_iff₀ hc, mul_comm]
    exact (h2 i j).trans ((min_le_left _ _).trans (hdiag i))
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (h4 i j) w588651)


private lemma w274331 {g : ℕ} (hA : w826121)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    ContinuousOn (w078386 γ) {τ : Matrix (Fin g) (Fin g) ℂ | w137641 τ} := by
  intro τ hτ
  have w557112 : IsUnit (w072645 γ τ).det := (hA g γ hγ τ hτ).1
  have hnum : Continuous (w067932 γ) := by
    unfold w067932
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  have hden : Continuous (w072645 γ) := by
    unfold w072645
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  have hinv : ContinuousAt (fun σ => (w072645 γ σ)⁻¹) τ := by
    have h1 : ContinuousAt Ring.inverse (w072645 γ τ).det := by
      have := NormedRing.inverse_continuousAt w557112.unit
      rwa [IsUnit.unit_spec] at this
    exact (continuousAt_matrix_inv _ h1).comp hden.continuousAt
  have : ContinuousAt (w078386 γ) τ := by
    unfold w078386
    exact hnum.continuousAt.mul hinv
  exact this.continuousWithinAt


private lemma w608181 {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {S : Set X} (hS : IsCompact S) {F : X → ι → ℂ} (hF : ContinuousOn F S)
    (w713276 : ∀ x ∈ S, F x ≠ 0) : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ S, m ≤ ‖F x‖ := by
  rcases S.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, by simp [h]⟩
  obtain ⟨x₀, hx₀, w159613⟩ := hS.exists_isMinOn h (continuous_norm.comp_continuousOn hF)
  exact ⟨‖F x₀‖, norm_pos_iff.2 (w713276 x₀ hx₀), fun x hx => w159613 hx⟩

private lemma w051326 {g M : ℕ} (x : w935068 g M → ℂ)
    (T : Finset (w935068 g M)) : eval x (w787330 T) = ∏ c ∈ T, x c := by
  simp [w787330]

private lemma w225999 {g M : ℕ} (hA : w826121)
    (w351038 : w772475) (hM2 : 2 ∣ M) (hM : 0 < M) {c C δ : ℝ} (hδ : 0 < δ)
    (w554030 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → w700251 c τ →
      (∃ c' : w935068 g M, δ ≤ ‖w667951 M τ c'‖) ∧
      (∀ c' : w935068 g M, ‖w667951 M τ c'‖ ≤ C) ∧
      ∀ T : Finset (w935068 g M), w699993 M T →
        ‖eval (w453003 M τ) (w787330 T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im)))
    {v : w935068 g M → ℂ} {T : Finset (w935068 g M)}
    (hT : w699993 M T) (w573381 : eval v (w787330 T) ≠ 0) :
    ∃ B : ℝ, ∃ O ∈ nhds v, ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (s : ℂ)
      (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), w137641 τ' →
      γ ∈ symplecticGroup (Fin g) ℤ → w700251 c (w078386 γ τ') →
      s • w453003 M τ' ∈ O → ∑ i, ((w078386 γ τ') i i).im ≤ B := by
  set n := T.card with hn
  rw [w051326] at w573381
  have w504293 : 0 < ‖∏ c ∈ T, v c‖ := norm_pos_iff.2 w573381
  set η : ℝ := ‖∏ c ∈ T, v c‖ / (2 * (‖v‖ ^ n + 1)) with w978582
  have hη : 0 < η := by positivity
  refine ⟨-Real.log (η * δ ^ n / C) / δ,
    {x | η * ‖x‖ ^ n < ‖∏ c ∈ T, x c‖}, ?_, ?_⟩
  · apply IsOpen.mem_nhds
    · exact isOpen_lt (by fun_prop) (by fun_prop)
    · show η * ‖v‖ ^ n < ‖∏ c ∈ T, v c‖
      rw [w978582, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      have h1 : 0 ≤ ‖v‖ ^ n := by positivity
      nlinarith
  · intro τ' s γ hτ' hγ w418967 hO
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
      Finset.prod_const, norm_mul, norm_smul, mul_pow, norm_prod] at hO
    rw [← hn] at hO
    have hs : 0 < ‖s‖ ^ n := by
      rcases (pow_nonneg (norm_nonneg s) n).lt_or_eq with h | h
      · exact h
      · rw [← h] at hO; simp at hO
    have w137697 : η * ‖w453003 M τ'‖ ^ n < ∏ c ∈ T, ‖w453003 M τ' c‖ := by
      have : ‖s‖ ^ n * (η * ‖w453003 M τ'‖ ^ n) < ‖s‖ ^ n * ∏ c ∈ T, ‖w453003 M τ' c‖ := by
        calc ‖s‖ ^ n * (η * ‖w453003 M τ'‖ ^ n)
            = η * (‖s‖ ^ n * ‖w453003 M τ'‖ ^ n) := by ring
          _ < _ := hO
      exact lt_of_mul_lt_mul_left this hs.le
    obtain ⟨π, ζ, hζ, w651083, w365541⟩ := w351038 g M hM2 γ hγ
    obtain ⟨s₀, A, N, hs₀, -, hθ⟩ := w365541 τ' hτ'
    have w965683 : ∀ c, w453003 M (w078386 γ τ') (π c) =
        s₀ * ζ c * w453003 M τ' c := by
      intro c
      have := hθ 0 c
      simpa [w453003, w667951, mulVec_zero] using this
    have w357060 : ∀ c, ‖ζ c‖ = 1 := fun c =>
      Complex.norm_eq_one_of_pow_eq_one (hζ c) (by positivity)
    have hnorm : ∀ c, ‖w453003 M (w078386 γ τ') (π c)‖ =
        ‖s₀‖ * ‖w453003 M τ' c‖ := by
      intro c; rw [w965683, norm_mul, norm_mul, w357060, mul_one]
    have w131380 := (hA g γ hγ τ' hτ').2.1
    obtain ⟨⟨c', hc'⟩, -, w064682⟩ := w554030 _ w131380 w418967
    have hχ' := w064682 _ (w651083 T hT)
    rw [w051326, Finset.prod_map, norm_prod] at hχ'
    simp only [Equiv.toEmbedding_apply] at hχ'
    rw [Finset.prod_congr rfl (fun c _ => hnorm c), Finset.prod_mul_distrib, Finset.prod_const,
      ← hn] at hχ'
    have w649866 : δ ≤ ‖s₀‖ * ‖w453003 M τ'‖ := by
      have h1 : ‖w667951 M (w078386 γ τ') c'‖ =
          ‖s₀‖ * ‖w453003 M τ' (π.symm c')‖ := by
        have := hnorm (π.symm c')
        rwa [Equiv.apply_symm_apply] at this
      calc δ ≤ _ := hc'
        _ = _ := h1
        _ ≤ _ := mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (norm_nonneg _)
    have w227763 : δ ^ n ≤ (‖s₀‖ * ‖w453003 M τ'‖) ^ n := pow_le_pow_left₀ hδ.le w649866 n
    have w423416 : 0 < ‖s₀‖ ^ n := pow_pos (norm_pos_iff.2 hs₀) n
    have hchain : η * δ ^ n < C * Real.exp (-(δ * ∑ i, ((w078386 γ τ') i i).im)) := by
      calc η * δ ^ n ≤ η * (‖s₀‖ ^ n * ‖w453003 M τ'‖ ^ n) := by
            rw [← mul_pow]; exact mul_le_mul_of_nonneg_left w227763 hη.le
        _ = ‖s₀‖ ^ n * (η * ‖w453003 M τ'‖ ^ n) := by ring
        _ < ‖s₀‖ ^ n * ∏ c ∈ T, ‖w453003 M τ' c‖ := mul_lt_mul_of_pos_left w137697 w423416
        _ ≤ _ := hχ'
    have w163632 : 0 < C := by
      by_contra h
      replace h := not_lt.1 h
      have : C * Real.exp (-(δ * ∑ i, ((w078386 γ τ') i i).im)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h (Real.exp_pos _).le
      have : 0 < η * δ ^ n := by positivity
      linarith
    have hq : 0 < η * δ ^ n / C := by positivity
    have hlt : η * δ ^ n / C < Real.exp (-(δ * ∑ i, ((w078386 γ τ') i i).im)) := by
      rw [div_lt_iff₀ w163632]; linarith
    have w463900 := (Real.log_lt_iff_lt_exp hq).2 hlt
    rw [le_div_iff₀ hδ]
    linarith

private def w628281 {g M : ℕ} (K : ℕ) (hK : 0 < K) (c : w935068 g M) :
    w935068 g (M * K) :=
  (fun j => ⟨(c.1 j : ℕ) * K, Nat.mul_lt_mul_of_pos_right (c.1 j).2 hK⟩,
    fun j => ⟨(c.2 j : ℕ) * K, Nat.mul_lt_mul_of_pos_right (c.2 j).2 hK⟩)

private lemma w520076 {g M K : ℕ} (hK : 0 < K)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (c : w935068 g M) :
    w304546 (M * K) τ z (w628281 K hK c) = w304546 M τ z c := by
  have key : ∀ x : ℕ, ((x * K : ℕ) : ℂ) / ((M * K : ℕ) : ℂ) = (x : ℂ) / (M : ℂ) := by
    intro x
    have hK' : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
    push_cast
    rw [mul_div_mul_right _ _ hK']
  simp only [w304546, w628281, key]

private lemma w670950 {g M K : ℕ} (hM : 0 < M) (hK : 0 < K)
    (c c' : w935068 g M) :
    w244907 (M * K) M (w628281 K hK c) (w628281 K hK c') := by
  intro j
  rw [Nat.mul_div_cancel_left K hM]
  simp only [w628281]
  exact ⟨⟨((c.1 j : ℕ) : ℤ) - (c'.1 j : ℕ), by push_cast; ring⟩,
    ⟨((c.2 j : ℕ) : ℤ) - (c'.2 j : ℕ), by push_cast; ring⟩⟩

private lemma w037259 {g M : ℕ}
    (w077124 : w346288) (hA : w826121)
    (w449987 : w252866) (hM : 0 < M) (hM2 : 2 ∣ M) :
    ∃ L : ℕ, 0 < L ∧ ∀ δ ∈ symplecticGroup (Fin g) ℤ, w823174 L δ →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → ∃ A : Matrix (Fin g) (Fin g) ℂ,
        ∀ z : Fin g → ℂ, ∃ μ : ℂ, μ ≠ 0 ∧
          w352600 M (w078386 δ τ) (A *ᵥ z) =
            μ • w352600 M τ z := by
  have w376228 : 2 ≤ M := Nat.le_of_dvd hM hM2
  obtain ⟨K, hK, hKM⟩ := w077124 g M w376228
  refine ⟨M * K * M, by positivity, fun δ hδ hcong τ hτ => ?_⟩
  obtain ⟨ε, w168476, w808564⟩ := hKM (M * K) (by positivity) (dvd_mul_left K M) (dvd_mul_right M K)
    δ hδ hcong
  obtain ⟨A, h, -, hθ⟩ := w808564 τ hτ
  let c₀ : w935068 g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  refine ⟨A, fun z => ?_⟩
  have w619250 : w352600 M (w078386 δ τ) (A *ᵥ z) =
      (h z * ε (w628281 K hK c₀)) • w352600 M τ z := by
    funext c
    simp only [w352600, Pi.smul_apply, smul_eq_mul]
    rw [← w520076 hK, ← w520076 hK τ z c,
      w168476 (w628281 K hK c₀) (w628281 K hK c)
        (w670950 hM hK c₀ c)]
    exact hθ z (w628281 K hK c)
  refine ⟨h z * ε (w628281 K hK c₀), fun h0 => ?_, w619250⟩
  apply w449987 g M (w078386 δ τ) (A *ᵥ z) hM hM2 (hA g δ hδ τ hτ).2.1
  rw [w619250, h0, zero_smul]

private lemma w904850 {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ)
    (z : Fin g → ℂ) : ∃ a b : Fin g → ℝ,
      z = τ *ᵥ (fun j => (a j : ℂ)) + fun j => (b j : ℂ) := by
  set Y := τ.map Complex.im with w850221
  have hY : IsUnit Y.det := (Matrix.isUnit_iff_isUnit_det _).mp hτ.2.isUnit
  set a : Fin g → ℝ := Y⁻¹ *ᵥ fun j => (z j).im with w692773
  have ha : Y *ᵥ a = fun j => (z j).im := by
    rw [w692773, mulVec_mulVec, mul_nonsing_inv _ hY, one_mulVec]
  refine ⟨a, fun j => (z j).re - ∑ k, (τ j k).re * a k, ?_⟩
  funext i
  apply Complex.ext
  · simp [mulVec, dotProduct, Complex.re_sum]
  · have := congrFun ha i
    simp only [w850221, mulVec, dotProduct, Matrix.map_apply] at this
    simp [mulVec, dotProduct, Complex.im_sum, this]

private lemma w647748 {g M : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : w137641 τ) (z : Fin g → ℂ) :
    ∃ a b : Fin g → ℝ, (∀ j, a j ∈ Set.Icc (0 : ℝ) M) ∧ (∀ j, b j ∈ Set.Icc (0 : ℝ) M) ∧
      ∃ μ : ℂ, μ ≠ 0 ∧ w352600 M τ z =
        μ • w352600 M τ (τ *ᵥ (fun j => (a j : ℂ)) + fun j => (b j : ℂ)) := by
  obtain ⟨a₀, b₀, hz⟩ := w904850 hτ z
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have w406952 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have w046396 : ∀ x : ℝ, x - M * ⌊x / M⌋ ∈ Set.Icc (0 : ℝ) M := by
    intro x
    have h1 := Int.floor_le (x / M)
    have h2 := Int.lt_floor_add_one (x / M)
    rw [le_div_iff₀ hM'] at h1
    rw [div_lt_iff₀ hM'] at h2
    constructor <;> nlinarith
  set p : Fin g → ℤ := fun j => ⌊a₀ j / M⌋ with hp
  set q : Fin g → ℤ := fun j => ⌊b₀ j / M⌋ with hq
  set a : Fin g → ℝ := fun j => a₀ j - M * p j with ha
  set b : Fin g → ℝ := fun j => b₀ j - M * q j with hb
  set w : Fin g → ℂ := τ *ᵥ (fun j => (a j : ℂ)) + fun j => (b j : ℂ) with hw
  set P : Fin g → ℤ := fun j => (M : ℤ) * p j with hP
  set Q : Fin g → ℤ := fun j => (M : ℤ) * q j with hQ
  have hzw : z = w + w778996 τ P Q := by
    rw [hz]
    funext i
    simp only [hw, w778996, ha, hb, hP, hQ, mulVec, dotProduct, Pi.add_apply]
    push_cast
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  refine ⟨a, b, fun j => w046396 _, fun j => w046396 _,
    Complex.exp (-(Real.pi * I * ((fun j => (P j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (P j : ℂ))) -
      2 * Real.pi * I * ((fun j => (P j : ℂ)) ⬝ᵥ w)), Complex.exp_ne_zero _, ?_⟩
  funext c
  simp only [w352600, Pi.smul_apply, smul_eq_mul]
  rw [hzw, w925158 g M τ w P Q c hτ.1]
  congr 1
  have h1 : (fun j => (P j : ℂ)) ⬝ᵥ (fun j => w j + ((c.2 j : ℕ) : ℂ) / M) =
      (fun j => (P j : ℂ)) ⬝ᵥ w + ∑ j, (p j : ℂ) * ((c.2 j : ℕ) : ℂ) := by
    simp only [dotProduct, mul_add, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hP]
    push_cast
    field_simp
  have h2 : (fun j => ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ (fun j => (Q j : ℂ)) =
      ∑ j, ((c.1 j : ℕ) : ℂ) * (q j : ℂ) := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hQ]
    push_cast
    field_simp
  rw [h1, h2, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(∑ j, p j * ((c.2 j : ℕ) : ℤ)) + ∑ j, ((c.1 j : ℕ) : ℤ) * q j, ?_⟩
  push_cast
  ring



private lemma w333799 {ι : Type*} [Fintype ι] {s : ℂ} {v : ι → ℂ} {m N : ℝ}
    (hm : 0 < m) (w573381 : m ≤ ‖v‖) (h : ‖s • v‖ ≤ N) : ‖s‖ ≤ N / m := by
  rw [norm_smul] at h
  rw [le_div_iff₀ hm]
  nlinarith [norm_nonneg s]

private lemma w868194 {g M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s r : ℂ) :
    ‖s • w453003 M τ‖ ≤ ‖w011706 M τ z s r‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c =>
    norm_le_pi_norm (w011706 M τ z s r) (Sum.inl c)

private lemma w469104 {g M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s r : ℂ) :
    ‖r • w352600 M τ z‖ ≤ ‖w011706 M τ z s r‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c =>
    norm_le_pi_norm (w011706 M τ z s r) (Sum.inr c)

theorem w934576 (w635249 : w533465)
    (w077124 : w346288) (w449987 : w252866) :
    w255374 := by
  have hA : w826121 := w998996
  have w388331 : w676422 := w500863 w998996
    w476814 w484844 w462823
  intro g
  obtain ⟨c, hc, w418967⟩ := w388331 g
  obtain ⟨M₁, hM₁⟩ := w298868 g c hc
  refine ⟨4 * (M₁ + 1), by positivity, fun M hM w157548 τ z₀ hτ _ => ?_⟩
  have h4 : 4 ∣ M := dvd_trans (dvd_mul_right 4 _) w157548
  have h2 : 2 ∣ M := dvd_trans (by norm_num) h4
  have w049777 : M₁ ≤ M := by
    have := Nat.le_of_dvd hM w157548
    omega
  obtain ⟨C, δ, hδ, w554030⟩ := hM₁ M w049777
  obtain ⟨T, hT, hχ⟩ := w105417 g M hM h4 τ hτ
  obtain ⟨B, O₁, w465270, hB⟩ :=
    w225999 hA w317927 h2 hM hδ w554030 hT hχ
  obtain ⟨L, hL, w903114⟩ := w037259 (g := g) w077124 hA w449987 hM h2
  obtain ⟨R, w474499, w150914⟩ := w099474 (g := g) L hL
  set S₀ := {σ : Matrix (Fin g) (Fin g) ℂ | σ.IsSymm ∧ w700251 c σ ∧
    ∑ i, (σ i i).im ≤ B} with w515817
  have w209012 : IsCompact S₀ := w960635 hc B
  have w874129 : ∀ σ ∈ S₀, w137641 σ := fun σ hσ => w483808 hc hσ.1 hσ.2.1
  set w277870 := ⋃ ρ ∈ R, w078386 ρ '' S₀ with w780594
  have w972609 : IsCompact w277870 := R.isCompact_biUnion fun ρ hρ =>
    w209012.image_of_continuousOn ((w274331 hA (w474499 ρ hρ)).mono w874129)
  have w132710 : ∀ σ ∈ w277870, w137641 σ := by
    intro σ hσ
    obtain ⟨ρ, hρ, σ₀, w645331, rfl⟩ := Set.mem_iUnion₂.1 hσ
    exact (hA g ρ (w474499 ρ hρ) σ₀ (w874129 σ₀ w645331)).2.1
  set w120647 : Set (Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ)) :=
    (fun q : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℝ) × (Fin g → ℝ) =>
      (q.1, q.1 *ᵥ (fun j => (q.2.1 j : ℂ)) + fun j => (q.2.2 j : ℂ))) ''
      (w277870 ×ˢ (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) M) ×ˢ
        (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) M)) with w355943
  have w834004 : IsCompact w120647 := by
    refine (w972609.prod ((isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_Icc))).image ?_
    refine continuous_fst.prodMk ((continuous_fst.matrix_mulVec ?_).add ?_)
    · exact continuous_pi fun j => Complex.continuous_ofReal.comp
        ((continuous_apply j).comp (continuous_fst.comp continuous_snd))
    · exact continuous_pi fun j => Complex.continuous_ofReal.comp
        ((continuous_apply j).comp (continuous_snd.comp continuous_snd))
  have w459675 : w120647 ⊆ {p | w137641 p.1} := by
    rintro _ ⟨q, ⟨hq, -, -⟩, rfl⟩
    exact w132710 _ hq
  have w107972 : ContinuousOn (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      w011706 M p.1 p.2 1 1) {p | w137641 p.1} :=
    (w635249 g M).comp (by fun_prop : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      (p.1, p.2, (1 : ℂ),   (1 : ℂ))).continuousOn fun p hp => hp
  have hF₁ : ContinuousOn (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      w453003 M p.1) w120647 :=
    ((continuous_pi fun c => continuous_apply (Sum.inl c)).comp_continuousOn
      (w107972.mono w459675)).congr fun p _ => by funext c; simp [w011706]
  have hF₂ : ContinuousOn (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      w352600 M p.1 p.2) w120647 :=
    ((continuous_pi fun c => continuous_apply (Sum.inr c)).comp_continuousOn
      (w107972.mono w459675)).congr fun p _ => by funext c; simp [w011706, w352600]
  obtain ⟨m₁, hm₁, w878621⟩ := w608181 w834004 hF₁ fun p hp =>
    w449987 g M p.1 0 hM h2 (w459675 hp)
  obtain ⟨m₂, hm₂, w443909⟩ := w608181 w834004 hF₂ fun p hp =>
    w449987 g M p.1 p.2 hM h2 (w459675 hp)
  set p₀ := w200916 M τ z₀ with hp₀
  refine ⟨(fun q : (Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ)) × ℂ × ℂ =>
      (q.1.1, q.1.2, q.2.1, q.2.2)) '' (w120647 ×ˢ (Metric.closedBall 0 ((‖p₀‖ + 1) / m₁) ×ˢ
        Metric.closedBall 0 ((‖p₀‖ + 1) / m₂))), ?_, ?_,
    {x | (fun c => x (Sum.inl c)) ∈ O₁} ∩ Metric.ball p₀ 1, ?_, ?_⟩
  · exact (w834004.prod (isCompact_closedBall _ _ |>.prod (isCompact_closedBall _ _))).image
      (by fun_prop)
  · rintro _ ⟨q, ⟨hq, -⟩, rfl⟩
    exact w459675 hq
  · refine Filter.inter_mem ?_ (Metric.ball_mem_nhds _ one_pos)
    exact (continuous_pi fun c => continuous_apply (Sum.inl c)).continuousAt.preimage_mem_nhds
      w465270
  · intro τ' z s r hτ' hx
    have h1 : s • w453003 M τ' ∈ O₁ := hx.1
    have hxn : ‖w011706 M τ' z s r‖ < ‖p₀‖ + 1 := norm_lt_of_mem_ball hx.2
    obtain ⟨γ₀, w730233, w248014⟩ := w418967 τ' hτ'
    have w190944 := hB τ' s γ₀ hτ' w730233 w248014 h1
    have w803695 : w078386 γ₀ τ' ∈ S₀ :=
      ⟨(hA g γ₀ w730233 τ' hτ').2.1.1, w248014, w190944⟩
    obtain ⟨ρ, w887066, hcong⟩ := w150914 γ₀ w730233
    have w654351 : ρ * γ₀ ∈ symplecticGroup (Fin g) ℤ := mul_mem (w474499 ρ w887066) w730233
    have hact : w078386 (ρ * γ₀) τ' = w078386 ρ (w078386 γ₀ τ') :=
      (hA g γ₀ w730233 τ' hτ').2.2 ρ (w474499 ρ w887066)
    have w559275 : w078386 (ρ * γ₀) τ' ∈ w277870 := by
      rw [hact]
      exact Set.mem_iUnion₂.2 ⟨ρ, w887066, _, w803695, rfl⟩
    obtain ⟨A, w279884⟩ := w903114 (ρ * γ₀) w654351 hcong τ' hτ'
    obtain ⟨μ₀, hμ₀, w965683⟩ := w279884 0
    obtain ⟨μ₁, hμ₁, w875500⟩ := w279884 z
    rw [mulVec_zero] at w965683
    obtain ⟨a, b, ha, hb, μ₂, hμ₂, w046396⟩ := w647748 hM (w132710 _ w559275) (A *ᵥ z)
    set τ'' := w078386 (ρ * γ₀) τ' with w813094
    set w : Fin g → ℂ := τ'' *ᵥ (fun j => (a j : ℂ)) + fun j => (b j : ℂ) with hw
    have hwK : (τ'', w) ∈ w120647 := ⟨(τ'', a, b), ⟨w559275, fun j _ => ha j, fun j _ => hb j⟩, rfl⟩
    have heq : w011706 M τ'' w (s * μ₀⁻¹) (r * μ₁⁻¹ * μ₂) = w011706 M τ' z s r := by
      funext x
      rcases x with c | c
      · have e := congrFun w965683 c
        simp only [w352600, Pi.smul_apply, smul_eq_mul] at e
        simp only [w011706, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, w453003,
          w667951, e]
        field_simp
      · have e := congrFun w875500 c
        have e' := congrFun w046396 c
        simp only [w352600, Pi.smul_apply, smul_eq_mul] at e e'
        simp only [w011706, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
        rw [mul_assoc (r * μ₁⁻¹), ← e', e]
        field_simp
    refine ⟨(τ'', w, s * μ₀⁻¹, r * μ₁⁻¹ * μ₂), ⟨((τ'', w), s * μ₀⁻¹, r * μ₁⁻¹ * μ₂),
      ⟨hwK, ?_, ?_⟩, rfl⟩, heq⟩
    · rw [mem_closedBall_zero_iff]
      refine w333799 hm₁ (w878621 _ hwK) (le_trans ?_ hxn.le)
      rw [← heq]
      exact w868194 τ'' w _ _
    · rw [mem_closedBall_zero_iff]
      refine w333799 hm₂ (w443909 _ hwK) (le_trans ?_ hxn.le)
      rw [← heq]
      exact w469104 τ'' w _ _

end w439130.w611278
