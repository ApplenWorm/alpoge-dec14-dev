module
public import P.M21670
public import P.M48801

@[expose] public section

namespace w439130.w611278

open Matrix

variable {g : ℕ}

private theorem w869520 : w137641 (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨Matrix.isSymm_one.smul _, ?_⟩
  have h : (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  rw [h]
  exact Matrix.PosDef.one

private theorem w086562 (τ : Matrix (Fin g) (Fin g) ℂ) :
    w078386 1 τ = τ := by
  have h₁ : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
    ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]
  have h₂ : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
    ext i j; simp [Matrix.toBlocks₁₂]
  have h₃ : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₁ = 0 := by
    ext i j; simp [Matrix.toBlocks₂₁]
  have h₄ : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₂ = 1 := by
    ext i j; simp [Matrix.toBlocks₂₂, Matrix.one_apply]
  simp [w078386, w067932, w072645, h₁, h₂, h₃, h₄]

private theorem w483808 {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hs : τ.IsSymm) (hτ : w700251 c τ) : w137641 τ := by
  refine ⟨hs, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, hs.apply i j]
  · rw [star_trivial]
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext h)
    have hsum : 0 < ∑ i, (τ i i).im * x i ^ 2 :=
      Finset.sum_pos' (fun i _ => mul_nonneg (hc.le.trans (hτ.1 i)) (sq_nonneg _))
        ⟨j, Finset.mem_univ _, mul_pos (hc.trans_le (hτ.1 j)) (by positivity)⟩
    exact lt_of_lt_of_le (mul_pos hc hsum) (hτ.2.2.1 x)

private theorem w256963 {c : ℝ} (R : ℝ) (hc : 0 < c) :
    IsCompact {τ : Matrix (Fin g) (Fin g) ℂ |
      τ.IsSymm ∧ w700251 c τ ∧ ∑ j, (τ j j).im ≤ R} := by
  have w046396 : IsCompact (Set.univ.pi fun _ : Fin g => Set.univ.pi fun _ : Fin g =>
      Metric.closedBall (0 : ℂ) (1 / 2 + R / c) : Set (Matrix (Fin g) (Fin g) ℂ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine w046396.of_isClosed_subset ?_ ?_
  · have he : ∀ i j, Continuous fun τ : Matrix (Fin g) (Fin g) ℂ => τ i j :=
      fun i j => continuous_id.matrix_elem i j
    have hY : Continuous fun τ : Matrix (Fin g) (Fin g) ℂ => τ.map Complex.im :=
      continuous_id.matrix_map Complex.continuous_im
    simp only [w700251, Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_eq continuous_id.matrix_transpose continuous_id).inter
      (((isClosed_iInter fun i => isClosed_le continuous_const
        (Complex.continuous_im.comp (he i i))).inter
      ((isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le
        (continuous_const.mul (Complex.continuous_im.comp (he i j)).abs)
        ((Complex.continuous_im.comp (he i i)).min (Complex.continuous_im.comp (he j j)))).inter
      ((isClosed_iInter fun m => isClosed_le
        (continuous_const.mul (continuous_finsetSum _ fun i _ =>
          (Complex.continuous_im.comp (he i i)).mul continuous_const))
        (continuous_const.dotProduct (hY.matrix_mulVec continuous_const))).inter
      (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le
        (Complex.continuous_re.comp (he i j)).abs continuous_const)))).inter
      (isClosed_le (continuous_finsetSum _ fun j _ => Complex.continuous_im.comp (he j j))
        continuous_const))
  · rintro τ ⟨-, hτ, hR⟩
    simp only [Set.mem_pi, Set.mem_univ, Metric.mem_closedBall, dist_zero_right, forall_const]
    intro i j
    have hii : (τ i i).im ≤ R := by
      refine le_trans ?_ hR
      exact Finset.single_le_sum (f := fun j => (τ j j).im)
        (fun j _ => hc.le.trans (hτ.1 j)) (Finset.mem_univ i)
    have w588651 : |(τ i j).im| ≤ R / c := by
      rw [le_div_iff₀ hc, mul_comm]
      exact ((hτ.2.1 i j).trans (min_le_left _ _)).trans hii
    calc ‖τ i j‖ ≤ |(τ i j).re| + |(τ i j).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 1 / 2 + R / c := add_le_add (hτ.2.2.2 i j) w588651

theorem w180274 : w259800 := by
  intro g c a ι _ _ F hc ha w418967 hcont w063764 w421684
  set s : ι → Matrix (Fin g) (Fin g) ℂ → ℝ :=
    fun i τ => ‖F i τ‖ * (τ.map Complex.im).det ^ a with w333378
  have hnn : ∀ i τ, w137641 τ → 0 ≤ s i τ := fun i τ hτ =>
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hτ.2.det_pos.le a)
  have w208364 : ∀ j τ, w137641 τ →
      ∃ k τ', w137641 τ' ∧ w700251 c τ' ∧ s j τ = s k τ' := by
    intro j τ hτ
    obtain ⟨γ, hγ, w278049⟩ := w418967 τ hτ
    obtain ⟨-, w131380, hmul⟩ := w998996 g γ hγ τ hτ
    let w142515 : symplecticGroup (Fin g) ℤ := ⟨γ, hγ⟩
    have hinv : ((w142515⁻¹ : symplecticGroup (Fin g) ℤ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
        ∈ symplecticGroup (Fin g) ℤ := (w142515⁻¹).2
    obtain ⟨k, hk⟩ := w063764 _ hinv j
    refine ⟨k, _, w131380, w278049, ?_⟩
    have h1 : w078386 ((w142515⁻¹ : symplecticGroup (Fin g) ℤ) :
        Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (w078386 γ τ) = τ := by
      rw [← hmul _ hinv]
      have h2 : ((w142515⁻¹ : symplecticGroup (Fin g) ℤ) :
          Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) * γ = 1 :=
        congrArg Subtype.val (inv_mul_cancel w142515)
      rw [h2, w086562]
    have h3 := hk _ w131380
    rw [h1] at h3
    exact h3
  obtain ⟨τr, w709234⟩ : ∃ τ, w137641 τ ∧ w700251 c τ := by
    obtain ⟨γ, hγ, w278049⟩ := w418967 _ w869520
    exact ⟨_, (w998996 g γ hγ _ w869520).2.1, w278049⟩
  suffices H : ∃ i τ₀, w137641 τ₀ ∧ w700251 c τ₀ ∧
      ∀ j τ, w137641 τ → w700251 c τ → s j τ ≤ s i τ₀ by
    obtain ⟨i, τ₀, h0, w408943, hmax⟩ := H
    refine ⟨i, τ₀, h0, w408943, fun j τ hτ => ?_⟩
    obtain ⟨k, τ', h', h'r, he⟩ := w208364 j τ hτ
    show s j τ ≤ s i τ₀
    rw [he]
    exact hmax k τ' h' h'r
  by_cases hpos : ∃ i τ, w137641 τ ∧ w700251 c τ ∧ 0 < s i τ
  swap
  · push Not at hpos
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact ⟨i₀, τr, w709234.1, w709234.2, fun j τ hτ w515589 =>
      (hpos j τ hτ w515589).trans (hnn i₀ τr w709234.1)⟩
  obtain ⟨i₁, τ₁, h₁, w360239, w593060⟩ := hpos
  obtain ⟨R, hR⟩ := w421684 (s i₁ τ₁ / 2) (by positivity)
  have hK := w256963 (g := g) R hc
  set K := {τ : Matrix (Fin g) (Fin g) ℂ |
    τ.IsSymm ∧ w700251 c τ ∧ ∑ j, (τ j j).im ≤ R} with w347109
  have hKs : K ⊆ {τ | w137641 τ} := fun τ hτ => w483808 hc hτ.1 hτ.2.1
  have w269667 : τ₁ ∈ K := by
    refine ⟨h₁.1, w360239, ?_⟩
    by_contra h
    push Not at h
    have := hR i₁ τ₁ h₁ w360239 h.le
    linarith
  have w991704 : ∀ i, ContinuousOn (s i) K := fun i =>
    ((hcont i).mono hKs).norm.mul ((Real.continuous_rpow_const ha).comp
      (continuous_id.matrix_map Complex.continuous_im).matrix_det).continuousOn
  choose w514633 w770460 w496711 using fun i => hK.exists_isMaxOn ⟨τ₁, w269667⟩ (w991704 i)
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => s i (w514633 i)
  refine ⟨i, w514633 i, hKs (w770460 i), (w770460 i).2.1, fun j τ hτ w515589 => ?_⟩
  by_cases ht : R ≤ ∑ j, (τ j j).im
  · have h4 := hR j τ hτ w515589 ht
    have h5 : s i₁ τ₁ ≤ s i₁ (w514633 i₁) := isMaxOn_iff.mp (w496711 i₁) τ₁ w269667
    have w911673 := hi i₁
    linarith
  · push Not at ht
    exact (isMaxOn_iff.mp (w496711 j) τ ⟨hτ.1, w515589, ht.le⟩).trans (hi j)

end w439130.w611278
