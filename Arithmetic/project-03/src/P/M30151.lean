module
public import P.M35908

noncomputable section

namespace w439130.w611278

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

private lemma w245602 {M : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (w : Fin g → ℂ) (m q : Fin g → ℤ) (c : w935068 g M) :
    w304546 M τ (w + τ *ᵥ w905737 ((M : ℤ) • m) + w905737 ((M : ℤ) • q)) c =
      exp (-(Real.pi * I * (w905737 ((M : ℤ) • m) ⬝ᵥ τ *ᵥ w905737 ((M : ℤ) • m))) -
        2 * Real.pi * I * (w905737 ((M : ℤ) • m) ⬝ᵥ w)) * w304546 M τ w c := by
  have w646646 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  set m' : Fin g → ℂ := w905737 ((M : ℤ) • m) with hm'
  set q' : Fin g → ℂ := w905737 ((M : ℤ) • q) with hq'
  have key : ∀ u : Fin g → ℂ, (u + m') ⬝ᵥ τ *ᵥ (u + m') =
      u ⬝ᵥ τ *ᵥ u + 2 * (u ⬝ᵥ τ *ᵥ m') + m' ⬝ᵥ τ *ᵥ m' := by
    intro u
    have hs : m' ⬝ᵥ τ *ᵥ u = u ⬝ᵥ τ *ᵥ m' := by
      rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hτ.eq]
    simp only [mulVec_add, dotProduct_add, add_dotProduct, hs]
    ring
  unfold w304546
  conv_rhs => rw [← (Equiv.addRight ((M : ℤ) • m)).tsum_eq, ← tsum_mul_left]
  congr 1
  funext n
  simp only [Equiv.coe_addRight]
  set bM : Fin g → ℂ := fun j => ((c.2 j : ℕ) : ℂ) / M with w774095
  set u : Fin g → ℂ := fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M with hu
  have w573381 : (fun j => (((n + (M : ℤ) • m) j : ℤ) : ℂ) + ((c.1 j : ℕ) : ℂ) / M) = u + m' := by
    funext j
    simp [hu, hm', w905737]
    ring
  have hz : (fun j => (w + τ *ᵥ m' + q') j + ((c.2 j : ℕ) : ℂ) / M) =
      (w + bM) + τ *ᵥ m' + q' := by
    funext j
    simp [w774095]
    ring
  have hw : (fun j => w j + ((c.2 j : ℕ) : ℂ) / M) = w + bM := by
    funext j
    simp [w774095]
  simp only [w573381, hz, hw]
  rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨∑ j, (n j * ((M : ℤ) * q j) + ((c.1 j : ℕ) : ℤ) * q j - m j * ((c.2 j : ℕ) : ℤ)), ?_⟩
  have hN : u ⬝ᵥ q' - m' ⬝ᵥ bM = ((∑ j, (n j * ((M : ℤ) * q j) + ((c.1 j : ℕ) : ℤ) * q j -
      m j * ((c.2 j : ℕ) : ℤ)) : ℤ) : ℂ) := by
    simp only [dotProduct, hu, hq', hm', w774095, w905737, ← Finset.sum_sub_distrib, Pi.smul_apply,
      smul_eq_mul]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  rw [key]
  simp only [dotProduct_add, add_dotProduct]
  linear_combination (2 * Real.pi * I) * hN

private def w751260 (D : Matrix (Fin g) (Fin g) ℂ) : w574215 g → ℂ :=
  fun p => if p.1.1 = p.1.2 then D p.1.1 p.1.1 / 2 else D p.1.1 p.1.2

private lemma w696507 : Continuous (w751260 (g := g)) := by
  refine continuous_pi fun p => ?_
  by_cases h : p.1.1 = p.1.2
  · simp only [w751260, h, ite_true]
    fun_prop
  · simp only [w751260, h, ite_false]
    fun_prop

private lemma w355566 {D : Matrix (Fin g) (Fin g) ℂ} (hD : D.IsSymm) :
    ∑ p, w751260 D p • w629181 p = D := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, w629181, Matrix.add_apply,
    Matrix.single_apply, smul_eq_mul]
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [Fintype.sum_eq_single ⟨(i, j), hij.le⟩]
    · simp [w751260, hij.ne]
    · intro p hp
      have h1 : ¬ (p.1.1 = i ∧ p.1.2 = j) := fun h => hp (Subtype.ext (Prod.ext h.1 h.2))
      have h2 : ¬ (p.1.2 = i ∧ p.1.1 = j) := fun h => by
        have := p.2; rw [h.1, h.2] at this; exact absurd hij (not_lt.mpr this)
      simp [h1, h2]
  · rw [Fintype.sum_eq_single ⟨(i, i), le_rfl⟩]
    · simp [w751260]; ring
    · intro p hp
      have h1 : ¬ (p.1.1 = i ∧ p.1.2 = i) := fun h => hp (Subtype.ext (Prod.ext h.1 h.2))
      have h2 : ¬ (p.1.2 = i ∧ p.1.1 = i) := fun h => h1 ⟨h.2, h.1⟩
      simp [h1, h2]
  · rw [Fintype.sum_eq_single ⟨(j, i), hij.le⟩]
    · simp [w751260, hij.ne, hD.apply]
    · intro p hp
      have h1 : ¬ (p.1.1 = i ∧ p.1.2 = j) := fun h => by
        have := p.2; rw [h.1, h.2] at this; exact absurd hij (not_lt.mpr this)
      have h2 : ¬ (p.1.2 = i ∧ p.1.1 = j) := fun h => hp (Subtype.ext (Prod.ext h.2 h.1))
      simp [h1, h2]

private lemma w198545 (hS : w639254) {M : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) {w : Fin g → ℂ} (c : w935068 g M)
    {w670117 : ℕ → Matrix (Fin g) (Fin g) ℂ} {ws : ℕ → Fin g → ℂ} (hsym : ∀ k, (w670117 k).IsSymm)
    (w925897 : Tendsto w670117 atTop (𝓝 τ)) (hws : Tendsto ws atTop (𝓝 w)) :
    Tendsto (fun k => w304546 M (w670117 k) (ws k) c) atTop (𝓝 (w304546 M τ w c)) := by
  obtain ⟨ε, hε, -, hcd⟩ := hS g M τ hτ
  have hcont : ContinuousAt (fun p : (w574215 g → ℂ) × (Fin g → ℂ) =>
      w304546 M (w730529 τ p.1) p.2 c) (0, w) :=
    (hcd c).continuousOn.continuousAt
      ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨by simpa using hε, trivial⟩)
  have h1 : Tendsto (fun k => w751260 (w670117 k - τ)) atTop (𝓝 0) := by
    have := ((w696507.comp
      (continuous_id.sub (continuous_const (y := τ)))).tendsto τ).comp w925897
    have h0 : w751260 (0 : Matrix (Fin g) (Fin g) ℂ) = 0 := by
      ext p; simp [w751260]
    simpa [Function.comp_def, h0] using this
  have := hcont.tendsto.comp (h1.prodMk_nhds hws)
  have w003287 : ∀ k, w730529 τ (w751260 (w670117 k - τ)) = w670117 k := fun k => by
    rw [w730529, w355566 ((hsym k).sub hτ.1)]; abel
  have h0 : w730529 τ 0 = τ := by simp [w730529]
  convert this using 2 with k
  · simp only [Function.comp_apply, w003287]
  · simp only [h0]


private lemma w483808 {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hs : τ.IsSymm) (hr : w700251 c τ) : w137641 τ := by
  refine ⟨hs, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, hs.apply i j]
  · intro x hx
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have h1 := hr.2.2.1 x
    have hpos : 0 < ∑ k, (τ k k).im * x k ^ 2 := by
      apply Finset.sum_pos' (fun k _ => mul_nonneg (hc.le.trans (hr.1 k)) (sq_nonneg _))
      exact ⟨i, Finset.mem_univ _, mul_pos (hc.trans_le (hr.1 i))
        (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi)))⟩
    simpa using (mul_pos hc hpos).trans_le h1

private lemma w329295 {c : ℝ} (hc : 0 < c) (R : ℝ) :
    IsCompact {τ : Matrix (Fin g) (Fin g) ℂ |
      τ.IsSymm ∧ w700251 c τ ∧ ∑ i, (τ i i).im ≤ R} := by
  apply IsCompact.of_isClosed_subset (isCompact_univ_pi fun i =>
    isCompact_univ_pi fun j => isCompact_closedBall (0 : ℂ) (1 / 2 + R / c))
  · have w418967 : IsClosed {τ : Matrix (Fin g) (Fin g) ℂ | w700251 c τ} := by
      simp only [w700251, Set.ofPred_and, Set.ofPred_forall]
      refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
      · exact isClosed_iInter fun i => isClosed_le continuous_const
          (Complex.continuous_im.comp (continuous_id.matrix_elem i i))
      · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le
          (continuous_const.mul (Complex.continuous_im.comp
            (continuous_id.matrix_elem i j)).abs)
          ((Complex.continuous_im.comp (continuous_id.matrix_elem i i)).min
            (Complex.continuous_im.comp (continuous_id.matrix_elem j j)))
      · refine isClosed_iInter fun m => isClosed_le ?_ ?_
        · exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
            (Complex.continuous_im.comp (continuous_id.matrix_elem i i)).mul continuous_const)
        · simp only [dotProduct, mulVec, Matrix.map_apply]
          exact continuous_finsetSum _ fun i _ => continuous_const.mul
            (continuous_finsetSum _ fun j _ =>
              (Complex.continuous_im.comp (continuous_id.matrix_elem i j)).mul continuous_const)
      · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le
          (Complex.continuous_re.comp (continuous_id.matrix_elem i j)).abs continuous_const
    simp only [Set.ofPred_and]
    refine IsClosed.inter ?_ (IsClosed.inter w418967 ?_)
    · exact isClosed_eq continuous_id.matrix_transpose continuous_id
    · exact isClosed_le (continuous_finsetSum _ fun i _ =>
        Complex.continuous_im.comp (continuous_id.matrix_elem i i)) continuous_const
  · rintro τ ⟨hs, hr, w592256⟩
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Metric.mem_closedBall, dist_zero_right]
    intro i j
    have hii : (τ i i).im ≤ R :=
      (Finset.single_le_sum (fun k _ => hc.le.trans (hr.1 k)) (Finset.mem_univ i)).trans w592256
    have hij : |(τ i j).im| ≤ R / c := by
      rw [le_div_iff₀ hc]
      nlinarith [hr.2.1 i j, min_le_left (τ i i).im (τ j j).im]
    calc ‖τ i j‖ ≤ |(τ i j).re| + |(τ i j).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 1 / 2 + R / c := by linarith [hr.2.2.2 i j]


private lemma w570300 {M : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : w137641 τ) (w : Fin g → ℂ) :
    ∃ m q : Fin g → ℤ, ‖w - τ *ᵥ w905737 ((M : ℤ) • m) - w905737 ((M : ℤ) • q)‖ ≤
      M * (∑ i, ∑ j, ‖τ i j‖ + 1) := by
  classical
  set Y : Matrix (Fin g) (Fin g) ℝ := τ.map Complex.im with hY
  have w557112 : IsUnit Y.det := (hτ.2.det_pos).ne'.isUnit
  set a : Fin g → ℝ := Y⁻¹ *ᵥ (fun j => (w j).im) with ha
  have w817816 : Y *ᵥ a = fun j => (w j).im := by
    rw [ha, mulVec_mulVec, mul_nonsing_inv _ w557112, one_mulVec]
  set b : Fin g → ℝ := fun i => (w i - ∑ j, τ i j * (a j : ℂ)).re with hb
  have w898045 : ∀ i, w i - ∑ j, τ i j * (a j : ℂ) = (b i : ℂ) := by
    intro i
    apply Complex.ext
    · simp [hb]
    · have h := congrFun w817816 i
      simp only [mulVec, dotProduct, hY, map_apply] at h
      simp [Complex.im_sum, Complex.mul_im, h]
  have w931902 : (0 : ℝ) < M := by exact_mod_cast hM
  have hfl : ∀ x : ℝ, 0 ≤ x - M * ⌊x / M⌋ ∧ x - M * ⌊x / M⌋ ≤ M := by
    intro x
    have h1 := Int.floor_le (x / M)
    have h2 := Int.lt_floor_add_one (x / M)
    rw [le_div_iff₀ w931902] at h1
    rw [div_lt_iff₀ w931902] at h2
    constructor <;> nlinarith
  refine ⟨fun j => ⌊a j / M⌋, fun j => ⌊b j / M⌋, ?_⟩
  have key : ∀ i, (w - τ *ᵥ w905737 ((M : ℤ) • fun j => ⌊a j / M⌋) -
      w905737 ((M : ℤ) • fun j => ⌊b j / M⌋)) i =
      ∑ j, τ i j * ((a j - M * ⌊a j / M⌋ : ℝ) : ℂ) + ((b i - M * ⌊b i / M⌋ : ℝ) : ℂ) := by
    intro i
    have h := w898045 i
    simp only [Pi.sub_apply, mulVec, dotProduct, w905737, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [← h]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hnn : (0 : ℝ) ≤ M * (∑ i, ∑ j, ‖τ i j‖ + 1) := by positivity
  rw [pi_norm_le_iff_of_nonneg hnn]
  intro i
  rw [key i]
  calc ‖∑ j, τ i j * ((a j - M * ⌊a j / M⌋ : ℝ) : ℂ) + ((b i - M * ⌊b i / M⌋ : ℝ) : ℂ)‖
      ≤ ∑ j, ‖τ i j‖ * M + M := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ => ?_)) ?_)
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [hfl (a j)], (hfl (a j)).2⟩)
            (norm_nonneg _)
        · rw [Complex.norm_real, Real.norm_eq_abs]
          exact abs_le.2 ⟨by linarith [hfl (b i)], (hfl (b i)).2⟩
    _ ≤ M * (∑ i, ∑ j, ‖τ i j‖ + 1) := by
        rw [← Finset.sum_mul]
        have : ∑ j, ‖τ i j‖ ≤ ∑ i, ∑ j, ‖τ i j‖ :=
          Finset.single_le_sum (f := fun i => ∑ j, ‖τ i j‖)
            (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ i)
        nlinarith


private lemma w554204 {ι : Type*} {a : ℕ → ℂ} {v : ℕ → ι → ℂ}
    {v₀ x : ι → ℂ} (w573381 : Tendsto v atTop (𝓝 v₀)) (hx : Tendsto (fun k => a k • v k) atTop (𝓝 x))
    (w713276 : v₀ ≠ 0) : ∃ b : ℂ, x = b • v₀ := by
  obtain ⟨i, hi⟩ : ∃ i, v₀ i ≠ 0 := by
    by_contra h
    push Not at h
    exact w713276 (funext h)
  have w731994 : Tendsto (fun k => v k i) atTop (𝓝 (v₀ i)) := (tendsto_pi_nhds.mp w573381) i
  have hxi : Tendsto (fun k => a k * v k i) atTop (𝓝 (x i)) := (tendsto_pi_nhds.mp hx) i
  have ha : Tendsto a atTop (𝓝 (x i / v₀ i)) := by
    refine (hxi.div w731994 hi).congr' ?_
    filter_upwards [w731994.eventually_ne hi] with k hk
    simp only [Pi.div_apply]
    field_simp
  exact ⟨x i / v₀ i, tendsto_nhds_unique hx (ha.smul w573381)⟩

private lemma w086562 (τ : Matrix (Fin g) (Fin g) ℂ) :
    w078386 (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) τ = τ := by
  have w341140 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
    ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]
  have w824796 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
    ext i j; simp [Matrix.toBlocks₁₂]
  have w240154 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₁ = 0 := by
    ext i j; simp [Matrix.toBlocks₂₁]
  have w810077 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₂ = 1 := by
    ext i j; simp [Matrix.toBlocks₂₂, Matrix.one_apply]
  simp only [w078386, w067932, w072645, w341140, w824796, w240154, w810077]
  simp

private lemma w108073 (w301784 : w826121)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) :
    ∃ τ₀, w137641 τ₀ ∧ w078386 γ τ₀ = τ := by
  have hinv : γ⁻¹ ∈ symplecticGroup (Fin g) ℤ := by
    have h := (⟨γ, hγ⟩⁻¹ : symplecticGroup (Fin g) ℤ).2
    rwa [SymplecticGroup.coe_inv'] at h
  refine ⟨w078386 γ⁻¹ τ, (w301784 g _ hinv τ hτ).2.1, ?_⟩
  rw [← (w301784 g _ hinv τ hτ).2.2 γ hγ, Matrix.mul_nonsing_inv _ (SymplecticGroup.symplectic_det hγ),
    w086562]

private lemma w674644 {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M)
    (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) (h : w935068 g 2) :
    ∃ c : w935068 g M, w304546 M τ w c = w304546 2 τ w h := by
  obtain ⟨k, rfl⟩ := h2
  have hk : 0 < k := by omega
  have hlt : ∀ a : Fin 2, k * (a : ℕ) < 2 * k := fun a => by
    have := a.isLt
    interval_cases (a : ℕ) <;> omega
  have key : ∀ a : ℕ, ((k * a : ℕ) : ℂ) / ((2 * k : ℕ) : ℂ) = (a : ℂ) / ((2 : ℕ) : ℂ) := by
    intro a
    have : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    push_cast
    field_simp
  refine ⟨(fun j => ⟨k * h.1 j, hlt _⟩, fun j => ⟨k * h.2 j, hlt _⟩), ?_⟩
  simp only [w304546, key]

private lemma w312247 {M : ℕ} (hM : 0 < M)
    (π : ℕ → w935068 g M ≃ w935068 g M) (ζ : ℕ → w935068 g M → ℂ)
    (hζ : ∀ k c, ζ k c ^ (8 * M ^ 2) = 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ π₀ w183258, ∀ k, π (φ k) = π₀ ∧ ζ (φ k) = w183258 := by
  let S : Set ((w935068 g M ≃ w935068 g M) × (w935068 g M → ℂ)) :=
    Set.univ ×ˢ Set.pi Set.univ (fun _ => {z : ℂ | z ^ (8 * M ^ 2) = 1})
  have hroots : {z : ℂ | z ^ (8 * M ^ 2) = 1}.Finite := by
    refine (Polynomial.nthRoots (8 * M ^ 2) (1 : ℂ)).toFinset.finite_toSet.subset fun z hz => ?_
    simpa [Polynomial.mem_nthRoots (by positivity : 0 < 8 * M ^ 2)] using hz
  have hfin : S.Finite := Set.finite_univ.prod (Set.Finite.pi fun _ => hroots)
  have := hfin.to_subtype
  let f : ℕ → S := fun k => ⟨(π k, ζ k), ⟨trivial, fun c _ => hζ k c⟩⟩
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber f
  replace hy := Set.infinite_coe_iff.mp hy
  refine ⟨Nat.nth (fun k => f k ∈ ({y} : Set S)), Nat.nth_strictMono hy, y.1.1, y.1.2,
    fun k => ?_⟩
  have h := congrArg Subtype.val (Set.mem_singleton_iff.mp (Nat.nth_mem_of_infinite hy k))
  exact Prod.ext_iff.mp h

private lemma w936968 (w301784 : w826121)
    (w898539 : w639254) (w177808 : w461697) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {C δ : ℝ} (hδ : 0 < δ)
    (hB : ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → w700251 c₀ τ →
      (∃ c' : w935068 g M, δ ≤ ‖w667951 M τ c'‖) ∧
      (∀ c' : w935068 g M, ‖w667951 M τ c'‖ ≤ C) ∧
      ∀ T : Finset (w935068 g M), w699993 M T →
        ‖eval (w453003 M τ) (w787330 T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im)))
    (π₀ : w935068 g M ≃ w935068 g M) (w183258 : w935068 g M → ℂ)
    (w856923 : ∀ c, w183258 c ^ (8 * M ^ 2) = 1)
    (w651083 : ∀ T : Finset (w935068 g M), w699993 M T →
      w699993 M (T.map π₀.toEmbedding))
    (γ : ℕ → Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (hγ : ∀ k, γ k ∈ symplecticGroup (Fin g) ℤ)
    (w365541 : ∀ k, ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
      ∃ (s : ℂ) (A N : Matrix (Fin g) (Fin g) ℂ), s ≠ 0 ∧ IsUnit A.det ∧
        ∀ (z : Fin g → ℂ) (c : w935068 g M),
          w304546 M (w078386 (γ k) τ) (A *ᵥ z) (π₀ c) =
            s * w183258 c * exp (Real.pi * I * (z ⬝ᵥ N *ᵥ z)) * w304546 M τ z c)
    (τ : ℕ → Matrix (Fin g) (Fin g) ℂ) (hτ : ∀ k, w137641 (τ k))
    (w632602 : ∀ k, w700251 c₀ (w078386 (γ k) (τ k)))
    (z : ℕ → Fin g → ℂ) (s r : ℕ → ℂ) {x : w935068 g M ⊕ w935068 g M → ℂ}
    (w960908 : Tendsto (fun k => Sum.elim (s k • w453003 M (τ k))
      (r k • fun c => w304546 M (τ k) (z k) c)) atTop (𝓝 x))
    {T : Finset (w935068 g M)} (hT : w699993 M T)
    (w318454 : eval (fun c => x (Sum.inl c)) (w787330 T) ≠ 0) :
    x ∈ w399290 g M := by
  set U := fun k => Sum.elim (s k • w453003 M (τ k))
    (r k • fun c => w304546 M (τ k) (z k) c) with hU
  choose σ A N hσ hA hN using fun k => w365541 k (τ k) (hτ k)
  set τ' := fun k => w078386 (γ k) (τ k) with w119154
  have hτ' : ∀ k, w137641 (τ' k) := fun k => (w301784 g _ (hγ k) _ (hτ k)).2.1
  have w910510 : ∀ c, w183258 c ≠ 0 := fun c h => by
    have := w856923 c
    rw [h, zero_pow (by positivity)] at this
    exact zero_ne_one this
  have w494154 : ∀ c, ‖w183258 c‖ = 1 := fun c => norm_eq_one_of_pow_eq_one (w856923 c) (by positivity)
  set lam : ℕ → ℂ := fun k => s k * (σ k)⁻¹ with w605702
  set v : ℕ → w935068 g M → ℂ :=
    fun k c => (w183258 c)⁻¹ * w304546 M (τ' k) 0 (π₀ c) with w573381
  have w623877 : ∀ k c, U k (Sum.inl c) = lam k * v k c := by
    intro k c
    have h := hN k 0 c
    simp only [mulVec_zero, dotProduct_zero, mul_zero, Complex.exp_zero, mul_one] at h
    simp only [hU, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, w453003, w667951, w605702, w573381,
      w119154, h]
    field_simp [hσ k, w910510 c]
  choose m q w125084 using fun k => w570300 hM (hτ' k) (A k *ᵥ z k)
  set w : ℕ → Fin g → ℂ := fun k => A k *ᵥ z k - τ' k *ᵥ w905737 ((M : ℤ) • m k) -
    w905737 ((M : ℤ) • q k) with hw
  set mu : ℕ → ℂ := fun k => r k * (σ k * exp (Real.pi * I * (z k ⬝ᵥ N k *ᵥ z k)))⁻¹ *
    exp (-(Real.pi * I * (w905737 ((M : ℤ) • m k) ⬝ᵥ τ' k *ᵥ w905737 ((M : ℤ) • m k))) -
      2 * Real.pi * I * (w905737 ((M : ℤ) • m k) ⬝ᵥ w k)) with w952903
  set v2 : ℕ → w935068 g M → ℂ :=
    fun k c => (w183258 c)⁻¹ * w304546 M (τ' k) (w k) (π₀ c) with w291978
  have w522194 : ∀ k c, U k (Sum.inr c) = mu k * v2 k c := by
    intro k c
    have h1 := hN k (z k) c
    have h2 := w245602 hM (hτ' k).1 (w k) (m k) (q k) (π₀ c)
    have hsum : w k + τ' k *ᵥ w905737 ((M : ℤ) • m k) + w905737 ((M : ℤ) • q k) =
        A k *ᵥ z k := by
      simp only [hw]
      abel
    rw [hsum] at h2
    simp only [w119154] at h2
    rw [h2] at h1
    simp only [hU, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, w952903, w291978]
    have he : exp (Real.pi * I * (z k ⬝ᵥ N k *ᵥ z k)) ≠ 0 := Complex.exp_ne_zero _
    have hθ : w304546 M (τ k) (z k) c = (σ k * w183258 c * exp (Real.pi * I *
        (z k ⬝ᵥ N k *ᵥ z k)))⁻¹ * (exp (-(Real.pi * I * (w905737 ((M : ℤ) • m k) ⬝ᵥ
        τ' k *ᵥ w905737 ((M : ℤ) • m k))) - 2 * Real.pi * I * (w905737 ((M : ℤ) • m k) ⬝ᵥ
        w k)) * w304546 M (τ' k) (w k) (π₀ c)) := by
      rw [h1]
      field_simp [hσ k, w910510 c, he]
    rw [hθ]
    field_simp [hσ k, w910510 c, he]
  obtain ⟨w496364, w955620⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto U w960908)
  have w886258 : ∀ k, ‖lam k‖ ≤ w496364 / δ := by
    intro k
    obtain ⟨c', hc'⟩ := (hB (τ' k) (hτ' k) (w632602 k)).1
    have h1 : ‖U k (Sum.inl (π₀.symm c'))‖ ≤ w496364 :=
      (norm_le_pi_norm (U k) _).trans (w955620 _ ⟨k, rfl⟩)
    rw [w623877, w573381] at h1
    simp only [Equiv.apply_symm_apply, norm_mul, norm_inv, w494154, inv_one, one_mul] at h1
    rw [le_div_iff₀ hδ]
    exact (mul_le_mul_of_nonneg_left hc' (norm_nonneg _)).trans h1
  have w613870 : ∀ k, eval (fun c => U k (Sum.inl c)) (w787330 T) =
      ∏ c ∈ T, U k (Sum.inl c) := fun k => by simp [w787330, map_prod]
  have w566926 : ∀ k, ‖eval (fun c => U k (Sum.inl c)) (w787330 T)‖ ≤
      (w496364 / δ) ^ T.card * (C * Real.exp (-(δ * ∑ i, (τ' k i i).im))) := by
    intro k
    have hT' := (hB (τ' k) (hτ' k) (w632602 k)).2.2 _ (w651083 T hT)
    have he : eval (w453003 M (τ' k)) (w787330 (T.map π₀.toEmbedding)) =
        ∏ c ∈ T, w304546 M (τ' k) 0 (π₀ c) := by
      simp [w787330, map_prod, w453003, w667951, Finset.prod_map]
    rw [he] at hT'
    rw [w613870, norm_prod]
    simp only [w623877, w573381, norm_mul, norm_inv, w494154, inv_one, one_mul]
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← norm_prod]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (w886258 k) _) hT' (norm_nonneg _)
      (pow_nonneg ((norm_nonneg _).trans (w886258 0)) _)
  have w013075 : Tendsto (fun k => eval (fun c => U k (Sum.inl c)) (w787330 T)) atTop
      (𝓝 (eval (fun c => x (Sum.inl c)) (w787330 T))) := by
    have w721131 : ∀ c, Tendsto (fun k => U k (Sum.inl c)) atTop (𝓝 (x (Sum.inl c))) :=
      fun c => (tendsto_pi_nhds.mp w960908) (Sum.inl c)
    simp only [w613870]
    rw [show eval (fun c => x (Sum.inl c)) (w787330 T) = ∏ c ∈ T, x (Sum.inl c) by
      simp [w787330, map_prod]]
    exact tendsto_finsetProd _ fun c _ => w721131 c
  set η := ‖eval (fun c => x (Sum.inl c)) (w787330 T)‖ / 2 with hη
  have w458178 : 0 < η := by positivity
  have w000881 : ∀ᶠ k in atTop, η < ‖eval (fun c => U k (Sum.inl c)) (w787330 T)‖ :=
    w013075.norm.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr w318454)))
  set K := (w496364 / δ) ^ T.card * C with hK
  set R := (Real.log K - Real.log η) / δ with hR
  have w592256 : ∀ᶠ k in atTop, ∑ i, (τ' k i i).im ≤ R := by
    filter_upwards [w000881] with k hk
    have h := hk.trans_le (w566926 k)
    rw [← mul_assoc, ← hK] at h
    have hK0 : 0 < K := by
      by_contra hK0
      push Not at hK0
      have : K * Real.exp (-(δ * ∑ i, (τ' k i i).im)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hK0 (Real.exp_pos _).le
      linarith
    have hl := Real.log_lt_log w458178 h
    rw [Real.log_mul hK0.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
    rw [hR, le_div_iff₀ hδ]
    linarith
  have w450980 : ∃ᶠ k in atTop, τ' k ∈ {τ : Matrix (Fin g) (Fin g) ℂ |
      τ.IsSymm ∧ w700251 c₀ τ ∧ ∑ i, (τ i i).im ≤ R} :=
    (w592256.mono fun k hk => ⟨(hτ' k).1, w632602 k, hk⟩).frequently
  have : FirstCountableTopology (Matrix (Fin g) (Fin g) ℂ) :=
    inferInstanceAs (FirstCountableTopology (Fin g → Fin g → ℂ))
  obtain ⟨w670117, ⟨w780012, w570026, -⟩, φ₁, hφ₁, w432129⟩ :=
    (w329295 hc₀ R).tendsto_subseq' w450980
  have w925897 : w137641 w670117 := w483808 hc₀ w780012 w570026
  have hβ : Tendsto (fun k => (M : ℝ) * (∑ i, ∑ j, ‖τ' (φ₁ k) i j‖ + 1)) atTop
      (𝓝 ((M : ℝ) * (∑ i, ∑ j, ‖w670117 i j‖ + 1))) := by
    refine ((tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_).add
      tendsto_const_nhds).const_mul _
    exact ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp w432129) i)) j).norm
  obtain ⟨w700898, w573568⟩ := hβ.bddAbove_range
  have hwball : ∀ k, w (φ₁ k) ∈ Metric.closedBall (0 : Fin g → ℂ) w700898 := fun k => by
    rw [mem_closedBall_zero_iff]
    exact (w125084 (φ₁ k)).trans (w573568 ⟨k, rfl⟩)
  obtain ⟨ws, -, φ₂, hφ₂, w125222⟩ := (isCompact_closedBall (0 : Fin g → ℂ) w700898).tendsto_subseq hwball
  set ψ := φ₁ ∘ φ₂ with hψ
  have w966328 : StrictMono ψ := hφ₁.comp hφ₂
  have w660011 : Tendsto (fun k => τ' (ψ k)) atTop (𝓝 w670117) := w432129.comp hφ₂.tendsto_atTop
  have w734630 : Tendsto (fun k => w (ψ k)) atTop (𝓝 ws) := w125222
  have w146055 : Tendsto (fun k => U (ψ k)) atTop (𝓝 x) := w960908.comp w966328.tendsto_atTop
  have w286388 : Tendsto (fun k => v (ψ k)) atTop
      (𝓝 fun c => (w183258 c)⁻¹ * w304546 M w670117 0 (π₀ c)) :=
    tendsto_pi_nhds.mpr fun c => (w198545 w898539 w925897 (π₀ c) (fun k => (hτ' _).1)
      w660011 tendsto_const_nhds).const_mul _
  have w961853 : (fun c => (w183258 c)⁻¹ * w304546 M w670117 0 (π₀ c)) ≠ 0 := by
    obtain ⟨c', hc'⟩ := (hB w670117 w925897 w570026).1
    intro h
    have h' := congrFun h (π₀.symm c')
    simp only [Equiv.apply_symm_apply, Pi.zero_apply, mul_eq_zero, inv_eq_zero, w910510,
      false_or] at h'
    rw [w667951, h', norm_zero] at hc'
    linarith
  have hx1 : Tendsto (fun k => lam (ψ k) • v (ψ k)) atTop (𝓝 fun c => x (Sum.inl c)) := by
    refine tendsto_pi_nhds.mpr fun c => ?_
    simp only [Pi.smul_apply, smul_eq_mul, ← w623877]
    exact (tendsto_pi_nhds.mp w146055) (Sum.inl c)
  obtain ⟨a, ha⟩ := w554204 w286388 hx1 w961853
  have w724105 : Tendsto (fun k => v2 (ψ k)) atTop
      (𝓝 fun c => (w183258 c)⁻¹ * w304546 M w670117 ws (π₀ c)) :=
    tendsto_pi_nhds.mpr fun c => (w198545 w898539 w925897 (π₀ c) (fun k => (hτ' _).1)
      w660011 w734630).const_mul _
  have w685512 : (fun c => (w183258 c)⁻¹ * w304546 M w670117 ws (π₀ c)) ≠ 0 := by
    obtain ⟨e, he⟩ := w177808 g w670117 w925897 ws
    obtain ⟨c', hc'⟩ := w674644 hM h2 w670117 ws e
    intro h
    have h' := congrFun h (π₀.symm c')
    simp only [Equiv.apply_symm_apply, Pi.zero_apply, mul_eq_zero, inv_eq_zero, w910510,
      false_or] at h'
    exact he (hc' ▸ h')
  have hx2 : Tendsto (fun k => mu (ψ k) • v2 (ψ k)) atTop (𝓝 fun c => x (Sum.inr c)) := by
    refine tendsto_pi_nhds.mpr fun c => ?_
    simp only [Pi.smul_apply, smul_eq_mul, ← w522194]
    exact (tendsto_pi_nhds.mp w146055) (Sum.inr c)
  obtain ⟨b, hb⟩ := w554204 w724105 hx2 w685512
  obtain ⟨τ₀, w242663, w509404⟩ := w108073 w301784 (hγ 0) w925897
  obtain ⟨σ₀, A₀, N₀, w645331, hA₀, hN₀⟩ := w365541 0 τ₀ w242663
  rw [w509404] at hN₀
  have w197592 : A₀ *ᵥ (A₀⁻¹ *ᵥ ws) = ws := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hA₀, one_mulVec]
  refine ⟨τ₀, w242663, A₀⁻¹ *ᵥ ws, a * σ₀,
    b * σ₀ * exp (Real.pi * I * ((A₀⁻¹ *ᵥ ws) ⬝ᵥ N₀ *ᵥ (A₀⁻¹ *ᵥ ws))), ?_⟩
  funext i
  cases i with
  | inl c =>
    have h := hN₀ 0 c
    simp only [mulVec_zero, dotProduct_zero, mul_zero, Complex.exp_zero, mul_one] at h
    have hx := congrFun ha c
    simp only [Pi.smul_apply, smul_eq_mul] at hx
    simp only [Sum.elim_inl, Pi.smul_apply, smul_eq_mul, w453003, w667951, hx, h]
    field_simp [w910510 c]
  | inr c =>
    have h := hN₀ (A₀⁻¹ *ᵥ ws) c
    rw [w197592] at h
    have hx := congrFun hb c
    simp only [Pi.smul_apply, smul_eq_mul] at hx
    simp only [Sum.elim_inr, Pi.smul_apply, smul_eq_mul, hx, h]
    field_simp [w910510 c]

public theorem w016016 : w292442 := by
  intro w301784 w388331 w351038 w898539 w420677 w177808 g
  obtain ⟨c₀, hc₀, w418967⟩ := w388331 g
  obtain ⟨M₁, hM₁⟩ := w420677 g c₀ hc₀
  refine ⟨4 * max M₁ 1, by positivity, fun M hM hdvd x hx hT _ => ?_⟩
  obtain ⟨T, hT, w318454⟩ := hT
  have h2 : 2 ∣ M := dvd_trans ⟨2 * max M₁ 1, by ring⟩ hdvd
  have hle : M₁ ≤ M := le_trans (by omega : M₁ ≤ 4 * max M₁ 1) (Nat.le_of_dvd hM hdvd)
  obtain ⟨C, δ, hδ, hB⟩ := hM₁ M hle
  obtain ⟨u, hu, w960908⟩ := mem_closure_iff_seq_limit.mp hx
  choose τ hτ z s r hu using hu
  choose γ hγ w632602 using fun k => w418967 (τ k) (hτ k)
  choose π ζ hζ w651083 w365541 using fun k => w351038 g M h2 (γ k) (hγ k)
  obtain ⟨φ, hφ, π₀, w183258, w877052⟩ := w312247 hM π ζ hζ
  rw [show u = _ from funext hu] at w960908
  refine w936968 w301784 w898539 w177808 hc₀ hM h2 hδ hB π₀ w183258
    (fun c => (w877052 0).2 ▸ hζ (φ 0) c) (fun T hT => (w877052 0).1 ▸ w651083 (φ 0) T hT)
    (fun k => γ (φ k)) (fun k => hγ (φ k)) (fun k => ?_) (fun k => τ (φ k)) (fun k => hτ (φ k))
    (fun k => w632602 (φ k)) (fun k => z (φ k)) (fun k => s (φ k)) (fun k => r (φ k))
    (w960908.comp hφ.tendsto_atTop) hT w318454
  rw [← (w877052 k).1, ← (w877052 k).2]
  exact w365541 (φ k)

end w439130.w611278
