module
public import P.M19553

public import P.M49949

namespace w439130.w611278

open Matrix Complex MvPolynomial Filter Topology

private theorem w312247 {β : Type*} [Finite β] (f : ℕ → β) :
    ∃ b, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, f (φ n) = b := by
  obtain ⟨b, hb⟩ := Finite.exists_infinite_fiber f
  have h : ∃ᶠ n in atTop, f n = b :=
    Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp hb)
  obtain ⟨φ, hφ, w316684⟩ := extraction_of_frequently_atTop h
  exact ⟨b, φ, hφ, w316684⟩

private theorem w086562 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    w078386 1 τ = τ := by
  have w206190 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
    ext i j
    simp [toBlocks₁₁, one_apply]
  have h12 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
    ext i j
    simp [toBlocks₁₂, one_apply]
  have h21 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₁ = 0 := by
    ext i j
    simp [toBlocks₂₁, one_apply]
  have w209487 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₂ = 1 := by
    ext i j
    simp [toBlocks₂₂, one_apply]
  simp [w078386, w067932, w072645, w206190, h12, h21, w209487]

private theorem w203988 {g : ℕ} {c : ℝ} (hc : 0 < c)
    {τ : ℕ → Matrix (Fin g) (Fin g) ℂ} {σ : Matrix (Fin g) (Fin g) ℂ}
    (hsymm : ∀ k, (τ k).IsSymm) (w418967 : ∀ k, w700251 c (τ k))
    (hlim : ∀ i j, Tendsto (fun k => τ k i j) atTop (𝓝 (σ i j))) : w137641 σ := by
  have w588651 : ∀ i j, Tendsto (fun k => (τ k i j).im) atTop (𝓝 (σ i j).im) := fun i j =>
    (Complex.continuous_im.tendsto _).comp (hlim i j)
  have hsym : σ.IsSymm := Matrix.IsSymm.ext fun i j =>
    tendsto_nhds_unique ((hlim j i).congr fun k => (hsymm k).apply i j) (hlim i j)
  have hdiag : ∀ i, c ≤ (σ i i).im := fun i => ge_of_tendsto' (w588651 i i) fun k => (w418967 k).1 i
  have w540136 : ∀ m : Fin g → ℝ,
      c * ∑ i, (σ i i).im * m i ^ 2 ≤ m ⬝ᵥ σ.map Complex.im *ᵥ m := by
    intro m
    refine le_of_tendsto_of_tendsto'
      (tendsto_const_nhds.mul (tendsto_finsetSum _ fun i _ => (w588651 i i).mul_const _)) ?_
      fun k => (w418967 k).2.2.1 m
    simp only [dotProduct, mulVec, Matrix.map_apply]
    exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul
      (tendsto_finsetSum _ fun j _ => (w588651 i j).mul tendsto_const_nhds)
  refine ⟨hsym, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun m hm => ?_⟩
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp [hsym.apply i j]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
    have hi' : m i ≠ 0 := hi
    have h1 : 0 < (σ i i).im * m i ^ 2 := mul_pos (hc.trans_le (hdiag i)) (by positivity)
    have h2 : (σ i i).im * m i ^ 2 ≤ ∑ j, (σ j j).im * m j ^ 2 :=
      Finset.single_le_sum (f := fun j => (σ j j).im * m j ^ 2)
        (fun j _ => mul_nonneg (hc.le.trans (hdiag j)) (sq_nonneg _)) (Finset.mem_univ i)
    rw [star_trivial]
    nlinarith [w540136 m]

private noncomputable def w749691 {g : ℕ} (Δ : Matrix (Fin g) (Fin g) ℂ)
    (p : w574215 g) : ℂ :=
  if p.1.1 = p.1.2 then Δ p.1.1 p.1.2 / 2 else Δ p.1.1 p.1.2

private theorem w101426 {g : ℕ} {Δ : Matrix (Fin g) (Fin g) ℂ} (hΔ : Δ.IsSymm) :
    ∑ p, w749691 Δ p • w629181 p = Δ := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, w629181, Matrix.add_apply,
    Matrix.single_apply, smul_eq_mul]
  rcases le_or_gt i j with hij | hij
  · rw [Finset.sum_eq_single ⟨(i, j), hij⟩]
    · by_cases h : i = j
      · subst h
        simp [w749691]
        ring
      · simp [w749691, h, Ne.symm h]
    · rintro ⟨⟨a, b⟩, hab⟩ _ w713276
      have h1 : ¬ (a = i ∧ b = j) := by
        rintro ⟨rfl, rfl⟩
        exact w713276 rfl
      have h2 : ¬ (b = i ∧ a = j) := by
        rintro ⟨rfl, rfl⟩
        obtain rfl : a = b := le_antisymm hab hij
        exact w713276 rfl
      simp [h1, h2]
    · simp
  · rw [Finset.sum_eq_single ⟨(j, i), hij.le⟩]
    · simp [w749691, hij.ne, hij.ne', hΔ.apply i j]
    · rintro ⟨⟨a, b⟩, hab⟩ _ w713276
      have h1 : ¬ (a = i ∧ b = j) := by
        rintro ⟨rfl, rfl⟩
        exact absurd (hab.trans_lt hij) (lt_irrefl _)
      have h2 : ¬ (b = i ∧ a = j) := by
        rintro ⟨rfl, rfl⟩
        exact w713276 rfl
      simp [h1, h2]
    · simp

private theorem w447355 {g M : ℕ} (hsmooth : w555604)
    {τ : ℕ → Matrix (Fin g) (Fin g) ℂ} {σ : Matrix (Fin g) (Fin g) ℂ} (hσ : w137641 σ)
    (hsymm : ∀ k, (τ k).IsSymm) (hlim : ∀ i j, Tendsto (fun k => τ k i j) atTop (𝓝 (σ i j)))
    (c : w935068 g M) :
    Tendsto (fun k => w667951 M (τ k) c) atTop (𝓝 (w667951 M σ c)) := by
  obtain ⟨ε, hε, -, hdiff⟩ := hsmooth g M σ hσ
  have hcont : ContinuousAt (fun t => w667951 M (w730529 σ t) c) 0 :=
    (hdiff c).continuousOn.continuousAt (Metric.ball_mem_nhds 0 hε)
  have ht : Tendsto (fun k => w749691 (τ k - σ)) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun p => ?_
    have h0 : Tendsto (fun k => (τ k - σ) p.1.1 p.1.2) atTop (𝓝 0) := by
      simpa using (hlim p.1.1 p.1.2).sub_const (σ p.1.1 p.1.2)
    unfold w749691
    split_ifs
    · simpa using h0.div_const 2
    · exact h0
  have w732630 : w730529 σ 0 = σ := by simp [w730529]
  have h := hcont.tendsto.comp ht
  simp only [Function.comp_def, w732630] at h
  refine h.congr fun k => ?_
  rw [w730529, w101426 ((hsymm k).sub hσ.1), add_sub_cancel]

private def w281708 (g M : ℕ) (c C δ : ℝ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → w700251 c τ →
    (∃ c' : w935068 g M, δ ≤ ‖w667951 M τ c'‖) ∧
    (∀ c' : w935068 g M, ‖w667951 M τ c'‖ ≤ C) ∧
    ∀ T : Finset (w935068 g M), w699993 M T →
      ‖eval (w453003 M τ) (w787330 T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im))

private theorem w358915 {g M : ℕ} {c C δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hsmooth : w555604) (w700477 : w281708 g M c C δ)
    (π : w935068 g M ≃ w935068 g M) {ζ : w935068 g M → ℂ}
    (hζ : ∀ c', ‖ζ c'‖ = 1) {T : Finset (w935068 g M)}
    (w651083 : w699993 M (T.map π.toEmbedding))
    {u : ℕ → w935068 g M → ℂ} {x : w935068 g M → ℂ}
    (w960908 : Tendsto u atTop (𝓝 x)) (w254762 : eval x (w787330 T) ≠ 0)
    {σ : ℕ → Matrix (Fin g) (Fin g) ℂ} (hσ : ∀ n, w137641 (σ n))
    (w617200 : ∀ n, w700251 c (σ n)) {μ : ℕ → ℂ}
    (hu : ∀ n c', u n c' = μ n * ((ζ c')⁻¹ * w667951 M (σ n) (π c'))) :
    ∃ σ' : Matrix (Fin g) (Fin g) ℂ, w137641 σ' ∧ ∃ μ' : ℂ,
      ∀ c', x c' = μ' * ((ζ c')⁻¹ * w667951 M σ' (π c')) := by
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto u w960908)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB _ ⟨0, rfl⟩)
  have w109975 : ∀ n c', ‖u n c'‖ ≤ B := fun n c' => (norm_le_pi_norm (u n) c').trans (hB _ ⟨n, rfl⟩)
  have hnorm : ∀ n c', ‖u n c'‖ = ‖μ n‖ * ‖w667951 M (σ n) (π c')‖ := fun n c' => by
    rw [hu, norm_mul, norm_mul, norm_inv, hζ, inv_one, one_mul]
  have hμ : ∀ n, ‖μ n‖ ≤ B / δ := fun n => by
    obtain ⟨c1, hc1⟩ := (w700477 _ (hσ n) (w617200 n)).1
    rw [le_div_iff₀ hδ]
    calc ‖μ n‖ * δ ≤ ‖μ n‖ * ‖w667951 M (σ n) c1‖ :=
          mul_le_mul_of_nonneg_left hc1 (norm_nonneg _)
      _ = ‖u n (π.symm c1)‖ := by rw [hnorm, π.apply_symm_apply]
      _ ≤ B := w109975 _ _
  have w613870 : ∀ n, ‖eval (u n) (w787330 T)‖ =
      ‖μ n‖ ^ T.card * ‖eval (w453003 M (σ n)) (w787330 (T.map π.toEmbedding))‖ :=
    fun n => by
      simp only [w787330, map_prod, eval_X, norm_prod, Finset.prod_map, hnorm,
        Finset.prod_mul_distrib, Finset.prod_const]
      rfl
  set η := ‖eval x (w787330 T)‖ / 2 with w978582
  have hη : 0 < η := half_pos (norm_pos_iff.mpr w254762)
  have w000881 : ∀ᶠ n in atTop, η < ‖eval (u n) (w787330 T)‖ := by
    have h : Tendsto (fun n => ‖eval (u n) (w787330 T)‖) atTop
        (𝓝 ‖eval x (w787330 T)‖) :=
      (((MvPolynomial.continuous_eval _).tendsto x).comp w960908).norm
    exact h.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr w254762)))
  set K := (B / δ) ^ T.card * C with w423438
  set R := K / (η * δ) with w726349
  have w592256 : ∀ n, η < ‖eval (u n) (w787330 T)‖ → ∑ i, (σ n i i).im ≤ R := fun n hn => by
    set t := ∑ i, (σ n i i).im
    have h1 := (w700477 _ (hσ n) (w617200 n)).2.2 _ w651083
    have hC : 0 ≤ C :=
      (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).mp ((norm_nonneg _).trans h1)
    have h2 : η < K * Real.exp (-(δ * t)) := calc
      η < ‖eval (u n) (w787330 T)‖ := hn
      _ = ‖μ n‖ ^ T.card * ‖eval (w453003 M (σ n)) (w787330 (T.map π.toEmbedding))‖ :=
        w613870 n
      _ ≤ (B / δ) ^ T.card * (C * Real.exp (-(δ * t))) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hμ n) _) h1 (norm_nonneg _)
          (by positivity)
      _ = K * Real.exp (-(δ * t)) := by rw [w423438, mul_assoc]
    have h3 : η * Real.exp (δ * t) < K := by
      have h := mul_lt_mul_of_pos_right h2 (Real.exp_pos (δ * t))
      rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h
    have h4 : η * (δ * t + 1) ≤ η * Real.exp (δ * t) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hη.le
    rw [w726349, le_div_iff₀ (mul_pos hη hδ)]
    nlinarith
  set r := 1 / 2 + R / c with w350856
  have w023342 : ∀ n, ∑ i, (σ n i i).im ≤ R → ∀ i j, ‖σ n i j‖ ≤ r := fun n ht i j => by
    have hii : (σ n i i).im ≤ R :=
      (Finset.single_le_sum (f := fun k => (σ n k k).im)
        (fun k _ => hc.le.trans ((w617200 n).1 k)) (Finset.mem_univ i)).trans ht
    have w588651 : |(σ n i j).im| ≤ R / c := by
      rw [le_div_iff₀ hc, mul_comm]
      exact ((w617200 n).2.1 i j).trans ((min_le_left _ _).trans hii)
    calc ‖σ n i j‖ ≤ |(σ n i j).re| + |(σ n i j).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ r := add_le_add ((w617200 n).2.2.2 i j) w588651
  let w : ℕ → ℂ × (Fin g → Fin g → ℂ) := fun n => (μ n, fun i j => σ n i j)
  let S : Set (ℂ × (Fin g → Fin g → ℂ)) := Metric.closedBall (0 : ℂ) (B / δ) ×ˢ
    Set.pi Set.univ fun _ : Fin g => Set.pi Set.univ fun _ : Fin g => Metric.closedBall (0 : ℂ) r
  have hS : IsCompact S := (isCompact_closedBall _ _).prod
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _)
  have w450980 : ∃ᶠ n in atTop, w n ∈ S := (w000881.mono fun n hn =>
    ⟨mem_closedBall_zero_iff.mpr (hμ n), fun i _ j _ =>
      mem_closedBall_zero_iff.mpr (w023342 n (w592256 n hn) i j)⟩).frequently
  obtain ⟨⟨μ', σ'⟩, -, ψ, hψ, hlim⟩ := hS.tendsto_subseq' w450980
  have w404339 : Tendsto (fun k => μ (ψ k)) atTop (𝓝 μ') := (continuous_fst.tendsto _).comp hlim
  have w606482 : ∀ i j, Tendsto (fun k => σ (ψ k) i j) atTop (𝓝 (σ' i j)) := fun i j => by
    have hcont : Continuous fun p : ℂ × (Fin g → Fin g → ℂ) => p.2 i j :=
      (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)
    exact (hcont.tendsto _).comp hlim
  have hσ' : w137641 (σ' : Matrix (Fin g) (Fin g) ℂ) :=
    w203988 hc (fun k => (hσ (ψ k)).1) (fun k => w617200 (ψ k)) w606482
  refine ⟨σ', hσ', μ', fun c' => ?_⟩
  have h1 : Tendsto (fun k => u (ψ k) c') atTop (𝓝 (x c')) :=
    ((continuous_apply c').tendsto x).comp (w960908.comp hψ.tendsto_atTop)
  have h2 : Tendsto (fun k => u (ψ k) c') atTop
      (𝓝 (μ' * ((ζ c')⁻¹ * w667951 M σ' (π c')))) := by
    simp only [hu]
    exact w404339.mul (tendsto_const_nhds.mul
      (w447355 hsmooth hσ' (fun k => (hσ (ψ k)).1) w606482 _))
  exact tendsto_nhds_unique h1 h2

public theorem w591463 : w960567.w028953 := by
  intro c₀ L hact w418967 w208364 hsmooth w421684 g
  obtain ⟨hc, w663658⟩ := w418967 g
  have hM₁ := w421684 g _ hc
  beta_reduce
  generalize L g (c₀ g) = M₁ at hM₁ ⊢
  generalize c₀ g = c at hc w663658 hM₁
  refine ⟨by positivity, fun M hM hdvd x hx ⟨T, hT, w254762⟩ => ?_⟩
  have hM2 : 2 ∣ M := (dvd_mul_right 2 _).trans hdvd
  have w049777 : M₁ ≤ M := (le_max_left _ _).trans
    ((Nat.le_mul_of_pos_left _ two_pos).trans (Nat.le_of_dvd hM hdvd))
  obtain ⟨C, δ, hδ, w700477⟩ := hM₁ M w049777
  obtain ⟨u, hu, w960908⟩ := mem_closure_iff_seq_limit.mp hx
  choose τ hτ lam w605702 using hu
  choose γ hγ w932917 using fun n => w663658 (τ n) (hτ n)
  choose π ζ hζ w651083 hspec using fun n => w208364 g M hM2 (γ n) (hγ n)
  choose s A N hs hA heq using fun n => hspec n (τ n) (hτ n)
  have hθ : ∀ n c', w667951 M (w078386 (γ n) (τ n)) (π n c') =
      s n * ζ n c' * w667951 M (τ n) c' := fun n c' => by
    simpa [w667951] using heq n 0 c'
  have hpos : 0 < 8 * M ^ 2 := by positivity
  let S : Set ℂ := {z | z ^ (8 * M ^ 2) = 1}
  have hS : S.Finite := (Polynomial.nthRoots (8 * M ^ 2) (1 : ℂ)).toFinset.finite_toSet.subset
    fun z hz =>
      Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots hpos).mpr hz))
  have : Finite S := hS.to_subtype
  obtain ⟨⟨π₀, w183258⟩, φ, hφ, w520599⟩ :=
    w312247 fun n => (π n, fun c' => (⟨ζ n c', hζ n c'⟩ : S))
  have w777692 : ∀ n, π (φ n) = π₀ := fun n => congrArg Prod.fst (w520599 n)
  have w329082 : ∀ n c', ζ (φ n) c' = w183258 c' := fun n c' =>
    congrArg (fun p : (w935068 g M ≃ w935068 g M) × (w935068 g M → S) =>
      (p.2 c' : ℂ)) (w520599 n)
  have w856923 : ∀ c', ‖(w183258 c' : ℂ)‖ = 1 := fun c' => norm_eq_one_of_pow_eq_one (w183258 c').2 hpos.ne'
  have w597961 : ∀ c', (w183258 c' : ℂ) ≠ 0 := fun c' h => by simpa [h] using w856923 c'
  have key : ∀ n c', u (φ n) c' = lam (φ n) * (s (φ n))⁻¹ *
      ((w183258 c' : ℂ)⁻¹ * w667951 M (w078386 (γ (φ n)) (τ (φ n))) (π₀ c')) :=
    fun n c' => by
      rw [w605702, ← w777692 n, hθ, w329082]
      have h1 := hs (φ n)
      have h2 := w597961 c'
      simp only [Pi.smul_apply, smul_eq_mul, w453003]
      field_simp
  have w661271 : w699993 M (T.map π₀.toEmbedding) := by
    simpa only [w777692 0] using w651083 (φ 0) T hT
  obtain ⟨σ', hσ', μ', hx'⟩ := w358915 hc hδ hsmooth w700477 π₀ w856923 w661271
    (w960908.comp hφ.tendsto_atTop) w254762 (fun n => (hact g _ (hγ (φ n)) _ (hτ (φ n))).2.1)
    (fun n => w932917 (φ n)) key
  let G : symplecticGroup (Fin g) ℤ := ⟨γ (φ 0), hγ (φ 0)⟩
  obtain ⟨-, w813094, hcomp⟩ := hact g (G⁻¹).1 (G⁻¹).2 σ' hσ'
  have w313712 : γ (φ 0) * (G⁻¹).1 = 1 := by
    change ((G * G⁻¹ : symplecticGroup (Fin g) ℤ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) = 1
    rw [mul_inv_cancel]
    rfl
  have w266882 : w078386 (γ (φ 0)) (w078386 (G⁻¹).1 σ') = σ' := by
    rw [← hcomp _ (hγ (φ 0)), w313712, w086562]
  obtain ⟨s'', A'', N'', hs'', -, w922465⟩ := hspec (φ 0) _ w813094
  refine ⟨_, w813094, μ' * s'', funext fun c' => ?_⟩
  have h := w922465 0 c'
  simp only [mulVec_zero, zero_dotProduct, mul_zero, Complex.exp_zero, mul_one, w266882, w777692,
    w329082] at h
  rw [hx' c']
  change μ' * ((w183258 c' : ℂ)⁻¹ * w304546 M σ' 0 (π₀ c')) =
    μ' * s'' * w304546 M (w078386 (G⁻¹).1 σ') 0 c'
  rw [h]
  have h2 := w597961 c'
  field_simp

end w439130.w611278
