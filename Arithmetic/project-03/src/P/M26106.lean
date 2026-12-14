module
public import P.M78757

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex MvPolynomial Filter Topology

private lemma w086562 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    w078386 1 τ = τ := by
  have h1 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) = fromBlocks 1 0 0 1 :=
    Matrix.fromBlocks_one.symm
  rw [w078386, w067932, w072645, h1]
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂]
  simp [Matrix.map_one]

private lemma w651516 (hA : w826121) {g : ℕ}
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) :
    ∃ β ∈ symplecticGroup (Fin g) ℤ, w078386 β (w078386 γ τ) = τ := by
  let a : symplecticGroup (Fin g) ℤ := ⟨γ, hγ⟩
  refine ⟨((a⁻¹ : symplecticGroup (Fin g) ℤ) : Matrix _ _ ℤ), (a⁻¹).2, ?_⟩
  have h1 : ((a⁻¹ : symplecticGroup (Fin g) ℤ) : Matrix _ _ ℤ) * γ = 1 :=
    congrArg Subtype.val (inv_mul_cancel a)
  rw [← (hA g γ hγ τ hτ).2.2 _ (a⁻¹).2, h1, w086562]

private def w751260 {g : ℕ} (A : Matrix (Fin g) (Fin g) ℂ) (p : w574215 g) : ℂ :=
  if p.1.1 = p.1.2 then A p.1.1 p.1.2 / 2 else A p.1.1 p.1.2

private lemma w355566 {g : ℕ} {A : Matrix (Fin g) (Fin g) ℂ} (hA : A.IsSymm) :
    ∑ p : w574215 g, w751260 A p • w629181 p = A := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, w629181, Matrix.add_apply,
    Matrix.single_apply, smul_eq_mul]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [Finset.sum_eq_single ⟨(i, j), h.le⟩]
    · simp [w751260, h.ne, h.ne']
    · rintro ⟨⟨a, b⟩, hab⟩ - hp
      simp only [ne_eq, Subtype.mk.injEq, Prod.mk.injEq] at hp
      have : ¬(b = i ∧ a = j) := by
        rintro ⟨rfl, rfl⟩
        exact absurd (lt_of_lt_of_le h hab) (lt_irrefl _)
      simp [hp, this]
    · simp
  · rw [Finset.sum_eq_single ⟨(i, i), le_rfl⟩]
    · simp [w751260]
      ring
    · rintro ⟨⟨a, b⟩, hab⟩ - hp
      simp only [ne_eq, Subtype.mk.injEq, Prod.mk.injEq] at hp
      have h2 : ¬(b = i ∧ a = i) := fun h => hp ⟨h.2, h.1⟩
      simp [hp, h2]
    · simp
  · rw [Finset.sum_eq_single ⟨(j, i), h.le⟩]
    · simp [w751260, h.ne, h.ne', hA.apply i j]
    · rintro ⟨⟨a, b⟩, hab⟩ - hp
      simp only [ne_eq, Subtype.mk.injEq, Prod.mk.injEq] at hp
      have : ¬(a = i ∧ b = j) := by
        rintro ⟨rfl, rfl⟩
        exact absurd (lt_of_lt_of_le h hab) (lt_irrefl _)
      have h3 : ¬(b = i ∧ a = j) := fun h' => hp ⟨h'.2, h'.1⟩
      simp [this, h3]
    · simp

private lemma w740668 {g : ℕ} {τ A : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (hA : A.IsSymm) : w730529 τ (w751260 (A - τ)) = A := by
  rw [w730529, w355566 (hA.sub hτ), add_sub_cancel]

private lemma w399063 {g : ℕ} {F : Matrix (Fin g) (Fin g) ℂ → ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) {ε : ℝ} (hε : 0 < ε)
    (hF : ContinuousOn (fun t => F (w730529 τ t)) (Metric.ball 0 ε))
    {u : ℕ → Matrix (Fin g) (Fin g) ℂ} (hu : ∀ n, (u n).IsSymm) (hlim : Tendsto u atTop (𝓝 τ)) :
    Tendsto (fun n => F (u n)) atTop (𝓝 (F τ)) := by
  have hcont : Continuous fun A : Matrix (Fin g) (Fin g) ℂ => w751260 (A - τ) := by
    refine continuous_pi fun p => ?_
    unfold w751260
    split_ifs
    · exact ((continuous_apply_apply _ _).comp (continuous_id.sub continuous_const)).div_const _
    · exact (continuous_apply_apply _ _).comp (continuous_id.sub continuous_const)
  have h0 : w751260 (τ - τ) = 0 := by
    funext p
    simp [w751260]
  have ht : Tendsto (fun n => w751260 (u n - τ)) atTop (𝓝 0) := by
    rw [← h0]
    exact (hcont.tendsto τ).comp hlim
  have hat := (hF.continuousAt (Metric.ball_mem_nhds 0 hε)).tendsto.comp ht
  have hc0 : w730529 τ 0 = τ := by simp [w730529]
  simp only [Function.comp_def, w740668 hτ (hu _), hc0] at hat
  exact hat

private lemma w341228 {g : ℕ} {c R : ℝ} (hc : 0 < c)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w700251 c τ) (hR : ∑ i, (τ i i).im ≤ R)
    (i j : Fin g) : ‖τ i j‖ ≤ 1 / 2 + |R| / c := by
  have hii : (τ i i).im ≤ R := by
    refine le_trans ?_ hR
    exact Finset.single_le_sum (fun k _ => (hc.le.trans (hτ.1 k))) (Finset.mem_univ i)
  have w588651 : |(τ i j).im| ≤ |R| / c := by
    rw [le_div_iff₀ hc, mul_comm]
    exact ((hτ.2.1 i j).trans (min_le_left _ _)).trans (hii.trans (le_abs_self R))
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (hτ.2.2.2 i j) w588651)

private lemma w203988 {g : ℕ} {c : ℝ} (hc : 0 < c)
    {u : ℕ → Matrix (Fin g) (Fin g) ℂ} (hsymm : ∀ n, (u n).IsSymm)
    (w418967 : ∀ n, w700251 c (u n)) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hlim : Tendsto u atTop (𝓝 τ)) : w137641 τ := by
  have w023342 : ∀ i j, Tendsto (fun n => u n i j) atTop (𝓝 (τ i j)) := fun i j =>
    ((continuous_apply_apply i j).tendsto τ).comp hlim
  have hsym : τ.IsSymm := Matrix.IsSymm.ext fun i j =>
    tendsto_nhds_unique ((w023342 j i).congr fun n => (hsymm n).apply i j) (w023342 i j)
  have hdiag : ∀ i, c ≤ (τ i i).im := fun i =>
    ge_of_tendsto ((Complex.continuous_im.tendsto _).comp (w023342 i i))
      (Eventually.of_forall fun n => (w418967 n).1 i)
  have w365541 : ∀ m : Fin g → ℝ, c * ∑ i, (τ i i).im * m i ^ 2 ≤ m ⬝ᵥ τ.map Complex.im *ᵥ m := by
    intro m
    have hl : Continuous fun A : Matrix (Fin g) (Fin g) ℂ => c * ∑ i, (A i i).im * m i ^ 2 := by
      fun_prop
    have hr : Continuous fun A : Matrix (Fin g) (Fin g) ℂ => m ⬝ᵥ A.map Complex.im *ᵥ m := by
      simp only [dotProduct, mulVec, Matrix.map_apply]
      fun_prop
    exact le_of_tendsto_of_tendsto' ((hl.tendsto τ).comp hlim) ((hr.tendsto τ).comp hlim)
      fun n => (w418967 n).2.2.1 m
  refine ⟨hsym, Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x hx => ?_⟩⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, hsym.apply i j]
  · have hpos : 0 < ∑ i, x i ^ 2 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
      exact Finset.sum_pos' (fun k _ => sq_nonneg _) ⟨i, Finset.mem_univ _,
        lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (by simpa using hi)))⟩
    have h2 : c * ∑ i, x i ^ 2 ≤ ∑ i, (τ i i).im * x i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hdiag i) (sq_nonneg _)
    have := w365541 x
    simp only [star_trivial]
    nlinarith [mul_pos hc hpos]

private lemma w762474 {ε A δ t : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (h : ε < A * Real.exp (-(δ * t))) : t ≤ (Real.log A - Real.log ε) / δ := by
  have w354342 := Real.exp_pos (-(δ * t))
  have hA : 0 < A := by
    by_contra hA
    have hA' := not_lt.1 hA
    nlinarith
  have w463900 := Real.log_lt_log hε h
  rw [Real.log_mul hA.ne' w354342.ne', Real.log_exp] at w463900
  rw [le_div_iff₀ hδ]
  linarith

private lemma w238170 {N : ℕ} (hN : 0 < N) : {z : ℂ | z ^ N = 1}.Finite :=
  (Polynomial.nthRoots N (1 : ℂ)).toFinset.finite_toSet.subset fun z hz => by
    simpa [Polynomial.mem_nthRoots hN] using hz

private lemma w118063 (hA : w826121) (w513829 : w720074)
    (hθ : w555604) (hW : w436434) {g M : ℕ} (h2 : 2 ∣ M) (hM : 0 < M)
    {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
      ∃ γ ∈ symplecticGroup (Fin g) ℤ, w700251 c (w078386 γ τ))
    {C δ : ℝ} (hδ : 0 < δ)
    (hCD : ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → w700251 c τ →
      (∃ c' : w935068 g M, δ ≤ ‖w667951 M τ c'‖) ∧
      (∀ c' : w935068 g M, ‖w667951 M τ c'‖ ≤ C) ∧
      ∀ T : Finset (w935068 g M), w699993 M T →
        ‖eval (w453003 M τ) (w787330 T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im)))
    {x : w935068 g M ⊕ Frame g M → ℂ} (hx : x ∈ closure (w537183 g M))
    {T : Finset (w935068 g M)} (hT : w699993 M T)
    (hχ : eval (fun c => x (Sum.inl c)) (w787330 T) ≠ 0) : x ∈ w537183 g M := by
  classical
  obtain ⟨u, w498909, w872136⟩ := mem_closure_iff_seq_limit.1 hx
  choose τ hτ a ha using w498909
  choose γ hγ w418967 using fun k => hc (τ k) (hτ k)
  set τ' : ℕ → Matrix (Fin g) (Fin g) ℂ := fun k => w078386 (γ k) (τ k)
  have w031627 : ∀ k, w137641 (τ' k) := fun k => (hA g (γ k) (hγ k) (τ k) (hτ k)).2.1
  choose β hβ w665466 using fun k => w651516 hA (hγ k) (hτ k)
  choose σ ζ hζ w940100 w245098 using fun k => w513829 g M h2 hM (β k) (hβ k)
  choose h w004599 w304518 w187950 using fun k => w245098 k (τ' k) (w031627 k)
  have w402332 : ∀ k c, u k (Sum.inl c) = a k * h k * ζ k c * w667951 M (τ' k) (σ k c) := by
    intro k c
    have e := w304518 k c
    rw [w665466 k] at e
    rw [ha k, Sum.elim_inl, e]
    ring
  have w263212 : ∀ k f, u k (Sum.inr f) = (a k * h k) ^ w277345 g * (∏ s, ζ k (f s)) *
      w593078 M (τ' k) (fun s => σ k (f s)) := by
    intro k f
    have e := w187950 k f
    rw [w665466 k] at e
    rw [ha k, Sum.elim_inr, e, mul_pow]
    ring
  have w357060 : ∀ k c, ‖ζ k c‖ = 1 := fun k c =>
    norm_eq_one_of_pow_eq_one (hζ k c) (by positivity)
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto u w872136)
  have w421561 : ∀ k, ‖u k‖ ≤ B := fun k => hB _ ⟨k, rfl⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (w421561 0)
  have hμ : ∀ k, ‖a k * h k‖ ≤ B / δ := by
    intro k
    obtain ⟨c', hc'⟩ := (hCD (τ' k) (w031627 k) (w418967 k)).1
    have h1 : ‖u k (Sum.inl ((σ k).symm c'))‖ ≤ B := (norm_le_pi_norm (u k) _).trans (w421561 k)
    rw [w402332, Equiv.apply_symm_apply, norm_mul, norm_mul, w357060, mul_one] at h1
    rw [le_div_iff₀ hδ]
    exact (mul_le_mul_of_nonneg_left hc' (norm_nonneg _)).trans h1
  have w408582 : ∀ (S : Finset (w935068 g M)) (y : w935068 g M → ℂ),
      eval y (w787330 S) = ∏ c ∈ S, y c := by
    intro S y
    simp [w787330, map_prod]
  have w921893 : Tendsto (fun k => ∏ c ∈ T, u k (Sum.inl c)) atTop
      (𝓝 (∏ c ∈ T, x (Sum.inl c))) :=
    tendsto_finsetProd T fun c _ => ((continuous_apply (Sum.inl c)).tendsto x).comp w872136
  have w549795 : 0 < ‖∏ c ∈ T, x (Sum.inl c)‖ := norm_pos_iff.2 (by simpa [w408582] using hχ)
  set ε := ‖∏ c ∈ T, x (Sum.inl c)‖ / 2
  have w000881 : ∀ᶠ k in atTop, ε < ‖∏ c ∈ T, u k (Sum.inl c)‖ :=
    ((continuous_norm.tendsto _).comp w921893).eventually (lt_mem_nhds (half_lt_self w549795))
  set R := (Real.log ((B / δ) ^ T.card * C) - Real.log ε) / δ
  have w592256 : ∀ k, ε < ‖∏ c ∈ T, u k (Sum.inl c)‖ → ∑ i, (τ' k i i).im ≤ R := by
    intro k hk
    apply w762474 (half_pos w549795) hδ
    have w728137 : ∏ c ∈ T, u k (Sum.inl c) = (a k * h k) ^ T.card * (∏ c ∈ T, ζ k c) *
        eval (w453003 M (τ' k)) (w787330 (T.map (σ k).toEmbedding)) := by
      rw [w408582, Finset.prod_map]
      simp only [w402332, Finset.prod_mul_distrib, Finset.prod_const, w453003,
        Equiv.coe_toEmbedding, mul_pow]
    have hnorm : ‖∏ c ∈ T, ζ k c‖ = 1 := by
      rw [norm_prod]
      exact Finset.prod_eq_one fun c _ => w357060 k c
    have w554030 := (hCD (τ' k) (w031627 k) (w418967 k)).2.2 _ (w940100 k T hT)
    rw [w728137, norm_mul, norm_mul, hnorm, mul_one, norm_pow] at hk
    calc ε < _ := hk
      _ ≤ (B / δ) ^ T.card * (C * Real.exp (-(δ * ∑ i, (τ' k i i).im))) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hμ k) _) w554030 (norm_nonneg _)
          (pow_nonneg (div_nonneg hB0 hδ.le) _)
      _ = _ := by ring
  set N := 8 * M ^ 2
  have hN : 0 < N := by positivity
  have hIfin : ((Set.univ : Set (w935068 g M ≃ w935068 g M)) ×ˢ
      Set.pi Set.univ (fun _ : w935068 g M => {z : ℂ | z ^ N = 1})).Finite :=
    Set.finite_univ.prod (Set.Finite.pi fun _ => w238170 hN)
  have w450980 : ∃ᶠ k in atTop, ∃ i ∈ (Set.univ : Set (w935068 g M ≃ w935068 g M)) ×ˢ
      Set.pi Set.univ (fun _ : w935068 g M => {z : ℂ | z ^ N = 1}), (σ k, ζ k) = i :=
    Frequently.of_forall fun k =>
      ⟨(σ k, ζ k), ⟨Set.mem_univ _, fun c _ => show ζ k c ^ N = 1 from hζ k c⟩, rfl⟩
  obtain ⟨⟨σ₀, w183258⟩, -, hi⟩ := hIfin.frequently_exists.1 w450980
  obtain ⟨φ, hφ, w653643⟩ := extraction_of_frequently_atTop (hi.and_eventually w000881)
  obtain ⟨P, hP1, hP2⟩ : ∃ P : ℕ → (Fin g → Fin g → ℂ) × ℂ,
      (∀ n i j, (P n).1 i j = τ' (φ n) i j) ∧ ∀ n, (P n).2 = a (φ n) * h (φ n) :=
    ⟨fun n => (fun i j => τ' (φ n) i j, a (φ n) * h (φ n)), fun _ _ _ => rfl, fun _ => rfl⟩
  have hr : 0 ≤ 1 / 2 + |R| / c := by positivity
  have w224487 : ∀ n, P n ∈ Metric.closedBall 0 (max (1 / 2 + |R| / c) (B / δ)) := by
    intro n
    rw [mem_closedBall_zero_iff, norm_prod_le_iff]
    refine ⟨(pi_norm_le_iff_of_nonneg (hr.trans (le_max_left _ _))).2 fun i =>
      (pi_norm_le_iff_of_nonneg (hr.trans (le_max_left _ _))).2 fun j => ?_,
      by rw [hP2]; exact (hμ _).trans (le_max_right _ _)⟩
    rw [hP1]
    exact (w341228 hc0 (w418967 _) (w592256 _ (w653643 n).2) i j).trans (le_max_left _ _)
  obtain ⟨⟨w575776, w971177⟩, -, φ₂, hφ₂, hlim⟩ :=
    tendsto_subseq_of_bounded Metric.isBounded_closedBall w224487
  have hψ : StrictMono (φ ∘ φ₂) := hφ.comp hφ₂
  have w770539 : Tendsto (fun n => τ' (φ (φ₂ n))) atTop (𝓝 (w575776 : Matrix (Fin g) (Fin g) ℂ)) := by
    have e : Tendsto (fun n => (P (φ₂ n)).1) atTop (𝓝 w575776) := (continuous_fst.tendsto _).comp hlim
    have w990265 : (fun n => τ' (φ (φ₂ n))) = fun n => (P (φ₂ n)).1 :=
      funext fun n => funext fun i => funext fun j => (hP1 _ i j).symm
    rw [w990265]
    exact e
  have w404339 : Tendsto (fun n => a (φ (φ₂ n)) * h (φ (φ₂ n))) atTop (𝓝 w971177) := by
    have e : Tendsto (fun n => (P (φ₂ n)).2) atTop (𝓝 w971177) := (continuous_snd.tendsto _).comp hlim
    exact e.congr fun n => hP2 _
  have w189713 : w137641 (w575776 : Matrix (Fin g) (Fin g) ℂ) :=
    w203988 hc0 (u := fun n => τ' (φ (φ₂ n))) (fun n => (w031627 _).1)
      (fun n => w418967 _) w770539
  obtain ⟨ε₁, hε₁, -, w103763⟩ := hθ g M w575776 w189713
  obtain ⟨ε₂, hε₂, -, w292249⟩ := hW g M w575776 w189713
  have w010752 : ∀ n, σ (φ (φ₂ n)) = σ₀ := fun n => (Prod.ext_iff.1 (w653643 (φ₂ n)).1).1
  have w478874 : ∀ n, ζ (φ (φ₂ n)) = w183258 := fun n => (Prod.ext_iff.1 (w653643 (φ₂ n)).1).2
  have w968838 : Tendsto (fun n => u (φ (φ₂ n))) atTop (𝓝 x) := w872136.comp hψ.tendsto_atTop
  have w272242 : ∀ c, x (Sum.inl c) = w971177 * w183258 c * w667951 M w575776 (σ₀ c) := by
    intro c
    have h1 := ((continuous_apply (Sum.inl c)).tendsto x).comp w968838
    have w567970 := w399063 (F := fun τ => w667951 M τ (σ₀ c)) w189713.1 hε₁
      (w103763 (σ₀ c)).continuousOn (fun n => (w031627 _).1) w770539
    have h2 := (w404339.mul_const (w183258 c)).mul w567970
    refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
    simp only [Function.comp_apply, w402332, w010752, w478874]
  have hxW : ∀ f, x (Sum.inr f) = w971177 ^ w277345 g * (∏ s, w183258 (f s)) *
      w593078 M w575776 (fun s => σ₀ (f s)) := by
    intro f
    have h1 := ((continuous_apply (Sum.inr f)).tendsto x).comp w968838
    have hWl := w399063 (F := fun τ => w593078 M τ (fun s => σ₀ (f s))) w189713.1
      hε₂ (w292249 (fun s => σ₀ (f s))).continuousOn (fun n => (w031627 _).1) w770539
    have h2 := ((w404339.pow (w277345 g)).mul_const (∏ s, w183258 (f s))).mul hWl
    refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
    simp only [Function.comp_apply, w263212, w010752, w478874]
  obtain ⟨h₀, w449045, w314843, w728721⟩ := w245098 (φ (φ₂ 0)) w575776 w189713
  rw [w010752, w478874] at w314843 w728721
  have hact := hA g (β (φ (φ₂ 0))) (hβ _) w575776 w189713
  have hh₀ : h₀ ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at w449045
    exact hact.1.ne_zero w449045.symm
  refine ⟨w078386 (β (φ (φ₂ 0))) w575776, hact.2.1, w971177 / h₀, ?_⟩
  funext z
  rcases z with c | f
  · rw [Sum.elim_inl, w272242 c, w314843 c]
    field_simp
  · rw [Sum.elim_inr, hxW f, w728721 f, div_pow]
    field_simp

theorem w690893 : w779545 := by
  intro hA hR w513829 hθ hW hD g
  obtain ⟨c, hc0, hc⟩ := hR g
  obtain ⟨M₁, hM₁⟩ := hD g c hc0
  refine ⟨2 * (M₁ + 1), by omega, fun M hM w157548 x hx ⟨T, hT, hχ⟩ => ?_⟩
  have hle : 2 * (M₁ + 1) ≤ M := Nat.le_of_dvd hM w157548
  obtain ⟨C, δ, hδ, hCD⟩ := hM₁ M (by omega)
  exact w118063 hA w513829 hθ hW (dvd_trans ⟨M₁ + 1, rfl⟩ w157548) hM hc0 hc hδ hCD hx
    hT hχ

end w439130.w611278
