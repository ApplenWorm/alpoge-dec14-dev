module
public import P.M06785

noncomputable section

namespace w439130.w611278

open Filter Topology

variable {g : ℕ}

private def w045366 (τ₀ τ : Matrix (Fin g) (Fin g) ℂ) : w574215 g → ℂ :=
  fun p => if p.1.1 = p.1.2 then (τ - τ₀) p.1.1 p.1.1 / 2 else (τ - τ₀) p.1.1 p.1.2

private lemma w036112 (τ₀ : Matrix (Fin g) (Fin g) ℂ) :
    Continuous (w045366 τ₀) := by
  refine continuous_pi fun p => ?_
  by_cases h : p.1.1 = p.1.2
  · simp only [w045366, h, ↓reduceIte]
    fun_prop
  · simp only [w045366, h, ↓reduceIte]
    fun_prop

private lemma w267485 (τ₀ : Matrix (Fin g) (Fin g) ℂ) : w045366 τ₀ τ₀ = 0 := by
  funext p
  simp [w045366]

private lemma w954642 {τ₀ τ : Matrix (Fin g) (Fin g) ℂ} (h₀ : τ₀.IsSymm)
    (h : τ.IsSymm) : w730529 τ₀ (w045366 τ₀ τ) = τ := by
  have hD : (τ - τ₀).IsSymm := h.sub h₀
  set D := τ - τ₀ with w134855
  suffices hs : ∑ p, w045366 τ₀ τ p • w629181 p = D by
    rw [w730529, hs, w134855, add_sub_cancel]
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, w629181, Matrix.add_apply,
    Matrix.single_apply, smul_eq_mul]
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [Finset.sum_eq_single ⟨(i, j), hij.le⟩]
    · simp [w045366, hij.ne, hij.ne', w134855]
    · rintro ⟨⟨a, b⟩, hab⟩ - w713276
      simp only at hab ⊢
      by_cases h1 : a = i ∧ b = j
      · exact absurd (by obtain ⟨rfl, rfl⟩ := h1; rfl) w713276
      by_cases h2 : b = i ∧ a = j
      · obtain ⟨rfl, rfl⟩ := h2
        exact absurd hab (not_le.2 hij)
      simp [h1, h2]
    · simp
  · rw [Finset.sum_eq_single ⟨(i, i), le_rfl⟩]
    · simp [w045366, w134855]
      ring
    · rintro ⟨⟨a, b⟩, hab⟩ - w713276
      simp only at hab ⊢
      by_cases h1 : a = i ∧ b = i
      · exact absurd (by obtain ⟨rfl, rfl⟩ := h1; rfl) w713276
      have h2 : ¬ (b = i ∧ a = i) := fun h2 => h1 ⟨h2.2, h2.1⟩
      simp [h1, h2]
    · simp
  · rw [Finset.sum_eq_single ⟨(j, i), hij.le⟩]
    · simp [w045366, hij.ne, hij.ne', w134855]
      simpa [w134855, Matrix.sub_apply] using (hD.apply j i).symm
    · rintro ⟨⟨a, b⟩, hab⟩ - w713276
      simp only at hab ⊢
      by_cases h2 : b = i ∧ a = j
      · exact absurd (by obtain ⟨rfl, rfl⟩ := h2; rfl) w713276
      by_cases h1 : a = i ∧ b = j
      · obtain ⟨rfl, rfl⟩ := h1
        exact absurd hab (not_le.2 hij)
      simp [h1, h2]
    · simp

private lemma w084648 {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E × F → G} {t : E} {w : F} (hf : DifferentiableAt ℂ f (t, w)) :
    fderiv ℂ (fun w' => f (t, w')) w = (fderiv ℂ f (t, w)).comp (ContinuousLinearMap.inr ℂ E F) :=
  (hf.hasFDerivAt.comp w (hasFDerivAt_prodMk_right t w)).fderiv

private lemma w341044 (hsmooth : w639254) (g M : ℕ)
    (I : Option (Fin g) → w935068 g M) :
    ContinuousOn (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => w938599 M p.1 p.2 I)
      {p | w137641 p.1} := by
  intro q hq
  obtain ⟨τ₀, z₀⟩ := q
  have h₀ : w137641 τ₀ := hq
  obtain ⟨ε, hε, -, hF⟩ := hsmooth g M τ₀ h₀
  set U : Set ((w574215 g → ℂ) × (Fin g → ℂ)) := Metric.ball 0 ε ×ˢ Set.univ with w119769
  have hU : IsOpen U := Metric.isOpen_ball.prod isOpen_univ
  set Φ : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) → (w574215 g → ℂ) × (Fin g → ℂ) :=
    fun q => (w045366 τ₀ q.1, q.2) with w149044
  have hΦ : Continuous Φ := (w036112 τ₀).comp continuous_fst |>.prodMk continuous_snd
  have w946323 : Φ (τ₀, z₀) ∈ U := by
    simp [w149044, w119769, w267485, hε]
  have w681787 : U ∈ 𝓝 (Φ (τ₀, z₀)) := hU.mem_nhds w946323
  set F : w935068 g M → (w574215 g → ℂ) × (Fin g → ℂ) → ℂ :=
    fun c p => w304546 M (w730529 τ₀ p.1) p.2 c with w517647
  set G : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) → ℂ := fun q =>
    (Matrix.of fun s t : Option (Fin g) =>
      t.elim (F (I s) (Φ q)) fun j => fderiv ℂ (F (I s)) (Φ q)
        (ContinuousLinearMap.inr ℂ (w574215 g → ℂ) (Fin g → ℂ) (Pi.single j 1))).det
    with w281082
  have hG : ContinuousAt G (τ₀, z₀) := by
    refine (continuous_id.matrix_det).continuousAt.comp
      (f := fun q => Matrix.of fun s t : Option (Fin g) =>
      t.elim (F (I s) (Φ q)) fun j => fderiv ℂ (F (I s)) (Φ q)
        (ContinuousLinearMap.inr ℂ (w574215 g → ℂ) (Fin g → ℂ) (Pi.single j 1))) ?_
    refine continuousAt_pi.2 fun s => continuousAt_pi.2 fun t => ?_
    cases t with
    | none =>
      exact ((hF (I s)).continuousOn.continuousAt w681787).comp hΦ.continuousAt
    | some j =>
      exact (((hF (I s)).continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt w681787).comp
        hΦ.continuousAt |>.clm_apply continuousAt_const
  have heq : ∀ᶠ q in 𝓝[{p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) | w137641 p.1}] (τ₀, z₀),
      w938599 M q.1 q.2 I = G q := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hΦ.continuousAt.preimage_mem_nhds w681787)] with q hq w908310
    obtain ⟨τ, z⟩ := q
    have hτ : w137641 τ := hq
    have w003287 : w730529 τ₀ (w045366 τ₀ τ) = τ := w954642 h₀.1 hτ.1
    simp only [w281082, w938599]
    congr 1
    ext s t
    cases t with
    | none => simp [w517647, w149044, w003287]
    | some j =>
      have hd : DifferentiableAt ℂ (F (I s)) (Φ (τ, z)) :=
        ((hF (I s)).differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds w908310)
      have := w084648 hd
      simp only [Matrix.of_apply, Option.elim_some, w149044]
      rw [← ContinuousLinearMap.comp_apply, ← this]
      simp [w517647, w003287]
  exact hG.continuousWithinAt.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin hq)

private def w890126 (M : ℕ) (I : Option (Fin g) → w935068 g M)
    (p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ) : ℂ :=
  p.2.2.1 ^ 2 * p.2.2.2 ^ (g + 1) * (w938599 M p.1 p.2.1 I / (2 * Real.pi * Complex.I) ^ g)

private lemma w315278 {M : ℕ} (I : Option (Fin g) → w935068 g M)
    (w401429 : ∀ (τ₁ τ₂ : Matrix (Fin g) (Fin g) ℂ)
      (z₁ z₂ : Fin g → ℂ) (s₁ t₁ s₂ t₂ : ℂ), w137641 τ₁ → w137641 τ₂ →
      w011706 M τ₁ z₁ s₁ t₁ = w011706 M τ₂ z₂ s₂ t₂ →
      s₁ ^ 2 * t₁ ^ (g + 1) * w938599 M τ₁ z₁ I = s₂ ^ 2 * t₂ ^ (g + 1) * w938599 M τ₂ z₂ I)
    (p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ) (hp : w137641 p.1) :
    w377082 M I (w011706 M p.1 p.2.1 p.2.2.1 p.2.2.2) = w890126 M I p := by
  have h : ∃ p' : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ,
      w137641 p'.1 ∧ w011706 M p.1 p.2.1 p.2.2.1 p.2.2.2 =
        w011706 M p'.1 p'.2.1 p'.2.2.1 p'.2.2.2 := ⟨p, hp, rfl⟩
  rw [w377082, dite_eq_left_of_eq_true (eq_true h), w890126, ← mul_div_assoc,
    ← mul_div_assoc, w401429 _ _ _ _ _ _ _ _ h.choose_spec.1 hp h.choose_spec.2.symm]

private lemma w358872 (hsmooth : w639254) {M : ℕ}
    (I : Option (Fin g) → w935068 g M) :
    ContinuousOn (fun w : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
      w890126 M I (Matrix.of w.1, w.2.1, w.2.2.1, w.2.2.2))
      {w | w137641 (Matrix.of w.1)} := by
  have hc : Continuous fun w : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
      (Matrix.of w.1, w.2.1) :=
    (continuous_matrix fun i j => by fun_prop).prodMk (by fun_prop)
  have hmaps : Set.MapsTo (fun w : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
      (Matrix.of w.1, w.2.1)) {w | w137641 (Matrix.of w.1)} {p | w137641 p.1} := fun _ hw => hw
  have h1 : ContinuousOn (fun w : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
      w938599 M (Matrix.of w.1) w.2.1 I) {w | w137641 (Matrix.of w.1)} :=
    ContinuousOn.comp (f := fun w : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
      (Matrix.of w.1, w.2.1))
      (g := fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => w938599 M p.1 p.2 I)
      (w341044 hsmooth g M I) hc.continuousOn hmaps
  have h2 : Continuous fun w : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
      w.2.2.1 ^ 2 * w.2.2.2 ^ (g + 1) := by fun_prop
  unfold w890126
  exact h2.continuousOn.mul (h1.div_const _)

private def v746314 {M : ℕ} (a c : ℂ) (y : w935068 g M ⊕ w935068 g M → ℂ) :
    w935068 g M ⊕ w935068 g M → ℂ :=
  Sum.elim (a • fun i => y (Sum.inl i)) (c • fun i => y (Sum.inr i))

private lemma w675310 {M : ℕ} (a c : ℂ) :
    Continuous (v746314 (g := g) (M := M) a c) := by
  refine continuous_pi fun k => ?_
  cases k with
  | inl i => simp only [v746314, Sum.elim_inl, Pi.smul_apply, smul_eq_mul]; fun_prop
  | inr i => simp only [v746314, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]; fun_prop

private lemma w746795 {M : ℕ} (a c : ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (s t : ℂ) :
    v746314 a c (w011706 M τ z s t) = w011706 M τ z (a * s) (c * t) := by
  funext k
  cases k <;> simp [v746314, w011706, mul_assoc]

private lemma w284576 {M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    w011706 M τ z 1 1 = w200916 M τ z := by
  funext k
  cases k <;> simp [w011706, w200916, w453003]

private lemma w854450 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {z : Fin g → ℂ} {s r : ℂ}
    (h : ∃ T : Finset (w935068 g M), w699993 M T ∧
      MvPolynomial.eval (fun c => w011706 M τ z s r (Sum.inl c)) (w787330 T) ≠ 0) :
    s ≠ 0 := by
  rintro rfl
  obtain ⟨T, hT, w713276⟩ := h
  have w579418 : ((fun _ => 0, fun _ => 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈
      {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} :=
    fun _ => ⟨by norm_num, by norm_num⟩
  obtain ⟨c, hc, -⟩ := hT.2.surjOn w579418
  apply w713276
  simp only [w787330, map_prod, MvPolynomial.eval_X]
  exact Finset.prod_eq_zero hc (by simp [w011706])

public theorem w964537 (w401429 : w882390)
    (hsmooth : w639254) (himage : w031885)
    (w752278 : w253913) : w536449 := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := w401429 g
  obtain ⟨M₂, hM₂, h₂⟩ := himage g
  obtain ⟨M₃, w188905, h₃⟩ := w752278 g
  refine ⟨M₁ * M₂ * M₃, by positivity, fun M hM hdvd I x hx => ?_⟩
  have w454967 := h₁ M hM (dvd_trans ((dvd_mul_right M₁ M₂).mul_right M₃) hdvd) I
  have w106993 := h₂ M hM (dvd_trans ((dvd_mul_left M₂ M₁).mul_right M₃) hdvd)
  have w822241 := h₃ M hM (dvd_trans (dvd_mul_left M₃ (M₁ * M₂)) hdvd)
  obtain ⟨τ, hτ, z, s, r, w964064⟩ := w106993 x hx.1 hx.2.1 hx.2.2
  have hx' : x = w011706 M τ z s r := w964064
  have hs : s ≠ 0 := w854450 (hx' ▸ hx.2.1)
  obtain ⟨c₀, hc₀⟩ := hx.2.2
  rw [hx'] at hc₀
  simp only [w011706, Sum.elim_inr, Pi.smul_apply, smul_eq_mul] at hc₀
  have hr : r ≠ 0 := left_ne_zero_of_mul hc₀
  have hθ : ∃ c, w304546 M τ z c ≠ 0 := ⟨c₀, right_ne_zero_of_mul hc₀⟩
  rw [Metric.continuousWithinAt_iff]
  intro η hη
  set w₀ : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ := (fun i j => τ i j, z, s, r) with hw₀
  obtain ⟨δ, hδ, w096801⟩ := Metric.continuousWithinAt_iff.1
    (w358872 hsmooth I w₀ hτ) η hη
  set ε := δ / (‖s‖ + ‖r‖ + 1) with w262948
  have hden : 0 < ‖s‖ + ‖r‖ + 1 := by positivity
  have hε : 0 < ε := div_pos hδ hden
  have hεδ : ε ≤ δ := div_le_self hδ.le (by linarith [norm_nonneg s, norm_nonneg r])
  have w211589 : ‖s‖ * ε < δ := by
    rw [w262948, mul_div_assoc', div_lt_iff₀ hden]
    nlinarith [norm_nonneg s, norm_nonneg r]
  have hrε : ‖r‖ * ε < δ := by
    rw [w262948, mul_div_assoc', div_lt_iff₀ hden]
    nlinarith [norm_nonneg s, norm_nonneg r]
  obtain ⟨O, hO, w140321⟩ := w822241 τ z hτ hθ ε hε
  have w593010 : v746314 s⁻¹ r⁻¹ x = w200916 M τ z := by
    rw [hx', w746795, inv_mul_cancel₀ hs, inv_mul_cancel₀ hr, w284576]
  have hpre : v746314 s⁻¹ r⁻¹ ⁻¹' O ∈ 𝓝 x :=
    (w675310 s⁻¹ r⁻¹).continuousAt.preimage_mem_nhds (by rwa [w593010])
  obtain ⟨δ', w472162, hball⟩ := Metric.mem_nhds_iff.1 hpre
  refine ⟨δ', w472162, fun y hy hyx => ?_⟩
  obtain ⟨τ', hτ', z', s₁, r₁, w754174⟩ := w106993 y hy.1 hy.2.1 hy.2.2
  have hy' : y = w011706 M τ' z' s₁ r₁ := w754174
  have w598112 : v746314 s⁻¹ r⁻¹ y ∈ O := hball hyx
  rw [hy', w746795] at w598112
  obtain ⟨τ'', w855427, s', r', w813094, heq, w242877, w100591, w890153, hrc⟩ := w140321 τ' z' _ _ hτ' w598112
  have w417329 : y = w011706 M τ'' w855427 (s * s') (r * r') := by
    rw [← w746795, heq, w746795, ← mul_assoc, ← mul_assoc,
      mul_inv_cancel₀ hs, mul_inv_cancel₀ hr, one_mul, one_mul, hy']
  rw [w417329, hx', w315278 I w454967 (τ'', w855427, s * s', r * r') w813094,
    w315278 I w454967 (τ, z, s, r) hτ]
  refine w096801 (x := (fun i j => τ'' i j, w855427, s * s', r * r')) w813094 ?_
  simp only [hw₀, Prod.dist_eq, max_lt_iff]
  refine ⟨(dist_pi_lt_iff hδ).2 fun i => (dist_pi_lt_iff hδ).2 fun j => ?_,
    (dist_pi_lt_iff hδ).2 fun j => ?_, ?_, ?_⟩
  · rw [dist_eq_norm]
    exact (w242877 i j).trans_le hεδ
  · rw [dist_eq_norm]
    exact (w100591 j).trans_le hεδ
  · rw [dist_eq_norm, show s * s' - s = s * (s' - 1) by ring, norm_mul]
    exact (mul_le_mul_of_nonneg_left w890153.le (norm_nonneg s)).trans_lt w211589
  · rw [dist_eq_norm, show r * r' - r = r * (r' - 1) by ring, norm_mul]
    exact (mul_le_mul_of_nonneg_left hrc.le (norm_nonneg r)).trans_lt hrε

end w439130.w611278
