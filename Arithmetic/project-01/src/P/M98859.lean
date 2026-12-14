module

public import P.M60257

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex MvPolynomial

variable {g : ℕ}

private theorem w190758 (τ : Matrix (Fin g) (Fin g) ℂ) : w730529 τ 0 = τ := by
  simp [w730529]

private theorem w618343 {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : (ι → ℂ) →L[ℂ] ℂ) (v : ι → ℂ) : D v = ∑ j, v j * D (Pi.single j 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_eq_mul, ← map_smul]
  congr 1
  ext k
  by_cases h : k = j
  · subst h; simp
  · simp [h]

private theorem v229034 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {c : w935068 g M}
    {L : (w574215 g → ℂ) →L[ℂ] ℂ}
    (hL : HasFDerivAt (fun t => w667951 M (w730529 τ t) c) L 0) (p : w574215 g) :
    L (Pi.single p 1) = 2 * Real.pi * I * w424508 M τ c p := by
  have w706694 : (fun t : ℂ => w667951 M (τ + t • w629181 p) c) =
      (fun t => w667951 M (w730529 τ t) c) ∘
        fun t : ℂ => t • (Pi.single p 1 : w574215 g → ℂ) := by
    funext t
    simp [w730529, Pi.single_apply, ite_smul]
  have h1 : HasDerivAt (fun t : ℂ => t • (Pi.single p 1 : w574215 g → ℂ))
      (Pi.single p 1) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const (Pi.single p 1 : w574215 g → ℂ)
  have h2 : HasFDerivAt (fun t => w667951 M (w730529 τ t) c) L
      ((fun t : ℂ => t • (Pi.single p 1 : w574215 g → ℂ)) 0) := by
    simpa using hL
  have hd := h2.comp_hasDerivAt (0 : ℂ) h1
  rw [← w706694] at hd
  have w409795 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  rw [w424508, hd.deriv, mul_div_cancel₀ _ w409795]

private theorem w067938 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : w935068 g M) :
    (fun w : (w574215 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => w184533 M τ w (Sum.inl c)) =
      fun w => w.2.2.1 * w667951 M (w730529 τ w.1) c := by
  funext w
  simp only [w184533, w011706, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, w453003]

private theorem w382318 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : w935068 g M) :
    (fun w : (w574215 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => w184533 M τ w (Sum.inr c)) =
      fun w => w.2.2.2 * w304546 M (w730529 τ w.1) w.2.1 c := by
  funext w
  simp only [w184533, w011706, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]

private theorem w066449 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {ε : ℝ}
    (hC : ∀ c : w935068 g M, ContDiffOn ℂ 1
      (fun p : (w574215 g → ℂ) × (Fin g → ℂ) => w304546 M (w730529 τ p.1) p.2 c)
      (Metric.ball 0 ε ×ˢ Set.univ)) :
    ContDiffOn ℂ 1 (w184533 M τ) (Metric.ball 0 ε ×ˢ Set.univ) := by
  refine contDiffOn_pi.2 fun i => ?_
  have hs : ContDiffOn ℂ 1 (fun w : (w574215 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => w.2.2.1)
      (Metric.ball 0 ε ×ˢ Set.univ) := by fun_prop
  have hr : ContDiffOn ℂ 1 (fun w : (w574215 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => w.2.2.2)
      (Metric.ball 0 ε ×ˢ Set.univ) := by fun_prop
  cases i with
  | inl c =>
    rw [w067938]
    have hmaps : Set.MapsTo
        (fun w : (w574215 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => (w.1, (0 : Fin g → ℂ)))
        (Metric.ball (0 : w574215 g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ)))
        (Metric.ball (0 : w574215 g → ℂ) ε ×ˢ (Set.univ : Set (Fin g → ℂ))) :=
      fun w hw => ⟨hw.1, trivial⟩
    have hp : ContDiffOn ℂ 1
        (fun w : (w574215 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => (w.1, (0 : Fin g → ℂ)))
        (Metric.ball (0 : w574215 g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ))) := by
      fun_prop
    have hθ : ContDiffOn ℂ 1 (fun w : (w574215 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
        w667951 M (w730529 τ w.1) c)
        (Metric.ball (0 : w574215 g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ))) :=
      by simpa only [Function.comp_def, w667951] using (hC c).comp hp hmaps
    exact hs.mul hθ
  | inr c =>
    rw [w382318]
    have hmaps : Set.MapsTo
        (fun w : (w574215 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => (w.1, w.2.1))
        (Metric.ball (0 : w574215 g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ)))
        (Metric.ball (0 : w574215 g → ℂ) ε ×ˢ (Set.univ : Set (Fin g → ℂ))) :=
      fun w hw => ⟨hw.1, trivial⟩
    have hp : ContDiffOn ℂ 1
        (fun w : (w574215 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => (w.1, w.2.1))
        (Metric.ball (0 : w574215 g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ))) := by
      fun_prop
    have hθ : ContDiffOn ℂ 1 (fun w : (w574215 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
        w304546 M (w730529 τ w.1) w.2.1 c)
        (Metric.ball (0 : w574215 g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ))) :=
      by simpa only [Function.comp_def] using (hC c).comp hp hmaps
    exact hr.mul hθ

private theorem w129859 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {z₀ : Fin g → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hC : ∀ c : w935068 g M, ContDiffOn ℂ 1
      (fun p : (w574215 g → ℂ) × (Fin g → ℂ) => w304546 M (w730529 τ p.1) p.2 c)
      (Metric.ball 0 ε ×ˢ Set.univ))
    {f : Frame g M} (hf : w593078 M τ f ≠ 0)
    {J : Option (Fin g) → w935068 g M} (w513829 : w938599 M τ z₀ J ≠ 0) :
    Function.Injective (fderiv ℂ (w184533 M τ) (0, z₀, 1, 1)) := by
  set w₀ : (w574215 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ := (0, z₀, 1, 1)
  have hopen : IsOpen (Metric.ball (0 : w574215 g → ℂ) ε ×ˢ
      (Set.univ : Set (Fin g → ℂ))) := Metric.isOpen_ball.prod isOpen_univ
  have hφ : ∀ (c : w935068 g M) (z : Fin g → ℂ), DifferentiableAt ℂ
      (fun p : (w574215 g → ℂ) × (Fin g → ℂ) => w304546 M (w730529 τ p.1) p.2 c)
      (0, z) := fun c z =>
    ((hC c).differentiableOn one_ne_zero _ ⟨Metric.mem_ball_self hε, trivial⟩).differentiableAt
      (hopen.mem_nhds ⟨Metric.mem_ball_self hε, trivial⟩)
  have w301878 : IsOpen (Metric.ball (0 : w574215 g → ℂ) ε ×ˢ
      (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ))) := Metric.isOpen_ball.prod isOpen_univ
  have hΦ : DifferentiableAt ℂ (w184533 M τ) w₀ :=
    ((w066449 hC).differentiableOn one_ne_zero _
      ⟨Metric.mem_ball_self hε, trivial⟩).differentiableAt
      (w301878.mem_nhds ⟨Metric.mem_ball_self hε, trivial⟩)
  have hψ : ∀ c : w935068 g M,
      DifferentiableAt ℂ (fun t => w667951 M (w730529 τ t) c) 0 := fun c => by
    have w286148 : DifferentiableAt ℂ (fun t : w574215 g → ℂ => (t, (0 : Fin g → ℂ))) 0 := by
      fun_prop
    have h := (hφ c 0).comp (0 : w574215 g → ℂ) w286148
    simpa only [Function.comp_def, id_eq, w667951] using h
  set L := fderiv ℂ (w184533 M τ) w₀
  have hs : HasFDerivAt (fun w : (w574215 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => w.2.2.1)
      (ContinuousLinearMap.fst ℂ ℂ ℂ ∘L ContinuousLinearMap.snd ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
        ContinuousLinearMap.snd ℂ (w574215 g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)) w₀ :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ ∘L ContinuousLinearMap.snd ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
        ContinuousLinearMap.snd ℂ (w574215 g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)).hasFDerivAt
  have hr : HasFDerivAt (fun w : (w574215 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => w.2.2.2)
      (ContinuousLinearMap.snd ℂ ℂ ℂ ∘L ContinuousLinearMap.snd ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
        ContinuousLinearMap.snd ℂ (w574215 g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)) w₀ :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ ∘L ContinuousLinearMap.snd ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
        ContinuousLinearMap.snd ℂ (w574215 g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)).hasFDerivAt
  have w285409 : HasFDerivAt (fun w : (w574215 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => (w.1, w.2.1))
      ((ContinuousLinearMap.fst ℂ (w574215 g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)).prod
        (ContinuousLinearMap.fst ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
          ContinuousLinearMap.snd ℂ (w574215 g → ℂ) ((Fin g → ℂ) × ℂ × ℂ))) w₀ :=
    ((ContinuousLinearMap.fst ℂ (w574215 g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)).prod
        (ContinuousLinearMap.fst ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
          ContinuousLinearMap.snd ℂ (w574215 g → ℂ) ((Fin g → ℂ) × ℂ × ℂ))).hasFDerivAt
  have w831488 : ∀ (u : (w574215 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ) (c : w935068 g M),
      L u (Sum.inl c) = fderiv ℂ (fun t => w667951 M (w730529 τ t) c) 0 u.1 +
        w667951 M τ c * u.2.2.1 := by
    intro u c
    have h1 := hasFDerivAt_pi'.1 hΦ.hasFDerivAt (Sum.inl c)
    rw [w067938] at h1
    have w774950 : HasFDerivAt (fun t => w667951 M (w730529 τ t) c)
        (fderiv ℂ (fun t => w667951 M (w730529 τ t) c) 0) w₀.1 := (hψ c).hasFDerivAt
    have hfst : HasFDerivAt (Prod.fst : (w574215 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ → _)
        (ContinuousLinearMap.fst ℂ (w574215 g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)) w₀ := hasFDerivAt_fst
    have w579870 := w774950.comp w₀ hfst
    have hd : HasFDerivAt (fun w : (w574215 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
        w667951 M (w730529 τ w.1) c)
        ((fderiv ℂ (fun t => w667951 M (w730529 τ t) c) 0).comp
          (ContinuousLinearMap.fst ℂ (w574215 g → ℂ) ((Fin g → ℂ) × ℂ × ℂ))) w₀ := by
      simpa only [Function.comp_def] using w579870
    have h3 := congrArg (fun A => A u) (h1.unique (hs.mul hd))
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
      _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coe_fst', smul_eq_mul, w₀, w190758, one_mul] at h3
    rw [h3]
  have hL2 : ∀ (u : (w574215 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ) (c : w935068 g M),
      L u (Sum.inr c) = fderiv ℂ (fun p : (w574215 g → ℂ) × (Fin g → ℂ) =>
        w304546 M (w730529 τ p.1) p.2 c) (0, z₀) (u.1, u.2.1) +
        w304546 M τ z₀ c * u.2.2.2 := by
    intro u c
    have h1 := hasFDerivAt_pi'.1 hΦ.hasFDerivAt (Sum.inr c)
    rw [w382318] at h1
    have w579870 := (hφ c z₀).hasFDerivAt.comp w₀ w285409
    have hd : HasFDerivAt (fun w : (w574215 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
        w304546 M (w730529 τ w.1) w.2.1 c)
        ((fderiv ℂ (fun p : (w574215 g → ℂ) × (Fin g → ℂ) =>
          w304546 M (w730529 τ p.1) p.2 c) (0, z₀)).comp
          ((ContinuousLinearMap.fst ℂ (w574215 g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)).prod
            (ContinuousLinearMap.fst ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
              ContinuousLinearMap.snd ℂ (w574215 g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)))) w₀ := by
      simpa only [Function.comp_def] using w579870
    have h3 := congrArg (fun A => A u) (h1.unique (hr.mul hd))
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
      _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.prod_apply, smul_eq_mul, w₀,
      w190758, one_mul] at h3
    rw [h3]
  have hz : ∀ c : w935068 g M, fderiv ℂ (fun z => w304546 M τ z c) z₀ =
      (fderiv ℂ (fun p : (w574215 g → ℂ) × (Fin g → ℂ) =>
        w304546 M (w730529 τ p.1) p.2 c) (0, z₀)).comp
        (ContinuousLinearMap.inr ℂ (w574215 g → ℂ) (Fin g → ℂ)) := by
    intro c
    have h := (hφ c z₀).hasFDerivAt.comp z₀
      (ContinuousLinearMap.inr ℂ (w574215 g → ℂ) (Fin g → ℂ)).hasFDerivAt
    have he : (fun z => w304546 M τ z c) =
        (fun p : (w574215 g → ℂ) × (Fin g → ℂ) =>
          w304546 M (w730529 τ p.1) p.2 c) ∘ Prod.mk (0 : w574215 g → ℂ) := by
      funext z
      simp [w190758]
    rw [he]
    exact h.fderiv
  have w409795 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  refine (injective_iff_map_eq_zero L).2 fun u hu => ?_
  set w : Option (w574215 g) → ℂ := fun t => t.elim u.2.2.1 fun p => 2 * Real.pi * I * u.1 p
  have w088162 : (Matrix.of fun a t : Option (w574215 g) =>
      t.elim (w667951 M τ (f a)) fun p => w424508 M τ (f a) p) *ᵥ w = 0 := by
    funext a
    have h := w831488 u (f a)
    rw [hu, w618343] at h
    have hsum : ∑ p, u.1 p * fderiv ℂ (fun t => w667951 M (w730529 τ t) (f a)) 0
        (Pi.single p 1) = ∑ p, w424508 M τ (f a) p * (2 * Real.pi * I * u.1 p) :=
      Finset.sum_congr rfl fun p _ => by rw [v229034 (hψ (f a)).hasFDerivAt p]; ring
    simp only [mulVec, dotProduct, Fintype.sum_option, of_apply, Option.elim, w, Pi.zero_apply]
      at h ⊢
    linear_combination -h - hsum
  have hw := Matrix.eq_zero_of_mulVec_eq_zero hf w088162
  have hs0 : u.2.2.1 = 0 := congrFun hw none
  have w846707 : u.1 = 0 := funext fun p =>
    (mul_eq_zero.1 (congrFun hw (some p))).resolve_left w409795
  set v : Option (Fin g) → ℂ := fun t => t.elim u.2.2.2 fun j => u.2.1 j
  have w500740 : (Matrix.of fun s t : Option (Fin g) =>
      t.elim (w304546 M τ z₀ (J s)) fun j =>
        fderiv ℂ (fun w => w304546 M τ w (J s)) z₀ (Pi.single j 1)) *ᵥ v = 0 := by
    funext a
    have h := hL2 u (J a)
    rw [hu, w846707] at h
    have w745081 : fderiv ℂ (fun p : (w574215 g → ℂ) × (Fin g → ℂ) =>
        w304546 M (w730529 τ p.1) p.2 (J a)) (0, z₀) ((0 : w574215 g → ℂ), u.2.1) =
        ∑ j, fderiv ℂ (fun w => w304546 M τ w (J a)) z₀ (Pi.single j 1) * u.2.1 j := by
      have e1 : fderiv ℂ (fun p : (w574215 g → ℂ) × (Fin g → ℂ) =>
          w304546 M (w730529 τ p.1) p.2 (J a)) (0, z₀) ((0 : w574215 g → ℂ), u.2.1) =
          fderiv ℂ (fun w => w304546 M τ w (J a)) z₀ u.2.1 := by
        rw [hz (J a)]
        rfl
      rw [e1, w618343]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    simp only [mulVec, dotProduct, Fintype.sum_option, of_apply, Option.elim, v, Pi.zero_apply]
      at h ⊢
    linear_combination -h - w745081
  have w573381 := Matrix.eq_zero_of_mulVec_eq_zero w513829 w500740
  have hr0 : u.2.2.2 = 0 := congrFun w573381 none
  have w333658 : u.2.1 = 0 := funext fun j => congrFun w573381 (some j)
  exact Prod.ext w846707 (Prod.ext w333658 (Prod.ext hs0 hr0))

theorem w371153 : w112124 := by
  intro w905291 w822870 w875129 g
  obtain ⟨M₁, hM₁, hF⟩ := w905291 g
  obtain ⟨M₂, hM₂, w512847⟩ := w822870 g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, fun M hM hdvd τ z₀ hτ => ?_⟩
  obtain ⟨ε, hε, hS, hC⟩ := w875129 g M τ hτ
  obtain ⟨f, hf⟩ := hF M hM ((dvd_mul_right M₁ M₂).trans hdvd) τ hτ
  obtain ⟨J, w513829⟩ := w512847 M hM ((dvd_mul_left M₂ M₁).trans hdvd) τ hτ z₀
  exact ⟨ε, hε, hS, w066449 hC, w129859 hε hC hf w513829⟩

end w439130.w611278
