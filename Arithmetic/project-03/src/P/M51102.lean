module

public import P.M78757

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex MvPolynomial Topology

variable {g : ℕ}

private theorem w498412 (g : ℕ) : Fintype.card (w574215 g) = g * (g + 1) / 2 := by
  rw [← Fintype.card_congr (Sym2.sortEquiv : Sym2 (Fin g) ≃ {p : Fin g × Fin g // p.1 ≤ p.2}),
    Sym2.card, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

private theorem w190758 (τ : Matrix (Fin g) (Fin g) ℂ) : w730529 τ 0 = τ := by
  simp [w730529]

private theorem w612528 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Continuous fun p : (Fin d → ℂ) × ℂ => w588340 F p.1 p.2 := by
  simp only [w588340, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

private theorem w685798 {M : ℕ} {T : Finset (w935068 g M)}
    (hT : w699993 M T) : T.Nonempty := by
  obtain ⟨c, hc, -⟩ := hT.2.surjOn
    (show ((fun _ => 0, fun _ => 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈
      {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} from fun _ => by simp)
  exact ⟨c, hc⟩

private theorem w464938 (g M : ℕ) :
    w537183 g M ⊆ zeroLocus ℂ (w351290 g M) :=
  fun x hx _ hp => (mem_vanishingIdeal_iff.1 hp) x hx

private theorem w771202 {ι : Type} (x : ι → ℂ) (p : MvPolynomial ι ℂ) :
    aeval x p = eval x p :=
  rfl

private theorem w351683 {ι : Type} {d : ℕ} (𝒢 : w969611 ι d) (x : ι → ℂ)
    (R : MvPolynomial (Fin d) ℂ) : eval x (aeval 𝒢.coord R) = eval (𝒢.v812463 x) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p j hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, eval_X]; rfl

private def w291549 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (w : ℂ × (w574215 g → ℂ)) : w935068 g M ⊕ Frame g M → ℂ :=
  Sum.elim (fun c => w.1 * w667951 M (w730529 τ w.2) c)
    (fun f => w.1 ^ w277345 g * w593078 M (w730529 τ w.2) f)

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

private theorem w290531 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {c : w935068 g M}
    (hθ : DifferentiableAt ℂ (fun t => w667951 M (w730529 τ t) c) 0)
    (v : w574215 g → ℂ) :
    fderiv ℂ (fun t => w667951 M (w730529 τ t) c) 0 v =
      ∑ p, v p * (2 * Real.pi * I * w424508 M τ c p) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← v229034 hθ.hasFDerivAt p, ← smul_eq_mul, ← map_smul]
  congr 1
  ext q
  by_cases h : q = p
  · subst h; simp
  · simp [h]

private theorem w924270 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {s : ℂ} (hs : s ≠ 0) {f : Frame g M} (hf : w593078 M τ f ≠ 0)
    (hθ : ∀ c, DifferentiableAt ℂ (fun t => w667951 M (w730529 τ t) c) 0)
    (hΦ : DifferentiableAt ℂ (w291549 M τ) (s, 0)) :
    Function.Injective (fderiv ℂ (w291549 M τ) (s, 0)) := by
  set L := fderiv ℂ (w291549 M τ) (s, 0)
  have hcomp : ∀ (c : w935068 g M) (u : ℂ × (w574215 g → ℂ)),
      L u (Sum.inl c) = s * ∑ p, u.2 p * (2 * Real.pi * I * w424508 M τ c p) +
        w667951 M τ c * u.1 := by
    intro c u
    have h1 : HasFDerivAt (fun w : ℂ × (w574215 g → ℂ) =>
        w.1 * w667951 M (w730529 τ w.2) c)
        ((ContinuousLinearMap.proj (Sum.inl c)).comp L) (s, 0) :=
      hasFDerivAt_pi'.1 hΦ.hasFDerivAt (Sum.inl c)
    have hd : HasFDerivAt (fun w : ℂ × (w574215 g → ℂ) =>
        w667951 M (w730529 τ w.2) c)
        ((fderiv ℂ (fun t => w667951 M (w730529 τ t) c) 0).comp
          (ContinuousLinearMap.snd ℂ ℂ (w574215 g → ℂ))) (s, 0) :=
      by
        have hsnd : HasFDerivAt (Prod.snd : ℂ × (w574215 g → ℂ) → w574215 g → ℂ)
            (ContinuousLinearMap.snd ℂ ℂ (w574215 g → ℂ)) (s, 0) := hasFDerivAt_snd
        have w425588 : HasFDerivAt (fun t => w667951 M (w730529 τ t) c)
            (fderiv ℂ (fun t => w667951 M (w730529 τ t) c) 0)
            (Prod.snd ((s, 0) : ℂ × (w574215 g → ℂ))) := (hθ c).hasFDerivAt
        exact w425588.comp _ hsnd
    have h2 := (hasFDerivAt_fst (p := ((s, 0) : ℂ × (w574215 g → ℂ)))).mul hd
    have h3 := congrArg (fun A => A u) (h1.unique h2)
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
      _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coe_fst', smul_eq_mul, w190758] at h3
    rw [h3, w290531 (hθ c)]
  have w409795 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  refine (injective_iff_map_eq_zero L).2 fun u hu => ?_
  set w : Option (w574215 g) → ℂ := fun t => t.elim u.1 fun p => s * (2 * Real.pi * I) * u.2 p
  have w557112 : (Matrix.of fun a t : Option (w574215 g) =>
      t.elim (w667951 M τ (f a)) fun p => w424508 M τ (f a) p).det ≠ 0 := hf
  have w088162 : (Matrix.of fun a t : Option (w574215 g) =>
      t.elim (w667951 M τ (f a)) fun p => w424508 M τ (f a) p) *ᵥ w = 0 := by
    funext a
    have h := hcomp (f a) u
    rw [hu] at h
    have hsum : ∑ p, w424508 M τ (f a) p * (s * (2 * Real.pi * I) * u.2 p) =
        s * ∑ p, u.2 p * (2 * Real.pi * I * w424508 M τ (f a) p) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    simp only [mulVec, dotProduct, Fintype.sum_option, of_apply, Option.elim, w, Pi.zero_apply]
      at h ⊢
    linear_combination -h + hsum
  have hw := Matrix.eq_zero_of_mulVec_eq_zero w557112 w088162
  refine Prod.ext (congrFun hw none) (funext fun p => ?_)
  have hp : s * (2 * Real.pi * I) * u.2 p = 0 := congrFun hw (some p)
  exact (mul_eq_zero.1 hp).resolve_left (mul_ne_zero hs w409795)

private theorem w682003 {M : ℕ}
    (w733848 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → ∃ f : Frame g M, w593078 M τ f ≠ 0)
    (hθ : w555604) (hW : w436434) (w016013 : w816565)
    {T : Finset (w935068 g M)} (hT : w699993 M T) {d : ℕ}
    (𝒢 : w969611 (w935068 g M ⊕ Frame g M) d)
    (h𝒢 : 𝒢.v381033 (w351290 g M) (rename Sum.inl (w787330 T)))
    (hd : d ≤ g * (g + 1) / 2 + 1) {y : w935068 g M ⊕ Frame g M → ℂ}
    (hy : y ∈ w537183 g M) (hD : eval (𝒢.v812463 y) 𝒢.w739387 ≠ 0) :
    ∃ O ∈ 𝓝 y, zeroLocus ℂ (w351290 g M) ∩ O ⊆ w537183 g M := by
  have hy0 := w464938 g M hy
  have hh := (h𝒢.2.2.2.2.2.2.1 y hy0 hD).1
  obtain ⟨τ, hτ, s, rfl⟩ := hy
  have hs : s ≠ 0 := by
    rintro rfl
    obtain ⟨c, hc⟩ := w685798 hT
    apply hh
    rw [eval_rename, w787330, map_prod]
    exact Finset.prod_eq_zero hc (by simp)
  obtain ⟨ε₁, hε₁, hS₁, hC₁⟩ := hθ g M τ hτ
  obtain ⟨ε₂, hε₂, -, hC₂⟩ := hW g M τ hτ
  obtain ⟨f, hf⟩ := w733848 τ hτ
  set ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  set V : Set (ℂ × (w574215 g → ℂ)) := Set.univ ×ˢ Metric.ball 0 ε
  have hV : IsOpen V := isOpen_univ.prod Metric.isOpen_ball
  have hw₀ : ((s, 0) : ℂ × (w574215 g → ℂ)) ∈ V := ⟨trivial, Metric.mem_ball_self hε⟩
  have hV₁ : ∀ w ∈ V, w.2 ∈ Metric.ball (0 : w574215 g → ℂ) ε₁ :=
    fun w hw => Metric.ball_subset_ball (min_le_left _ _) hw.2
  have hV₂ : ∀ w ∈ V, w.2 ∈ Metric.ball (0 : w574215 g → ℂ) ε₂ :=
    fun w hw => Metric.ball_subset_ball (min_le_right _ _) hw.2
  have hcone : ∀ w ∈ V, w291549 M τ w ∈ w537183 g M :=
    fun w hw => ⟨_, hS₁ w.2 (mem_ball_zero_iff.1 (hV₁ w hw)), w.1, rfl⟩
  have hsmooth : ContDiffOn ℂ 1 (w291549 M τ) V := by
    refine contDiffOn_pi.2 fun i => ?_
    cases i with
    | inl c =>
      exact contDiffOn_fst.mul ((hC₁ c).comp contDiffOn_snd hV₁)
    | inr f' =>
      exact (contDiffOn_fst.pow _).mul ((hC₂ f').comp contDiffOn_snd hV₂)
  have hball : Metric.ball (0 : w574215 g → ℂ) ε₁ ∈ 𝓝 0 :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε₁)
  have hθ₀ : ∀ c, DifferentiableAt ℂ (fun t => w667951 M (w730529 τ t) c) 0 :=
    fun c => ((hC₁ c).differentiableOn one_ne_zero 0 (Metric.mem_ball_self hε₁)).differentiableAt
      hball
  have hΦ : DifferentiableAt ℂ (w291549 M τ) (s, 0) :=
    (hsmooth.differentiableOn one_ne_zero _ hw₀).differentiableAt (hV.mem_nhds hw₀)
  have w107972 : w291549 M τ (s, 0) = Sum.elim (fun c => s * w667951 M τ c)
      (fun f => s ^ w277345 g * w593078 M τ f) := by
    simp only [w291549, w190758]
  have hdim : d ≤ Module.finrank ℂ (ℂ × (w574215 g → ℂ)) := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
      w498412]
    omega
  obtain ⟨O, hO, w916612⟩ := w016013 _ _ _ d 𝒢 h𝒢 (ℂ × (w574215 g → ℂ)) hdim
    (w291549 M τ) V (s, 0) hV hw₀ hsmooth
    (w924270 hs hf hθ₀ hΦ)
    (fun w hw => w464938 g M (hcone w hw)) (by rwa [w107972])
  rw [w107972] at hO
  refine ⟨O, hO, fun z hz => ?_⟩
  obtain ⟨w, hw, hwz⟩ := w916612 hz
  rw [← hwz]
  exact hcone w hw

private theorem w633197 (w582830 : w842130) {M : ℕ}
    {h : MvPolynomial (w935068 g M ⊕ Frame g M) ℂ} {d : ℕ}
    (𝒢 : w969611 (w935068 g M ⊕ Frame g M) d)
    (h𝒢 : 𝒢.v381033 (w351290 g M) h) : d ≤ g * (g + 1) / 2 + 1 := by
  by_contra hlt
  have hle : g * (g + 1) / 2 + 2 ≤ d := by omega
  obtain ⟨R, hR, w586463⟩ := w582830 g M fun i => 𝒢.coord (Fin.castLE hle i)
  refine h𝒢.2.2.2.1 (rename (Fin.castLE hle) R) (fun h0 => hR ?_) ?_
  · exact rename_injective _ (Fin.castLE_injective hle) (by rw [h0, map_zero])
  · rw [aeval_rename]
    exact w586463

private theorem w157562 {M : ℕ}
    (w733848 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → ∃ f : Frame g M, w593078 M τ f ≠ 0)
    (w582830 : w842130) (hθ : w555604) (hW : w436434)
    (w144644 : ∀ x ∈ closure (w537183 g M),
      (∃ T : Finset (w935068 g M), w699993 M T ∧
        eval (fun c => x (Sum.inl c)) (w787330 T) ≠ 0) → x ∈ w537183 g M)
    (w502752 : w587018) (w016013 : w816565)
    {T : Finset (w935068 g M)} (hT : w699993 M T) {d : ℕ}
    (𝒢 : w969611 (w935068 g M ⊕ Frame g M) d)
    (h𝒢 : 𝒢.v381033 (w351290 g M) (rename Sum.inl (w787330 T))) :
    zeroLocus ℂ (w351290 g M) ∩ {y | eval (𝒢.v812463 y) 𝒢.w739387 ≠ 0} ⊆
      w537183 g M := by
  have hd := w633197 w582830 𝒢 h𝒢
  obtain ⟨w295639, hirr, hD0, hind, -, w839783, hnum, hsurj, hsep⟩ := id h𝒢
  set w310941 := {p : (Fin d → ℂ) × ℂ | eval p.1 𝒢.w739387 ≠ 0 ∧ w588340 𝒢.eqn p.1 p.2 = 0}
  have hconn : IsConnected w310941 := w502752 d 𝒢.eqn 𝒢.w739387 w295639 hirr hD0 hsep
  have : ConnectedSpace w310941 := isConnected_iff_connectedSpace.1 hconn
  let inv : (Fin d → ℂ) × ℂ → w935068 g M ⊕ Frame g M → ℂ :=
    fun p i => w588340 (𝒢.w136368 i) p.1 p.2 / eval p.1 𝒢.w739387
  have hinv : ∀ y ∈ zeroLocus ℂ (w351290 g M), eval (𝒢.v812463 y) 𝒢.w739387 ≠ 0 →
      inv (𝒢.v812463 y, eval y 𝒢.sep) = y := by
    intro y hy hD
    funext i
    change w588340 (𝒢.w136368 i) (𝒢.v812463 y) (eval y 𝒢.sep) / eval (𝒢.v812463 y) 𝒢.w739387 = y i
    rw [← (hnum y hy hD).2 i, mul_div_cancel_left₀ _ hD]
  have hcov : ∀ p ∈ w310941, inv p ∈ zeroLocus ℂ (w351290 g M) ∧
      𝒢.v812463 (inv p) = p.1 := by
    rintro ⟨t, u⟩ ⟨hD, hF⟩
    obtain ⟨y, hy, hc, hs⟩ := hsurj t u hD hF
    subst hc hs
    rw [hinv y hy hD]
    exact ⟨hy, rfl⟩
  have hcont : Continuous fun p : w310941 => inv p.1 :=
    continuous_pi fun i => ((w612528 _).comp continuous_subtype_val).div
      ((MvPolynomial.continuous_eval _).comp (continuous_fst.comp continuous_subtype_val))
      fun p => p.2.1
  let S : Set w310941 := {p | inv p.1 ∈ w537183 g M}
  have hclosed : IsClosed S := by
    refine isClosed_of_closure_subset fun p hp => ?_
    have h1 : inv p.1 ∈ closure (w537183 g M) := hcont.closure_preimage_subset _ hp
    obtain ⟨hz, hc⟩ := hcov p.1 p.2
    have hh := (hnum _ hz (by rw [hc]; exact p.2.1)).1
    rw [eval_rename] at hh
    exact w144644 _ h1 ⟨T, hT, hh⟩
  have hopen : IsOpen S := by
    refine isOpen_iff_mem_nhds.2 fun p hp => ?_
    obtain ⟨-, hc⟩ := hcov p.1 p.2
    obtain ⟨O, hO, w916612⟩ := w682003 w733848 hθ hW w016013 hT 𝒢 h𝒢 hd hp
      (by rw [hc]; exact p.2.1)
    filter_upwards [hcont.continuousAt.preimage_mem_nhds hO] with q hq
    exact w916612 ⟨(hcov q.1 q.2).1, hq⟩
  have w713276 : S.Nonempty := by
    have hnot := hind 𝒢.w739387 hD0
    simp only [w351290, mem_vanishingIdeal_iff, not_forall] at hnot
    obtain ⟨z, hz, w201816⟩ := hnot
    rw [w771202, w351683] at w201816
    have w333658 := w464938 g M hz
    refine ⟨⟨(𝒢.v812463 z, eval z 𝒢.sep), w201816, w839783 z w333658⟩, ?_⟩
    change inv (𝒢.v812463 z, eval z 𝒢.sep) ∈ w537183 g M
    rw [hinv z w333658 w201816]
    exact hz
  have hS : S = Set.univ := (isClopen_iff.1 ⟨hclosed, hopen⟩).resolve_left w713276.ne_empty
  rintro y ⟨hy, w492350⟩
  have hmem : (⟨(𝒢.v812463 y, eval y 𝒢.sep), w492350, w839783 y hy⟩ : w310941) ∈ S := hS ▸ Set.mem_univ _
  change inv (𝒢.v812463 y, eval y 𝒢.sep) ∈ w537183 g M at hmem
  rwa [hinv y hy w492350] at hmem

theorem w380777 : w033492 := by
  intro w371800 w582830 w905291 hθ hW w330560 w125327 w553999 w502752 w016013 g
  obtain ⟨M₁, hM₁, w733848⟩ := w905291 g
  obtain ⟨M₂, hM₂, w144644⟩ := w330560 g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, fun M hM w157548 x hx ⟨T, hT, hχ⟩ => ?_⟩
  have w801597 := w144644 M hM (dvd_trans (dvd_mul_left _ _) w157548)
  refine w801597 x ?_ ⟨T, hT, hχ⟩
  have hh : rename Sum.inl (w787330 T) ∉ w351290 g M := by
    intro hmem
    have h0 := hx _ hmem
    rw [w771202, eval_rename] at h0
    exact hχ h0
  obtain ⟨d, 𝒢, h𝒢⟩ := w125327 _ _ (w371800 g M) _ hh
  exact closure_mono (w157562
    (w733848 M hM (dvd_trans (dvd_mul_right _ _) w157548)) w582830 hθ hW w801597 w502752 w016013 hT 𝒢 h𝒢)
    (w553999 _ _ _ d 𝒢 (w371800 g M) h𝒢 hx)

end w439130.w611278
