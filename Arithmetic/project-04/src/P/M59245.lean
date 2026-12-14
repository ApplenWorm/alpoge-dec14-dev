import P.M61363
import P.M89416
import P.M50536
import P.M62382

noncomputable section

open Metric Complex Set Filter Topology MeasureTheory w439130.w772194.w438592.w925543

namespace w439130.w772194

variable {N n : ℕ}

private def v812463 (L : ℂ → Fin (n + 1) → v506607 N) (V : ℂ → v506607 N) (z : ℂ) : v506607 (n + 1) :=
  fun a => L z a ⬝ᵥ V z

private theorem w077015 {L : ℂ → Fin (n + 1) → v506607 N} {V : ℂ → v506607 N} {z : ℂ}
    (hL : AnalyticAt ℂ L z) (hV : AnalyticAt ℂ V z) : AnalyticAt ℂ (v812463 L V) z := by
  rw [analyticAt_pi_iff]
  intro a
  have w364312 : AnalyticAt ℂ (fun w => L w a) z := analyticAt_pi_iff.1 hL a
  simp only [v812463, dotProduct]
  have h := Finset.analyticAt_sum (f := fun i w => L w a i * V w i) Finset.univ
    (fun i _ => (analyticAt_pi_iff.1 w364312 i).mul (analyticAt_pi_iff.1 hV i))
  convert h using 1
  ext w
  simp

private theorem w569332 {L : ℂ → Fin (n + 1) → v506607 N} {V : ℂ → v506607 N} {z : ℂ}
    (hL : DifferentiableAt ℂ L z) (hV : DifferentiableAt ℂ V z) :
    HasDerivAt (v812463 L V) (fun a => deriv L z a ⬝ᵥ V z + L z a ⬝ᵥ deriv V z) z := by
  rw [hasDerivAt_pi]
  intro a
  have w364312 : HasDerivAt (fun w => L w a) (deriv L z a) z := hasDerivAt_pi.1 hL.hasDerivAt a
  have hV' := hV.hasDerivAt
  simp only [v812463, dotProduct]
  rw [← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  have h1 : HasDerivAt (fun w => L w a i) (deriv L z a i) z := hasDerivAt_pi.1 w364312 i
  have h2 : HasDerivAt (fun w => V w i) (deriv V z i) z := hasDerivAt_pi.1 hV' i
  convert h1.mul h2 using 1

private theorem w291589 {L : ℂ → Fin (n + 1) → v506607 N} {V : ℂ → v506607 N} {z : ℂ}
    (hL : DifferentiableAt ℂ L z) (hV : DifferentiableAt ℂ V z) :
    ‖deriv (v812463 L V) z‖ ≤ N * (‖deriv L z‖ * ‖V z‖ + ‖L z‖ * ‖deriv V z‖) := by
  rw [(w569332 hL hV).deriv]
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
  calc ‖deriv L z a ⬝ᵥ V z + L z a ⬝ᵥ deriv V z‖
      ≤ ‖deriv L z a ⬝ᵥ V z‖ + ‖L z a ⬝ᵥ deriv V z‖ := norm_add_le _ _
    _ ≤ N * ‖deriv L z a‖ * ‖V z‖ + N * ‖L z a‖ * ‖deriv V z‖ :=
        add_le_add (w438592.w925543.w316091.w813733 _ _)
          (w438592.w925543.w316091.w813733 _ _)
    _ ≤ N * ‖deriv L z‖ * ‖V z‖ + N * ‖L z‖ * ‖deriv V z‖ := by
        gcongr
        · exact norm_le_pi_norm (deriv L z) a
        · exact norm_le_pi_norm (L z) a
    _ = N * (‖deriv L z‖ * ‖V z‖ + ‖L z‖ * ‖deriv V z‖) := by ring

private theorem w011151 {E : v506607 N × (Fin (n + 1) → v506607 N) × v506607 (n + 1) → v506607 N}
    {X V : ℂ → v506607 N} {L : ℂ → Fin (n + 1) → v506607 N} {s z : ℂ}
    (hX : AnalyticAt ℂ X z) (hL : AnalyticAt ℂ L z) (hV : AnalyticAt ℂ V z)
    (hE : AnalyticAt ℂ E (X z, L z, s • v812463 L V z)) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => E (X p.2, L p.2, p.1 • v812463 L V p.2)) (s, z) := by
  have w009678 : AnalyticAt ℂ (fun p : ℂ × ℂ => v812463 L V p.2) (s, z) :=
    AnalyticAt.comp (g := v812463 L V) (f := fun p : ℂ × ℂ => p.2) (w077015 hL hV) analyticAt_snd
  have hX2 : AnalyticAt ℂ (fun p : ℂ × ℂ => X p.2) (s, z) := hX.comp analyticAt_snd
  have hL2 : AnalyticAt ℂ (fun p : ℂ × ℂ => L p.2) (s, z) := hL.comp analyticAt_snd
  have hg : AnalyticAt ℂ (fun p : ℂ × ℂ => (X p.2, L p.2, p.1 • v812463 L V p.2)) (s, z) :=
    hX2.prod (hL2.prod (analyticAt_fst.smul w009678))
  exact AnalyticAt.comp (g := E) (f := fun p : ℂ × ℂ => (X p.2, L p.2, p.1 • v812463 L V p.2)) hE hg

private theorem w538805 {E : v506607 N × (Fin (n + 1) → v506607 N) × v506607 (n + 1) → v506607 N}
    {X V : ℂ → v506607 N} {L : ℂ → Fin (n + 1) → v506607 N} {s z : ℂ}
    (hX : DifferentiableAt ℂ X z) (hL : DifferentiableAt ℂ L z) (hV : DifferentiableAt ℂ V z)
    (hE : DifferentiableAt ℂ E (X z, L z, s • v812463 L V z)) :
    ‖deriv (fun w => E (X w, L w, s • v812463 L V w)) z‖ ≤
      ‖fderiv ℂ E (X z, L z, s • v812463 L V z)‖ * (‖deriv X z‖ + ‖deriv L z‖ + ‖s‖ * ‖deriv (v812463 L V) z‖) := by
  have hc := w569332 hL hV
  have hg : HasDerivAt (fun w => (X w, L w, s • v812463 L V w))
      (deriv X z, deriv L z, s • deriv (v812463 L V) z) z :=
    hX.hasDerivAt.prodMk (hL.hasDerivAt.prodMk (hc.differentiableAt.hasDerivAt.const_smul s))
  have h := hE.hasFDerivAt.comp_hasDerivAt z hg
  rw [show deriv (fun w => E (X w, L w, s • v812463 L V w)) z = _ from h.deriv]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  gcongr
  simp only [Prod.norm_def, norm_smul]
  refine max_le ?_ (max_le ?_ ?_)
  · have := norm_nonneg (deriv L z); have := norm_nonneg (deriv (v812463 L V) z); nlinarith [norm_nonneg s]
  · have := norm_nonneg (deriv X z); have := norm_nonneg (deriv (v812463 L V) z); nlinarith [norm_nonneg s]
  · have := norm_nonneg (deriv X z); have := norm_nonneg (deriv L z); linarith


private theorem w800432 {k : ℕ} {f g : ℂ → v506607 k} {f' g' : v506607 k} {z : ℂ}
    (hf : HasDerivAt f f' z) (hg : HasDerivAt g g' z) :
    HasDerivAt (fun w => f w ⬝ᵥ g w) (f' ⬝ᵥ g z + f z ⬝ᵥ g') z := by
  have hf' := hasDerivAt_pi.1 hf
  have hg' := hasDerivAt_pi.1 hg
  have := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hf' i).mul (hg' i))
  simpa [dotProduct, Finset.sum_add_distrib] using this

private theorem w326590 (C : Cone N n) {y : v506607 N} {B L : Fin (n + 1) → v506607 N} {ρ : ℝ}
    {E : v506607 N × (Fin (n + 1) → v506607 N) × v506607 (n + 1) → v506607 N} {V : v506607 N}
    (w477261 : ∀ V, C.v864413 y V → V ∈ Submodule.span ℂ (Set.range B))
    (w637352 : ∀ a b, L a ⬝ᵥ B b = if a = b then 1 else 0) (hρ : 0 < ρ) (w076856 : E (y, L, 0) = y)
    (hE : ∀ v ∈ closedBall (0 : v506607 (n + 1)) ρ, AnalyticAt ℂ E (y, L, v) ∧ E (y, L, v) ∈ C.w715738 ∧
      ∀ a, L a ⬝ᵥ (E (y, L, v) - y) = v a) (hV : C.v864413 y V) :
    deriv (fun s : ℂ => E (y, L, s • fun a => L a ⬝ᵥ V)) 0 = V := by
  have hd : DifferentiableAt ℂ E (y, L, 0) := (hE 0 (mem_closedBall_self hρ.le)).1.differentiableAt
  have w706694 : HasDerivAt (fun s : ℂ => ((y, L, s • fun a => L a ⬝ᵥ V) :
      v506607 N × (Fin (n + 1) → v506607 N) × v506607 (n + 1)))
      ((0 : v506607 N), (0 : Fin (n + 1) → v506607 N), fun a => L a ⬝ᵥ V) 0 := by
    refine (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk ?_)
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const (fun a => L a ⬝ᵥ V)
  have hd' : HasFDerivAt E (fderiv ℂ E (y, L, 0)) (y, L, (0 : ℂ) • fun a => L a ⬝ᵥ V) := by
    simpa using hd.hasFDerivAt
  have h := hd'.comp_hasDerivAt (0 : ℂ) w706694
  refine h.deriv.trans ?_
  rw [w438592.w925543.w316091.w848511 C w477261 w637352 hρ w076856 hE]
  exact (w438592.w925543.w316091.w301498 w637352 (w477261 V hV)).symm

private theorem w156450 (C : Cone N n) {X V : ℂ → v506607 N} {L : ℂ → Fin (n + 1) → v506607 N}
    {B : Fin (n + 1) → v506607 N} {ρ : ℝ} {E : v506607 N × (Fin (n + 1) → v506607 N) × v506607 (n + 1) → v506607 N}
    (hX : AnalyticAt ℂ X 0) (hL : AnalyticAt ℂ L 0) (hV : AnalyticAt ℂ V 0) (hV0 : V 0 = 0)
    (htan : ∀ᶠ z in 𝓝 0, C.v864413 (X z) (V z)) (w430777 : ∀ᶠ z in 𝓝 0, E (X z, L z, 0) = X z)
    (w477261 : ∀ V, C.v864413 (X 0) V → V ∈ Submodule.span ℂ (Set.range B))
    (w637352 : ∀ a b, L 0 a ⬝ᵥ B b = if a = b then 1 else 0) (hρ : 0 < ρ) (w076856 : E (X 0, L 0, 0) = X 0)
    (hE : ∀ v ∈ closedBall (0 : v506607 (n + 1)) ρ, AnalyticAt ℂ E (X 0, L 0, v) ∧ E (X 0, L 0, v) ∈ C.w715738 ∧
      ∀ a, L 0 a ⬝ᵥ (E (X 0, L 0, v) - X 0) = v a) (t : ℂ) :
    deriv (fun z => E (X z, L z, t • v812463 L V z)) 0 = deriv X 0 + t • deriv V 0 := by
  have hd : DifferentiableAt ℂ E (X 0, L 0, 0) := (hE 0 (mem_closedBall_self hρ.le)).1.differentiableAt
  have hX' := hX.differentiableAt.hasDerivAt
  have hL' := hL.differentiableAt.hasDerivAt
  have hV' := hV.differentiableAt.hasDerivAt
  have hc : HasDerivAt (v812463 L V) (fun a => L 0 a ⬝ᵥ deriv V 0) 0 := by
    refine hasDerivAt_pi.2 fun a => ?_
    have h := w800432 (hasDerivAt_pi.1 hL' a) hV'
    simpa [v812463, hV0] using h
  have hc0 : v812463 L V 0 = 0 := by funext a; simp [v812463, hV0]
  have h1 : fderiv ℂ E (X 0, L 0, 0) (deriv X 0, deriv L 0, 0) = deriv X 0 := by
    have hg : HasDerivAt (fun z => ((X z, L z, (0 : v506607 (n + 1))) :
        v506607 N × (Fin (n + 1) → v506607 N) × v506607 (n + 1))) (deriv X 0, deriv L 0, 0) 0 :=
      hX'.prodMk (hL'.prodMk (hasDerivAt_const _ _))
    have h := hd.hasFDerivAt.comp_hasDerivAt (0 : ℂ) hg
    have h2 : HasDerivAt X (fderiv ℂ E (X 0, L 0, 0) (deriv X 0, deriv L 0, 0)) 0 :=
      h.congr_of_eventuallyEq (by filter_upwards [w430777] with z hz; exact hz.symm)
    exact h2.unique hX'
  have w998280 : C.v864413 (X 0) (deriv V 0) := by
    intro j
    have hgr : HasDerivAt (fun z => w466165 (C.eqn j) (X z))
        (fun i => ∑ k, MvPolynomial.eval (X 0) (MvPolynomial.pderiv k (MvPolynomial.pderiv i (C.eqn j))) *
          deriv X 0 k) 0 :=
      hasDerivAt_pi.2 fun i => w438592.w925543.w839052.w079593 _ hX'
    have h := w800432 hgr hV'
    rw [hV0, dotProduct_zero, zero_add] at h
    have h0 : HasDerivAt (fun z => w466165 (C.eqn j) (X z) ⬝ᵥ V z) 0 0 :=
      (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq
        (by filter_upwards [htan] with z hz; exact hz j)
    exact h.unique h0
  have h3 : fderiv ℂ E (X 0, L 0, 0) (0, 0, fun a => L 0 a ⬝ᵥ deriv V 0) = deriv V 0 := by
    rw [w438592.w925543.w316091.w848511 C w477261 w637352 hρ w076856 hE]
    exact (w438592.w925543.w316091.w301498 w637352 (w477261 _ w998280)).symm
  have hg : HasDerivAt (fun z => ((X z, L z, t • v812463 L V z) :
      v506607 N × (Fin (n + 1) → v506607 N) × v506607 (n + 1)))
      (deriv X 0, deriv L 0, t • fun a => L 0 a ⬝ᵥ deriv V 0) 0 :=
    hX'.prodMk (hL'.prodMk (hc.const_smul t))
  have w745764 : HasFDerivAt E (fderiv ℂ E (X 0, L 0, 0)) (X 0, L 0, t • v812463 L V 0) := by
    rw [hc0, smul_zero]; exact hd.hasFDerivAt
  have h := w745764.comp_hasDerivAt (0 : ℂ) hg
  refine h.deriv.trans ?_
  have hsplit : ((deriv X 0, deriv L 0, t • fun a => L 0 a ⬝ᵥ deriv V 0) :
      v506607 N × (Fin (n + 1) → v506607 N) × v506607 (n + 1)) =
      (deriv X 0, deriv L 0, 0) + t • ((0 : v506607 N), (0 : Fin (n + 1) → v506607 N),
        fun a => L 0 a ⬝ᵥ deriv V 0) := by
    simp
  rw [hsplit, map_add, map_smul, h1, h3]


private theorem w033609 {C : Cone N n} {T : ℝ} {X : ℂ → v506607 N} {B : ℂ → Fin n → v506607 N}
    {L : ℂ → Fin (n + 1) → v506607 N} (h : C.w369756 T X B L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    C.w012146 (X z) (Fin.cons (X z) (B z)) ∧ ‖X z‖ ≤ max T (N * T) ∧ 1 ≤ max T (N * T) * ‖X z‖ ∧
      ‖(Fin.cons (X z) (B z) : Fin (n + 1) → v506607 N)‖ ≤ max T (N * T) ∧ ‖L z‖ ≤ max T (N * T) ∧
      ∀ a b, L z a ⬝ᵥ (Fin.cons (X z) (B z) : Fin (n + 1) → v506607 N) b = if a = b then 1 else 0 := by
  obtain ⟨hfr, hX, hB, hL⟩ := h
  obtain ⟨hfz, w441784⟩ := hfr z hz
  have w861617 := hX.2.1 z hz
  have w670538 := hB.2.1 z hz
  have w917961 := hL.2.1 z hz
  have hT : 0 ≤ T := (norm_nonneg _).trans w861617
  have h1 : L z 0 ⬝ᵥ X z = 1 := by simpa using w441784 0 0
  have h2 : (1 : ℝ) ≤ N * ‖L z 0‖ * ‖X z‖ := by
    have := w316091.w813733 (L z 0) (X z)
    rwa [h1, norm_one] at this
  have h3 : ‖L z 0‖ ≤ T := (norm_le_pi_norm (L z) 0).trans w917961
  refine ⟨hfz, w861617.trans (le_max_left _ _), ?_, ?_, w917961.trans (le_max_left _ _), w441784⟩
  · calc (1 : ℝ) ≤ N * ‖L z 0‖ * ‖X z‖ := h2
      _ ≤ N * T * ‖X z‖ := by gcongr
      _ ≤ max T (N * T) * ‖X z‖ := by gcongr; exact le_max_right _ _
  · refine (pi_norm_le_iff_of_nonneg (hT.trans (le_max_left _ _))).2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using w861617.trans (le_max_left _ _)
    · simpa using ((norm_le_pi_norm (B z) j).trans w670538).trans (le_max_left _ _)

private theorem w416640 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {T : ℝ} {f : ℂ → E} (hf : w646351 T f) : IntegrableOn (fun z => ‖deriv f z‖ ^ 2) (ball 0 1) := by
  have hc : ContinuousOn (fun z => ‖deriv f z‖ ^ 2) (closedBall 0 1) :=
    (hf.1.deriv.continuousOn.norm).pow 2
  exact (hc.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

private theorem w030675 {E₁ E₂ E₃ E₄ : Type} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂] [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    [CompleteSpace E₃] [NormedAddCommGroup E₄] [NormedSpace ℂ E₄] {f : ℂ → E₄} {X : ℂ → E₁} {L : ℂ → E₂} {V : ℂ → E₃}
    {T c : ℝ} (hX : w646351 T X) (hL : w646351 T L) (hV : w646351 T V)
    (hf : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv f z‖ ≤ c * (‖deriv X z‖ + ‖deriv L z‖ + ‖deriv V z‖)) :
    ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2 ≤ c ^ 2 * (9 * T) := by
  have iX := w416640 hX
  have iL := w416640 hL
  have w616812 := w416640 hV
  have w822161 : IntegrableOn (fun z => ‖deriv X z‖ ^ 2 + ‖deriv L z‖ ^ 2) (ball 0 1) := iX.add iL
  have hsum : IntegrableOn (fun z => c ^ 2 * (3 * (‖deriv X z‖ ^ 2 + ‖deriv L z‖ ^ 2 + ‖deriv V z‖ ^ 2)))
      (ball 0 1) := ((iX.add iL).add w616812).const_mul 3 |>.const_mul (c ^ 2)
  calc ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2
      ≤ ∫ z in ball (0 : ℂ) 1, c ^ 2 * (3 * (‖deriv X z‖ ^ 2 + ‖deriv L z‖ ^ 2 + ‖deriv V z‖ ^ 2)) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity) hsum ?_
        refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => ?_)
        have h := hf z hz
        have h0 : 0 ≤ ‖deriv f z‖ := norm_nonneg _
        have hx := norm_nonneg (deriv X z)
        have hl := norm_nonneg (deriv L z)
        have w573381 := norm_nonneg (deriv V z)
        calc ‖deriv f z‖ ^ 2 ≤ (c * (‖deriv X z‖ + ‖deriv L z‖ + ‖deriv V z‖)) ^ 2 := pow_le_pow_left₀ h0 h 2
          _ ≤ _ := by
            rw [mul_pow]
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)
            nlinarith [sq_nonneg (‖deriv X z‖ - ‖deriv L z‖), sq_nonneg (‖deriv X z‖ - ‖deriv V z‖),
              sq_nonneg (‖deriv L z‖ - ‖deriv V z‖)]
    _ = c ^ 2 * (3 * ((∫ z in ball (0 : ℂ) 1, ‖deriv X z‖ ^ 2) + (∫ z in ball (0 : ℂ) 1, ‖deriv L z‖ ^ 2) +
          ∫ z in ball (0 : ℂ) 1, ‖deriv V z‖ ^ 2)) := by
        rw [integral_const_mul, integral_const_mul]
        congr 2
        rw [integral_add (μ := volume.restrict (ball (0 : ℂ) 1)) (f := fun z => ‖deriv X z‖ ^ 2 + ‖deriv L z‖ ^ 2)
          (g := fun z => ‖deriv V z‖ ^ 2) w822161 w616812,
          integral_add (μ := volume.restrict (ball (0 : ℂ) 1)) (f := fun z => ‖deriv X z‖ ^ 2)
          (g := fun z => ‖deriv L z‖ ^ 2) iX iL]
    _ ≤ c ^ 2 * (9 * T) := by
        have := hX.2.2
        have := hL.2.2
        have := hV.2.2
        have hs : ((∫ z in ball (0 : ℂ) 1, ‖deriv X z‖ ^ 2) + (∫ z in ball (0 : ℂ) 1, ‖deriv L z‖ ^ 2) +
            ∫ z in ball (0 : ℂ) 1, ‖deriv V z‖ ^ 2) * 3 ≤ 9 * T := by linarith
        have := sq_nonneg c
        nlinarith

theorem w723652 : w925543 := by
  intro hcone w003287 N n C T
  obtain ⟨ρ, hρ, E, hE⟩ := w003287 N n C (max T (N * T))
  obtain ⟨ε, hε, M₀, M₁, w140021, hM₁, w700477⟩ := w316091.w780660 C (E := E)
    fun y B L hB h1 h2 h3 h4 hd v w573381 => ((hE y B L hB h1 h2 h3 h4 hd).2 v w573381).1
  have w690640 : (0 : ℝ) < N * T ^ 2 + 1 := by positivity
  set r : ℝ := ρ / (2 * (N * T ^ 2 + 1)) with w125413
  have hr : 0 < r := by positivity
  set K : ℝ := M₁ * (1 + r * N * |T|) with w347109
  have hK : 0 ≤ K := by positivity
  refine ⟨r, hr, 4 * M₀ / r ^ 2 + 8 * M₀ / r ^ 3 + (4 * K / r ^ 2) ^ 2 * (9 * |T|) + (8 * K / r ^ 3) ^ 2 * (9 * |T|),
    fun X B L V hF w245832 hV0 htan => ?_⟩
  have w107972 := fun z (hz : z ∈ closedBall (0 : ℂ) 1) => w033609 hF hz
  have hT : 0 ≤ T := (norm_nonneg _).trans (hF.2.1.2.1 0 (mem_closedBall_self zero_le_one))
  have w553500 : |T| = T := abs_of_nonneg hT
  have w093696 := hF.2.1.1
  have w364312 := hF.2.2.2.1
  have w814983 := w245832.1
  have hcb : ∀ z ∈ closedBall (0 : ℂ) 1, ‖v812463 L V z‖ ≤ N * T * T := fun z hz =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a =>
      (w316091.w813733 (L z a) (V z)).trans (by
        gcongr
        · exact (norm_le_pi_norm (L z) a).trans (hF.2.2.2.2.1 z hz)
        · exact w245832.2.1 z hz)
  have w740289 : ∀ s ∈ closedBall (0 : ℂ) (2 * r), ∀ z ∈ closedBall (0 : ℂ) 1, ‖s • v812463 L V z‖ ≤ ρ := by
    intro s hs z hz
    rw [norm_smul]
    have hs' : ‖s‖ ≤ 2 * r := by simpa using hs
    have w492960 : 2 * r * (N * T * T) ≤ ρ := by
      rw [w125413, mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [hρ.le, sq_nonneg T]
    calc ‖s‖ * ‖v812463 L V z‖ ≤ 2 * r * (N * T * T) :=
          mul_le_mul hs' (hcb z hz) (norm_nonneg _) (by positivity)
      _ ≤ ρ := w492960
  have w167635 : ∀ s ∈ closedBall (0 : ℂ) (2 * r), ∀ z ∈ closedBall (0 : ℂ) 1,
      AnalyticAt ℂ E (X z, L z, s • v812463 L V z) ∧ ‖E (X z, L z, s • v812463 L V z)‖ ≤ M₀ ∧
        ‖fderiv ℂ E (X z, L z, s • v812463 L V z)‖ ≤ M₁ := by
    intro s hs z hz
    obtain ⟨h1, h2, h3, h4, h5, w911673⟩ := w107972 z hz
    exact w700477 _ _ _ _ h1 h2 h3 h4 h5 w911673 (w740289 s hs z hz) _ (by rw [dist_self]; exact hε.le)
  obtain ⟨W, R, w752705, w703229, hR⟩ := w089827.w030700 (F := fun s z => E (X z, L z, s • v812463 L V z)) hr
    (fun s hs z hz => w011151 (w093696 z hz) (w364312 z hz) (w814983 z hz) (w167635 s hs z hz).1)
    (fun s hs z hz => (w167635 s (closedBall_subset_closedBall (by linarith) hs) z hz).2.1)
  have w042761 := fun z (hz : z ∈ closedBall (0 : ℂ) 1) =>
    hE _ _ _ (w107972 z hz).1 (w107972 z hz).2.1 (w107972 z hz).2.2.1 (w107972 z hz).2.2.2.1 (w107972 z hz).2.2.2.2.1
      (w107972 z hz).2.2.2.2.2
  have w070735 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ U, C.v864413 (X z) U →
      U ∈ Submodule.span ℂ (Set.range (Fin.cons (X z) (B z) : Fin (n + 1) → v506607 N)) := fun z hz =>
    ((hcone N n C).2.2 (X z) (w107972 z hz).1.1).2.2.1 _ (w107972 z hz).1
  have hF0 : ∀ z ∈ closedBall (0 : ℂ) 1, E (X z, L z, (0 : ℂ) • v812463 L V z) = X z := fun z hz => by
    rw [zero_smul]; exact (w042761 z hz).1
  have w203289 : ∀ z ∈ closedBall (0 : ℂ) 1, deriv (fun s : ℂ => E (X z, L z, s • v812463 L V z)) 0 = V z :=
    fun z hz => w326590 C (w070735 z hz) (w107972 z hz).2.2.2.2.2 hρ (w042761 z hz).1 (w042761 z hz).2
      (htan z hz)
  have w197245 : ∀ z ∈ ball (0 : ℂ) 1, ∀ s ∈ closedBall (0 : ℂ) r,
      ‖deriv (fun w => E (X w, L w, s • v812463 L V w)) z‖ ≤
        K * (‖deriv X z‖ + ‖deriv L z‖ + ‖deriv V z‖) := by
    intro z hz s hs
    have hz' := ball_subset_closedBall hz
    have w344415 : s ∈ closedBall (0 : ℂ) (2 * r) := closedBall_subset_closedBall (by linarith) hs
    have hs' : ‖s‖ ≤ r := by simpa using hs
    have h1 := w538805 (E := E) (s := s) (w093696 z hz').differentiableAt (w364312 z hz').differentiableAt
      (w814983 z hz').differentiableAt (w167635 s w344415 z hz').1.differentiableAt
    have h2 := w291589 (w364312 z hz').differentiableAt (w814983 z hz').differentiableAt
    have w917961 : ‖L z‖ ≤ T := hF.2.2.2.2.1 z hz'
    have w050157 : ‖V z‖ ≤ T := w245832.2.1 z hz'
    have hx := norm_nonneg (deriv X z)
    have hl := norm_nonneg (deriv L z)
    have w573381 := norm_nonneg (deriv V z)
    have h3 : ‖deriv (v812463 L V) z‖ ≤ N * T * (‖deriv L z‖ + ‖deriv V z‖) := by
      refine h2.trans ?_
      have : ‖deriv L z‖ * ‖V z‖ + ‖L z‖ * ‖deriv V z‖ ≤ T * (‖deriv L z‖ + ‖deriv V z‖) := by nlinarith
      calc (N : ℝ) * (‖deriv L z‖ * ‖V z‖ + ‖L z‖ * ‖deriv V z‖) ≤ N * (T * (‖deriv L z‖ + ‖deriv V z‖)) := by
            gcongr
        _ = _ := by ring
    have h4 : ‖s‖ * ‖deriv (v812463 L V) z‖ ≤ r * N * T * (‖deriv L z‖ + ‖deriv V z‖) := by
      calc ‖s‖ * ‖deriv (v812463 L V) z‖ ≤ r * (N * T * (‖deriv L z‖ + ‖deriv V z‖)) :=
            mul_le_mul hs' h3 (norm_nonneg _) hr.le
        _ = _ := by ring
    have w358307 : 0 ≤ r * N * T := by positivity
    calc ‖deriv (fun w => E (X w, L w, s • v812463 L V w)) z‖
        ≤ ‖fderiv ℂ E (X z, L z, s • v812463 L V z)‖ *
          (‖deriv X z‖ + ‖deriv L z‖ + ‖s‖ * ‖deriv (v812463 L V) z‖) := h1
      _ ≤ M₁ * (‖deriv X z‖ + ‖deriv L z‖ + r * N * T * (‖deriv L z‖ + ‖deriv V z‖)) := by
          gcongr
          exact (w167635 s w344415 z hz').2.2
      _ ≤ K * (‖deriv X z‖ + ‖deriv L z‖ + ‖deriv V z‖) := by
          rw [w347109, w553500]
          calc M₁ * (‖deriv X z‖ + ‖deriv L z‖ + r * N * T * (‖deriv L z‖ + ‖deriv V z‖))
              ≤ M₁ * ((1 + r * N * T) * (‖deriv X z‖ + ‖deriv L z‖ + ‖deriv V z‖)) :=
                mul_le_mul_of_nonneg_left (by nlinarith) hM₁
            _ = M₁ * (1 + r * N * T) * (‖deriv X z‖ + ‖deriv L z‖ + ‖deriv V z‖) := by ring
  have w108647 : ∀ c : ℝ, 0 ≤ c → 0 ≤ c ^ 2 * (9 * |T|) := fun c _ => by positivity
  have w438011 : 0 ≤ 4 * M₀ / r ^ 2 := by positivity
  have w351098 : 0 ≤ 8 * M₀ / r ^ 3 := by positivity
  have w604278 := w108647 (4 * K / r ^ 2) (by positivity)
  have w052579 := w108647 (8 * K / r ^ 3) (by positivity)
  have hW' : 4 * M₀ / r ^ 2 ≤ 4 * M₀ / r ^ 2 + 8 * M₀ / r ^ 3 + (4 * K / r ^ 2) ^ 2 * (9 * |T|) +
      (8 * K / r ^ 3) ^ 2 * (9 * |T|) := by linarith
  have hR' : 8 * M₀ / r ^ 3 ≤ 4 * M₀ / r ^ 2 + 8 * M₀ / r ^ 3 + (4 * K / r ^ 2) ^ 2 * (9 * |T|) +
      (8 * K / r ^ 3) ^ 2 * (9 * |T|) := by linarith
  refine ⟨fun s z => E (X z, L z, s • v812463 L V z), fun t ht z hz => ⟨w011151 (w093696 z hz) (w364312 z hz) (w814983 z hz)
      (w167635 t (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall ht)) z hz).1, ?_⟩,
    W, R, ⟨w752705, fun z hz => (w703229 z hz).trans hW', ?_⟩, fun t ht => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, w911673⟩ := w107972 z hz
    exact ((hE _ _ _ h1 h2 h3 h4 h5 w911673).2 _ (by
      simpa using w740289 t (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall ht)) z hz)).2.1
  · have := w030675 (f := W) (c := 4 * K / r ^ 2) hF.2.1 hF.2.2.2 w245832 fun z hz => by
      have := (hR 0 (mem_ball_self hr)).2.2 z hz _ (w197245 z hz)
      calc ‖deriv W z‖ ≤ 4 * (K * (‖deriv X z‖ + ‖deriv L z‖ + ‖deriv V z‖)) / r ^ 2 := this.1
        _ = _ := by ring
    rw [← w553500] at this
    linarith
  obtain ⟨w533920, w184270, w528665⟩ := hR t ht
  refine ⟨⟨w533920, fun z hz => (w184270 z hz).1.trans hR', ?_⟩, fun z hz => ?_, ?_, ?_⟩
  · have := w030675 (f := R t) (c := 8 * K / r ^ 3) hF.2.1 hF.2.2.2 w245832 fun z hz => by
      have := w528665 z hz _ (w197245 z hz)
      calc ‖deriv (R t) z‖ ≤ 8 * (K * (‖deriv X z‖ + ‖deriv L z‖ + ‖deriv V z‖)) / r ^ 3 := this.2
        _ = _ := by ring
    rw [← w553500] at this
    linarith
  · have := (w184270 z hz).2
    rw [hF0 z hz, w203289 z hz] at this
    exact this
  · have h0 : v812463 L V 0 = 0 := by
      funext a
      simp [v812463, hV0]
    simp only [h0, smul_zero]
    exact (w042761 0 (mem_closedBall_self zero_le_one)).1
  · have h0 := mem_closedBall_self (zero_le_one : (0 : ℝ) ≤ 1) (x := (0 : ℂ))
    have hnhds : closedBall (0 : ℂ) 1 ∈ 𝓝 0 := closedBall_mem_nhds 0 one_pos
    exact w156450 C (w093696 0 h0) (w364312 0 h0) (w814983 0 h0) hV0
      (Filter.mem_of_superset hnhds fun z hz => htan z hz)
      (Filter.mem_of_superset hnhds fun z hz => (w042761 z hz).1) (w070735 0 h0) (w107972 0 h0).2.2.2.2.2 hρ
      (w042761 0 h0).1 (w042761 0 h0).2 t

end w439130.w772194
