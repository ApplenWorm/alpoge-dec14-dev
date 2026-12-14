import P.M40020

noncomputable section

open Set Filter Topology

namespace w439130.w705092.Order

variable {X Z G T : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T]

private def w538471 (c : T → T → ℝ) (t₀ b : T) (i j : G) : ℝ := w938861 c b (i • t₀) (j • t₀)

private lemma w040794 {c : T → T → ℝ} (hc : w604492 c) (t₀ b : T) (i j : G) :
    |w538471 c t₀ b i j| ≤ 1 :=
  (hc.bound _ _ _).trans (by norm_num)

private lemma w282151 {c : T → T → ℝ} (hc : w604492 c) (t₀ b : T) (i j : G) :
    w538471 c t₀ b i j = -w538471 c t₀ b j i := by
  simp only [w538471, w938861]
  rw [hc.anti b (i • t₀), hc.anti (i • t₀) (j • t₀), hc.anti (j • t₀) b]
  ring

private lemma w326335 {c : T → T → ℝ} (hc : w604492 c) (t₀ b : T) :
    w595562 (w538471 (G := G) c t₀ b) := by
  intro k x v w573381
  have w795422 : ∑ i, (v i).re = 0 := by rw [← Complex.re_sum, w573381, Complex.zero_re]
  have w588651 : ∑ i, (v i).im = 0 := by rw [← Complex.im_sum, w573381, Complex.zero_im]
  have e1 : ∑ i, ∑ j, c b (x i • t₀) * (v i).re * (v j).im = 0 := by
    simp [← Finset.mul_sum, w588651]
  have e2 : ∑ i, ∑ j, c (x j • t₀) b * (v i).re * (v j).im = 0 := by
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, ← Finset.mul_sum, w795422]
  have key : ∑ i, ∑ j, w538471 c t₀ b (x i) (x j) * (v i).re * (v j).im =
      ∑ i, ∑ j, c (x i • t₀) (x j • t₀) * (v i).re * (v j).im := by
    simp only [w538471, w938861, add_mul, Finset.sum_add_distrib, e1, e2, zero_add, add_zero]
  rw [key]
  exact hc.w787435 k (fun i => x i • t₀) v w573381

private lemma w527276 {c : T → T → ℝ} (hc : w604492 c) (t₀ b b' : T) (i j : G) :
    w538471 c t₀ b i j + (c (j • t₀) b' - c (j • t₀) b) - (c (i • t₀) b' - c (i • t₀) b) =
      w538471 c t₀ b' i j := by
  simp only [w538471, w938861]
  rw [hc.anti b (i • t₀), hc.anti b' (i • t₀)]
  ring

private lemma w311969 {c : T → T → ℝ} (w239453 : ∀ (g : G) s t, c (g • s) (g • t) = c s t)
    (t₀ b : T) (g i j : G) : w538471 c t₀ b (g * i) (g * j) = w538471 c t₀ (g⁻¹ • b) i j := by
  have h1 := w239453 g (g⁻¹ • b) (i • t₀)
  have h2 := w239453 g (j • t₀) (g⁻¹ • b)
  rw [smul_inv_smul] at h1 h2
  simp only [w538471, w938861, mul_smul, h1, h2, w239453]

private lemma w339645 {f f' : ℂ → ℝ} {t : ℂ} (h : f =ᶠ[𝓝 t] f') : w183201 f t = w183201 f' t := by
  simp only [w183201, h.fderiv.fderiv_eq]

private lemma w387767 {a a' : ℂ → ℂ →L[ℝ] ℝ} {t : ℂ} (h : a =ᶠ[𝓝 t] a') :
    w846926 a t = w846926 a' t := by
  simp only [w846926, h.fderiv_eq]

section Data
variable {C : w166840 X 1} {π : Z → X} {c : T → T → ℝ} {s : Z → ℂ} {L : X → ℝ}

private lemma w790935 (hL : w624356) (hD : w736986 G C π c s L) {O : Set ℂ} {τ : ℂ → Z}
    (hτ : w359631 (C.pull π) O τ) :
    w505523 O (fun (g : G) t => s (g⁻¹ • τ t)) ∧ (∀ t ∈ O, ∃ g : G, s (g⁻¹ • τ t) ≠ 0) ∧
      ∀ t ∈ O, v333875 π s (π (τ t)) = w603343 (fun (g : G) t => s (g⁻¹ • τ t)) t := by
  obtain ⟨-, -, -, -, h⟩ := hL X Z G C π hD.w946033 hD.principal
  obtain ⟨-, -, -, w887369⟩ := h O τ hτ
  obtain ⟨hF, hsum⟩ := w887369 s L hD.w060921 hD.cont
  refine ⟨hF, fun t ht => ?_, hsum⟩
  obtain ⟨w976298, hp⟩ := hτ.2.2 t ht
  obtain ⟨z, hz, hs⟩ := hD.alive (v749107 t) (π (τ t)) ⟨w976298, hp⟩
  obtain ⟨g, hg, -⟩ := hD.principal.trans (τ t) z w976298 hz
  exact ⟨g⁻¹, by rwa [inv_inv, hg]⟩

omit [TopologicalSpace X] in
private lemma w533664 {O : Set ℂ} {τ : ℂ → Z} (hτ : w359631 (C.pull π) O τ) {t : ℂ} (ht : t ∈ O) :
    C.p (π (τ t)) 0 = t :=
  congrFun (hτ.2.2 t ht).2 0

variable {t₀ : T} {u : Z → T → ℝ}

private lemma w492841 (hL : w624356) (hC : w632617) (hD : w736986 G C π c s L)
    (hU : w862952 G C π c s t₀ u) (z : Z) (b b' : T) (m : ℝ) (hz : π z ∈ C.Ω)
    (hm : ∀ t, c t b' = c t b + m) : u z b' = u z b + m := by
  obtain ⟨-, -, -, hex, -⟩ := hL X Z G C π hD.w946033 hD.principal
  obtain ⟨O, τ, hτ, hO, w445545⟩ := hex z hz
  generalize C.p (π z) 0 = t at hO w445545
  subst w445545
  obtain ⟨hF, w713276, w446516⟩ := w790935 hL hD hτ
  have h1 := ((hC G O _ hF w713276).2.1 t hO).tsum_eq
  have hp : ∀ g : G, ‖s (g⁻¹ • τ t)‖ ^ 2 / v333875 π s (π (τ t)) =
      w987722 (fun (g : G) t => s (g⁻¹ • τ t)) t g := by
    intro g
    rw [w446516 t hO]
    rfl
  have hsub := hU.sub (τ t) b b' hz
  simp only [hm, add_sub_cancel_left, hp, tsum_mul_left, h1, mul_one] at hsub
  linarith

private def w694909 (c : T → T → ℝ) (s : Z → ℂ) (t₀ : T) (u : Z → T → ℝ) (τ : ℂ → Z) (b : T)
    (t : ℂ) : ℂ →L[ℝ] ℝ :=
  v124797 (w538471 (G := G) c t₀ b) (w987722 fun (g : G) t => s (g⁻¹ • τ t)) t -
    fderiv ℝ (fun w => u (τ w) b) t

private lemma w253707 (hL : w624356) (hC : w632617) (hD : w736986 G C π c s L)
    (hU : w862952 G C π c s t₀ u) {O : Set ℂ} {τ : ℂ → Z} (hτ : w359631 (C.pull π) O τ) {t : ℂ}
    (ht : t ∈ O) (b b' : T) : w694909 (G := G) c s t₀ u τ b' t = w694909 (G := G) c s t₀ u τ b t := by
  obtain ⟨hF, w713276, w446516⟩ := w790935 hL hD hτ
  set κ : G → ℝ := fun g => c (g • t₀) b' - c (g • t₀) b
  have hκ : ∀ g, |κ g| ≤ 1 / 2 + |c b' b| := by
    intro g
    have h1 := hD.w292255.bound (g • t₀) b' b
    have h2 : κ g = w938861 c (g • t₀) b' b - c b' b := by
      simp only [κ, w938861]
      rw [hD.w292255.anti b (g • t₀)]
      ring
    rw [h2]
    exact (abs_sub _ _).trans (by linarith)
  obtain ⟨-, -, -, hconn⟩ := hC G O _ hF w713276
  have hg := ((hconn _ (w040794 hD.w292255 t₀ b)).2 t ht).2.1 κ _ hκ
  have w472461 : (fun i j => w538471 c t₀ b i j + κ j - κ i) = w538471 c t₀ b' := by
    funext i j
    exact w527276 hD.w292255 t₀ b b' i j
  rw [w472461] at hg
  have w850081 : v463997 κ (w987722 fun (g : G) t => s (g⁻¹ • τ t)) =ᶠ[𝓝 t] fun w => u (τ w) b' - u (τ w) b := by
    filter_upwards [hτ.1.mem_nhds ht] with w hw
    rw [hU.sub (τ w) b b' (hτ.2.2 w hw).1, w446516 w hw]
    rfl
  have hdu : ∀ b, DifferentiableAt ℝ (fun w => u (τ w) b) t := fun b =>
    ((hU.smooth O τ b hτ).differentiableOn (by norm_num)).differentiableAt (hτ.1.mem_nhds ht)
  simp only [w694909]
  rw [hg, w850081.fderiv_eq, fderiv_fun_sub (hdu b') (hdu b)]
  abel

private lemma w695139 (hD : w736986 G C π c s L) (hU : w862952 G C π c s t₀ u) {O : Set ℂ}
    {τ τ' : ℂ → Z} (hτ : w359631 (C.pull π) O τ) {g : G} {t : ℂ} (ht : t ∈ O)
    (h : ∀ᶠ w in 𝓝 t, τ' w = g • τ w) (b : T) :
    w694909 (G := G) c s t₀ u τ' b t = w694909 (G := G) c s t₀ u τ (g⁻¹ • b) t := by
  have hf : ∀ w, τ' w = g • τ w → ∀ k : G, s (k⁻¹ • τ' w) = s ((g⁻¹ * k)⁻¹ • τ w) := by
    intro w hw k
    rw [hw, mul_inv_rev, inv_inv, mul_smul]
  have hp : ∀ w, τ' w = g • τ w → ∀ k : G, w987722 (fun (k : G) t => s (k⁻¹ • τ' t)) w k =
      w987722 (fun (k : G) t => s (k⁻¹ • τ t)) w (g⁻¹ * k) := by
    intro w hw k
    simp only [w987722, w603343, hf w hw]
    congr 1
    exact (Equiv.mulLeft g⁻¹).tsum_eq (fun k => ‖s (k⁻¹ • τ w)‖ ^ 2)
  have hconn : v124797 (w538471 c t₀ b) (w987722 fun (k : G) t => s (k⁻¹ • τ' t)) t =
      v124797 (w538471 c t₀ (g⁻¹ • b)) (w987722 fun (k : G) t => s (k⁻¹ • τ t)) t := by
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [h] with w hw
    simp only [hp t h.self_of_nhds, hp w hw]
    rw [← (Equiv.mulLeft g).tsum_eq]
    refine tsum_congr fun i => ?_
    rw [← (Equiv.mulLeft g).tsum_eq]
    refine tsum_congr fun j => ?_
    simp [w311969 hD.w475532]
  have hu : (fun w => u (τ' w) b) =ᶠ[𝓝 t] fun w => u (τ w) (g⁻¹ • b) := by
    filter_upwards [h, hτ.1.mem_nhds ht] with w hw w322930
    have := hU.inv g (τ w) (g⁻¹ • b) (hτ.2.2 w w322930).1
    rwa [smul_inv_smul, ← hw] at this
  simp only [w694909, hconn, hu.fderiv_eq]

end Data

theorem w259981 : w858939 := by
  intro hL hC X Z G T _ _ _ _ _ C π c s L t₀ u hD hU
  classical
  let w : X → ℝ := fun x => Real.log (v333875 π s x)
  let w470615 : X → (ℂ → Z) → Prop := fun x τ =>
    ∃ O, w359631 (C.pull π) O τ ∧ C.p x 0 ∈ O ∧ π (τ (C.p x 0)) = x
  let μ : X → ℝ := fun x =>
    if h : ∃ τ, w470615 x τ then w183201 (fun t => w (π (h.choose t))) (C.p x 0) else 0
  let a : X → ℂ →L[ℝ] ℝ := fun x =>
    if h : ∃ τ, w470615 x τ then w694909 (G := G) c s t₀ u h.choose t₀ (C.p x 0) else 0
  have key : ∀ O τ, w359631 (C.pull π) O τ → ∀ t ∈ O,
      μ (π (τ t)) = w183201 (fun t => w (π (τ t))) t ∧ a (π (τ t)) = w694909 (G := G) c s t₀ u τ t₀ t := by
    intro O τ hτ t ht
    have hx := w533664 hτ ht
    have h : ∃ τ', w470615 (π (τ t)) τ' := ⟨τ, O, hτ, by rw [hx]; exact ht, by rw [hx]⟩
    obtain ⟨O', hτ', ht', hπ⟩ := h.choose_spec
    rw [hx] at ht' hπ
    obtain ⟨-, -, -, -, w119278⟩ := hL X Z G C π hD.w946033 hD.principal
    obtain ⟨g, hg⟩ := ((w119278 O' _ hτ').2.2.1 O τ t hτ ht' ht hπ.symm)
    refine ⟨?_, ?_⟩
    · simp only [μ, h, ↓reduceDIte, hx]
      refine w339645 ?_
      filter_upwards [hg] with v w573381
      rw [w573381, hD.principal.inv]
    · simp only [a, h, ↓reduceDIte, hx]
      rw [w695139 hD hU hτ' ht' hg, w253707 hL hC hD hU hτ' ht' t₀ (g⁻¹ • t₀)]
  refine ⟨μ, a, hU.inv, fun z b b' m hz hm => w492841 hL hC hD hU z b b' m hz hm,
    fun O τ hτ => ?_⟩
  obtain ⟨hF, w713276, w446516⟩ := w790935 hL hD hτ
  obtain ⟨w463900, -, -, hconn⟩ := hC G O _ hF w713276
  set p := w987722 fun (g : G) t => s (g⁻¹ • τ t)
  have hw : EqOn (fun t => w (π (τ t))) (fun t => Real.log (w603343 (fun (g : G) t => s (g⁻¹ • τ t)) t)) O :=
    fun t ht => by simp only [w, w446516 t ht]
  have hu : ∀ b, ContDiffOn ℝ 2 (fun t => u (τ t) b) O := fun b => hU.smooth O τ b hτ
  have hc0 := hconn _ (w040794 hD.w292255 t₀ t₀)
  have w365541 : ContDiffOn ℝ 1 (w694909 (G := G) c s t₀ u τ t₀) O :=
    hc0.1.sub ((hu t₀).fderiv_of_isOpen hτ.1 (by norm_num))
  refine ⟨w463900.congr hw, w365541.congr fun t ht => (key O τ hτ t ht).2,
    fun b => (hu b).of_le (by norm_num), fun t ht => ⟨(key O τ hτ t ht).1, ?_, fun b => ?_⟩⟩
  · have w915532 : w183201 (fun t => w (π (τ t))) t = w183201 (fun t => Real.log (w603343 (fun (g : G) t => s (g⁻¹ • τ t)) t)) t :=
      w339645 (hw.eventuallyEq_of_mem (hτ.1.mem_nhds ht))
    have ha : w846926 (fun t => a (π (τ t))) t = w846926 (w694909 (G := G) c s t₀ u τ t₀) t :=
      w387767 (Filter.eventuallyEq_of_mem (hτ.1.mem_nhds ht) fun v w573381 => (key O τ hτ v w573381).2)
    have hA : DifferentiableAt ℝ (v124797 (w538471 (G := G) c t₀ t₀) p) t :=
      (hc0.1.differentiableOn one_ne_zero).differentiableAt (hτ.1.mem_nhds ht)
    have hB : DifferentiableAt ℝ (fderiv ℝ fun w => u (τ w) t₀) t :=
      (((hu t₀).fderiv_of_isOpen hτ.1 (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn
        one_ne_zero).differentiableAt (hτ.1.mem_nhds ht)
    have hsymm := ((hu t₀).contDiffAt (hτ.1.mem_nhds ht)).isSymmSndFDerivAt
      (by simp [minSmoothness_of_isRCLikeNormedField])
    have w710622 : w846926 (w694909 (G := G) c s t₀ u τ t₀) t = w846926 (v124797 (w538471 (G := G) c t₀ t₀) p) t := by
      have : w694909 (G := G) c s t₀ u τ t₀ = fun v => v124797 (w538471 (G := G) c t₀ t₀) p v -
          fderiv ℝ (fun w => u (τ w) t₀) v := rfl
      rw [this, w846926, fderiv_fun_sub hA hB]
      simp only [sub_apply, w846926, hsymm 1 Complex.I]
      ring
    rw [(key O τ hτ t ht).1, ha, w710622, w915532]
    exact ((hc0.2 t ht).2.2 (w282151 hD.w292255 t₀ t₀) (w326335 hD.w292255 t₀ t₀))
  · rw [(key O τ hτ t ht).1, (key O τ hτ t ht).2, ← w253707 hL hC hD hU hτ ht t₀ b,
      w339645 (hw.eventuallyEq_of_mem (hτ.1.mem_nhds ht))]
    have := ((hconn _ (w040794 hD.w292255 t₀ b)).2 t ht).1
    simpa [w694909] using this

end w439130.w705092.Order
