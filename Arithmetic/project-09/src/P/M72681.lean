import P.M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexConjugate

namespace w439130.w772194.v943182

variable {n : ℕ}

private lemma w266703 {Ω : Set (v506607 n)} {F : v506607 n → ℂ} {k : ℕ∞ω}
    (hF : ∀ y ∈ Ω, ContDiffAt ℝ k F y) (hs : tsupport F ⊆ Ω) : ContDiff ℝ k F := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ Ω
  · exact hF y hy
  · have h0 : F =ᶠ[𝓝 y] 0 := (notMem_tsupport_iff_eventuallyEq).1 (fun h => hy (hs h))
    exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq h0

private lemma w799615 {Ω : Set (v506607 n)} (w976298 : IsOpen Ω) {F G : v506607 n → ℂ}
    (hF : ContinuousOn F Ω) (hG : Continuous G) (hs : tsupport G ⊆ Ω) :
    Continuous fun y => F y * G y := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ Ω
  · exact ((hF.continuousAt (w976298.mem_nhds hy)).mul hG.continuousAt)
  · have h0 : G =ᶠ[𝓝 y] 0 := (notMem_tsupport_iff_eventuallyEq).1 (fun h => hy (hs h))
    have : (fun y => F y * G y) =ᶠ[𝓝 y] fun _ => 0 := h0.mono fun z hz => by simp [hz]
    exact (continuousAt_const).congr this.symm

theorem w983162 {Ω : Set (v506607 n)} (w976298 : IsOpen Ω) {u θ : v506607 n → ℂ} (hu : ContDiffOn ℝ ∞ u Ω)
    (hθ : w553128 Ω θ) : w553128 Ω fun y => u y * θ y := by
  obtain ⟨h1, h2, h3⟩ := hθ
  have hs : tsupport (fun y => u y * θ y) ⊆ Ω :=
    (tsupport_mul_subset_right (f := u) (g := θ)).trans h3
  refine ⟨w266703 (fun y hy => ?_) hs, h2.mul_left, hs⟩
  exact (hu.contDiffAt (w976298.mem_nhds hy)).mul h1.contDiffAt

theorem w095347 {Ω : Set (v506607 n)} {θ : v506607 n → ℂ} (hθ : w553128 Ω θ) :
    w553128 Ω fun y => conj (θ y) := by
  obtain ⟨h1, h2, h3⟩ := hθ
  refine ⟨conjCLE.contDiff.comp h1, h2.comp_left (map_zero _), ?_⟩
  exact (tsupport_comp_subset (map_zero (starRingEnd ℂ)) θ).trans h3

theorem w593499 {θ : v506607 n → ℂ} {y : v506607 n} (hθ : DifferentiableAt ℝ θ y) (v : v506607 n) :
    v809484 (fun z => conj (θ z)) y v = conj (w117638 θ y v) := by
  have h : HasFDerivAt (fun z => conj (θ z)) (conjCLE.toContinuousLinearMap.comp (fderiv ℝ θ y)) y :=
    conjCLE.toContinuousLinearMap.hasFDerivAt.comp y hθ.hasFDerivAt
  simp only [v809484, w117638, h.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    conjCLE_apply, map_div₀, map_add, map_mul, conj_I, map_ofNat]
  ring

private lemma w459905 {Ω : Set (v506607 n)} (w976298 : IsOpen Ω) {g θ : v506607 n → ℂ}
    (hg : ContDiffOn ℝ 1 g Ω) (hθ : w553128 Ω θ) (w : v506607 n) :
    Integrable (fun y => g y * fderiv ℝ θ y w) ∧ Integrable (fun y => fderiv ℝ g y w * θ y) ∧
    ∫ y, g y * fderiv ℝ θ y w = -∫ y, fderiv ℝ g y w * θ y := by
  obtain ⟨h1, h2, h3⟩ := hθ
  have w783857 : ContinuousOn g Ω := hg.continuousOn
  have w375690 : ContinuousOn (fun y => fderiv ℝ g y w) Ω :=
    ((hg.continuousOn_fderiv_of_isOpen w976298 le_rfl).clm_apply continuousOn_const)
  have w663229 : Continuous fun y => fderiv ℝ θ y w :=
    (h1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hs1 : tsupport (fun y => fderiv ℝ θ y w) ⊆ Ω := (tsupport_fderiv_apply_subset ℝ w).trans h3
  have w674330 : Integrable (fun y => g y * fderiv ℝ θ y w) :=
    (w799615 w976298 w783857 w663229 hs1).integrable_of_hasCompactSupport
      ((h2.fderiv_apply (𝕜 := ℝ) w).mul_left)
  have w399631 : Integrable (fun y => fderiv ℝ g y w * θ y) :=
    (w799615 w976298 w375690 h1.continuous h3).integrable_of_hasCompactSupport h2.mul_left
  have w514551 : Integrable (fun y => g y * θ y) :=
    (w799615 w976298 w783857 h1.continuous h3).integrable_of_hasCompactSupport h2.mul_left
  refine ⟨w674330, w399631, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable w399631 w674330 w514551 ?_ ?_⟩
  · intro x hx
    exact (hg.differentiableOn one_ne_zero).differentiableAt (w976298.mem_nhds (h3 hx))
  · intro x _
    exact h1.differentiable (by simp) x

theorem w728462 {Ω : Set (v506607 n)} (w976298 : IsOpen Ω) {g θ : v506607 n → ℂ}
    (hg : ContDiffOn ℝ 1 g Ω) (hθ : w553128 Ω θ) (v : v506607 n) :
    ∫ y, g y * w117638 θ y v = -∫ y, w117638 g y v * θ y := by
  obtain ⟨a1, a2, a3⟩ := w459905 w976298 hg hθ v
  obtain ⟨w747348, w583709, w462446⟩ := w459905 w976298 hg hθ (I • v)
  have e1 : (fun y => g y * w117638 θ y v) =
      fun y => (1 / 2 : ℂ) * (g y * fderiv ℝ θ y v) + (I / 2) * (g y * fderiv ℝ θ y (I • v)) := by
    funext y; simp only [w117638]; ring
  have e2 : (fun y => w117638 g y v * θ y) =
      fun y => (1 / 2 : ℂ) * (fderiv ℝ g y v * θ y) + (I / 2) * (fderiv ℝ g y (I • v) * θ y) := by
    funext y; simp only [w117638]; ring
  rw [e1, e2, integral_add (a1.const_mul _) (w747348.const_mul _), integral_add (a2.const_mul _)
    (w583709.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    a3, w462446]
  ring

theorem w704808 {Ω : Set (v506607 n)} (w976298 : IsOpen Ω) {g θ : v506607 n → ℂ}
    (hg : ContDiffOn ℝ 1 g Ω) (hθ : w553128 Ω θ) (v : v506607 n) :
    ∫ y, g y * v809484 θ y v = -∫ y, v809484 g y v * θ y := by
  obtain ⟨a1, a2, a3⟩ := w459905 w976298 hg hθ v
  obtain ⟨w747348, w583709, w462446⟩ := w459905 w976298 hg hθ (I • v)
  have e1 : (fun y => g y * v809484 θ y v) =
      fun y => (1 / 2 : ℂ) * (g y * fderiv ℝ θ y v) + (-I / 2) * (g y * fderiv ℝ θ y (I • v)) := by
    funext y; simp only [v809484]; ring
  have e2 : (fun y => v809484 g y v * θ y) =
      fun y => (1 / 2 : ℂ) * (fderiv ℝ g y v * θ y) + (-I / 2) * (fderiv ℝ g y (I • v) * θ y) := by
    funext y; simp only [v809484]; ring
  rw [e1, e2, integral_add (a1.const_mul _) (w747348.const_mul _), integral_add (a2.const_mul _)
    (w583709.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    a3, w462446]
  ring

private lemma w380525 {Ω : Set (v506607 n)} (w976298 : IsOpen Ω) {g : v506607 n → ℂ}
    (hg : ContDiffOn ℝ ∞ g Ω) (v : v506607 n) : ContDiffOn ℝ ∞ (fun y => w117638 g y v) Ω := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ g) Ω := hg.fderiv_of_isOpen w976298 (by simp)
  have h1 := hd.clm_apply (contDiffOn_const (c := v))
  have h2 := hd.clm_apply (contDiffOn_const (c := I • v))
  simp only [w117638]
  exact ((h1.add (contDiffOn_const.mul h2)).div_const _)

private lemma w907738 {Ω : Set (v506607 n)} (w976298 : IsOpen Ω) {g : v506607 n → ℂ}
    (hg : ContDiffOn ℝ ∞ g Ω) {y : v506607 n} (hy : y ∈ Ω) (a c : v506607 n) :
    w117638 (fun z => w117638 g z c) y a = w117638 (fun z => w117638 g z a) y c := by
  have hgy : ContDiffAt ℝ ∞ g y := hg.contDiffAt (w976298.mem_nhds hy)
  have hsymm := hgy.isSymmSndFDerivAt (by simp)
  have w223204 : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hgy.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have key : ∀ u w : v506607 n, fderiv ℝ (fun z => fderiv ℝ g z u) y w = fderiv ℝ (fderiv ℝ g) y w u := by
    intro u w
    rw [fderiv_clm_apply w223204 (differentiableAt_const u)]
    simp
  have hdu : ∀ u : v506607 n, DifferentiableAt ℝ (fun z => fderiv ℝ g z u) y :=
    fun u => w223204.clm_apply (differentiableAt_const u)
  have hf : ∀ u w : v506607 n,
      fderiv ℝ (fun z => (fderiv ℝ g z u + I * fderiv ℝ g z (I • u)) / 2) y w =
        (fderiv ℝ (fderiv ℝ g) y w u + I * fderiv ℝ (fderiv ℝ g) y w (I • u)) / 2 := by
    intro u w
    have h := ((hdu u).hasFDerivAt.add ((hdu (I • u)).hasFDerivAt.const_mul I)).const_mul (1 / 2 : ℂ)
    have e : (fun z => (fderiv ℝ g z u + I * fderiv ℝ g z (I • u)) / 2) = fun z =>
        (1 / 2 : ℂ) * (((fun z => fderiv ℝ g z u) + fun z => I * fderiv ℝ g z (I • u)) z) := by
      funext z; simp only [Pi.add_apply]; ring
    rw [e, h.fderiv]
    simp [key]
    ring
  simp only [w117638]
  rw [hf c a, hf c (I • a), hf a c, hf a (I • c), hsymm a c, hsymm a (I • c), hsymm (I • a) c,
    hsymm (I • a) (I • c)]
  ring

theorem w660029 {Ω : Set (v506607 n)} (w976298 : IsOpen Ω) {g θ : v506607 n → ℂ}
    (hg : ContDiffOn ℝ ∞ g Ω) (hθ : w553128 Ω θ) (j k : Fin n) :
    ∫ y, (w117638 g y (w984732 k) * w117638 θ y (w984732 j) - w117638 g y (w984732 j) * w117638 θ y (w984732 k)) = 0 := by
  have hk := w380525 w976298 hg (w984732 k)
  have hj := w380525 w976298 hg (w984732 j)
  have w674330 : Integrable (fun y => w117638 g y (w984732 k) * w117638 θ y (w984732 j)) := by
    obtain ⟨a1, -, -⟩ := w459905 w976298 (hk.of_le (by simp)) hθ (w984732 j)
    obtain ⟨w747348, -, -⟩ := w459905 w976298 (hk.of_le (by simp)) hθ (I • w984732 j)
    have : (fun y => w117638 g y (w984732 k) * w117638 θ y (w984732 j)) = fun y =>
        (1 / 2 : ℂ) * (w117638 g y (w984732 k) * fderiv ℝ θ y (w984732 j)) +
          (I / 2) * (w117638 g y (w984732 k) * fderiv ℝ θ y (I • w984732 j)) := by
      funext y; simp only [w117638]; ring
    rw [this]; exact (a1.const_mul _).add (w747348.const_mul _)
  have w399631 : Integrable (fun y => w117638 g y (w984732 j) * w117638 θ y (w984732 k)) := by
    obtain ⟨a1, -, -⟩ := w459905 w976298 (hj.of_le (by simp)) hθ (w984732 k)
    obtain ⟨w747348, -, -⟩ := w459905 w976298 (hj.of_le (by simp)) hθ (I • w984732 k)
    have : (fun y => w117638 g y (w984732 j) * w117638 θ y (w984732 k)) = fun y =>
        (1 / 2 : ℂ) * (w117638 g y (w984732 j) * fderiv ℝ θ y (w984732 k)) +
          (I / 2) * (w117638 g y (w984732 j) * fderiv ℝ θ y (I • w984732 k)) := by
      funext y; simp only [w117638]; ring
    rw [this]; exact (a1.const_mul _).add (w747348.const_mul _)
  rw [integral_sub w674330 w399631, w728462 w976298 (hk.of_le (by simp)) hθ,
    w728462 w976298 (hj.of_le (by simp)) hθ]
  have : (fun y => w117638 (fun z => w117638 g z (w984732 k)) y (w984732 j) * θ y) =
      fun y => w117638 (fun z => w117638 g z (w984732 j)) y (w984732 k) * θ y := by
    funext y
    by_cases hy : y ∈ Ω
    · rw [w907738 w976298 hg hy]
    · have : θ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hθ.2.2 h))
      simp [this]
  rw [this]; ring

end w439130.w772194.v943182
