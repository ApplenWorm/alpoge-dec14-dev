module
public import P.M03684
public import P.M48946
public import P.M58280

@[expose] public section

namespace w387988

open UpperHalfPlane Matrix Real Function.Periodic Filter Topology
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : w708722 p}
  {F : w892617 p → w892617 p → ℍ → ℂ} {ψ : w892617 p}

private theorem w435115 : MDiff w949631 :=
  (ModularForm.E₄.holo'.pow 3).div CuspForm.discriminant.holo' ModularForm.discriminant_ne_zero

private theorem w132570 (a : ℂ) : ∃ τ : ℍ, w949631 τ ≠ a := by
  obtain ⟨δ, hδ, hj⟩ := w535748
  set x : ℝ := min δ (1 / 2) with hx
  have hx0 : 0 < x := lt_min hδ (by norm_num)
  have hx1 : x < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨τ₁, h₁⟩ := w107981 one_pos hx0 hx1
  obtain ⟨τ₂, h₂⟩ := w107981 one_pos (half_pos hx0) (by linarith)
  have w713276 : w949631 τ₁ ≠ w949631 τ₂ := by
    refine hj τ₁ τ₂ ?_ ?_ ?_
    · rw [h₁, Complex.norm_real, Real.norm_of_nonneg hx0.le]
      exact min_le_left _ _
    · rw [h₂, Complex.norm_real, Real.norm_of_nonneg (half_pos hx0).le]
      linarith [min_le_left δ (1 / 2)]
    · rw [h₁, h₂]
      intro h
      have := Complex.ofReal_injective h
      linarith
  by_cases h : w949631 τ₁ = a
  · exact ⟨τ₂, fun h' => w713276 (h.trans h'.symm)⟩
  · exact ⟨τ₁, h⟩

private theorem w729093 {a : ℝ} (ha : 0 < a) (b : ℝ) :
    MDiff fun τ : ℍ => ModularForm.discriminant (ofComplex ((a : ℂ) * τ + b)) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hΔ := UpperHalfPlane.mdifferentiable_iff.mp CuspForm.discriminant.holo'
  have hmaps : Set.MapsTo (fun z : ℂ => (a : ℂ) * z + b) {z | 0 < z.im} {z | 0 < z.im} := by
    intro z hz
    simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero] at hz ⊢
    positivity
  refine (hΔ.comp (by fun_prop : Differentiable ℂ fun z : ℂ => (a : ℂ) * z + b).differentiableOn
    hmaps).congr fun z hz => ?_
  rw [Function.comp_apply, ofComplex_apply_of_im_pos (show 0 < z.im from hz)]
  rfl

private theorem w537057 (k : Fin 2) (ψ : w892617 p) : MDiff (w510283 k ψ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  by_cases h : ψ 1 0 = 0
  · have e : w510283 k ψ = fun τ : ℍ =>
        ModularForm.discriminant (ofComplex (((p : ℝ) : ℂ) * τ + ((0 : ℝ) : ℂ))) := by
      funext τ
      simp [w510283, h]
    rw [e]
    exact w729093 hp 0
  · set n : ℕ := (if k = 0 then ψ 1 1 / ψ 1 0 else -ψ 0 0 / ψ 1 0).val with hn
    have e : w510283 k ψ = fun τ : ℍ =>
        ModularForm.discriminant (ofComplex (((1 / p : ℝ) : ℂ) * τ + ((n / p : ℝ) : ℂ))) := by
      funext τ
      simp only [w510283, h, ite_false, hn]
      congr 2
      push_cast
      ring
    rw [e]
    exact w729093 (by positivity) _

private noncomputable def w201181 (c : w708722 p) (ψ : w892617 p) (m₀ N₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  (p : ℂ) ^ (if ψ 1 0 = 0 then 12 * N₀ else 0) * w177813 c ψ m₀ τ₁ τ₂ ^ 24 *
    (w510283 0 ψ τ₁ * w510283 1 ψ τ₂ /
      (ModularForm.discriminant τ₁ * ModularForm.discriminant τ₂)) ^ N₀

private theorem w981659 (τ₁ τ₂ : ℍ) : w189312 c ψ m₀ N₀ τ₁ τ₂ =
    w201181 c ψ m₀ N₀ τ₁ τ₂ / (w949631 τ₁ - w949631 τ₂) ^ w520912 c ψ m₀ := rfl

private theorem w501120 {U : Set ℂ} (hU : U ⊆ {z | 0 < z.im}) (w : ℍ)
    (hS : DifferentiableOn ℂ (fun z => w177813 c ψ m₀ (ofComplex z) w) U) :
    DifferentiableOn ℂ (fun z => w201181 c ψ m₀ N₀ (ofComplex z) w) U := by
  have hL := (UpperHalfPlane.mdifferentiable_iff.mp (w537057 (p := p) 0 ψ)).mono hU
  have hΔ := (UpperHalfPlane.mdifferentiable_iff.mp CuspForm.discriminant.holo').mono hU
  exact ((differentiableOn_const _).mul (hS.pow 24)).mul
    (((hL.mul (differentiableOn_const _)).div (hΔ.mul (differentiableOn_const _))
      fun z _ => mul_ne_zero (ModularForm.discriminant_ne_zero _)
        (ModularForm.discriminant_ne_zero _)).pow N₀)

private theorem w921379 {U : Set ℂ} (hU : U ⊆ {z | 0 < z.im}) (w : ℍ)
    (hS : DifferentiableOn ℂ (fun z => w177813 c ψ m₀ w (ofComplex z)) U) :
    DifferentiableOn ℂ (fun z => w201181 c ψ m₀ N₀ w (ofComplex z)) U := by
  have hL := (UpperHalfPlane.mdifferentiable_iff.mp (w537057 (p := p) 1 ψ)).mono hU
  have hΔ := (UpperHalfPlane.mdifferentiable_iff.mp CuspForm.discriminant.holo').mono hU
  exact ((differentiableOn_const _).mul (hS.pow 24)).mul
    ((((differentiableOn_const _).mul hL).div ((differentiableOn_const _).mul hΔ)
      fun z _ => mul_ne_zero (ModularForm.discriminant_ne_zero _)
        (ModularForm.discriminant_ne_zero _)).pow N₀)

private theorem w813079 {B Y : ℝ} (hB : 0 ≤ B) {r n d : ℂ → ℂ} {e : ℤ}
    (hr : DifferentiableOn ℂ r {z | B < z.im}) (hn : DifferentiableOn ℂ n {z | B < z.im})
    (hd : DifferentiableOn ℂ d {z | 0 < z.im}) (w579870 : ∃ z : ℂ, 0 < z.im ∧ d z ≠ 0)
    (h : ∀ z : ℂ, B < z.im → Y < z.im → d z ≠ 0 → r z = n z / d z ^ e)
    {z : ℂ} (hz : B < z.im) (w775185 : d z ≠ 0) : r z = n z / d z ^ e := by
  set U : Set ℂ := {z | B < z.im} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hH : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have w455757 : U ⊆ {z : ℂ | 0 < z.im} := fun z hz => lt_of_le_of_lt hB hz
  have key : ∀ z : ℂ, d z ≠ 0 →
      (r z = n z / d z ^ e ↔ r z * d z ^ e.toNat - n z * d z ^ (-e).toNat = 0) := by
    intro z hz
    have hA : d z ^ e.toNat ≠ 0 := pow_ne_zero _ hz
    have hB' : d z ^ (-e).toNat ≠ 0 := pow_ne_zero _ hz
    have he : d z ^ e = d z ^ e.toNat / d z ^ (-e).toNat := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hz, Int.toNat_sub_toNat_neg]
    rw [he, eq_div_iff (div_ne_zero hA hB'), ← mul_div_assoc, div_eq_iff hB', sub_eq_zero]
  have hiso : ∀ z₀ ∈ U, ∀ᶠ z in 𝓝[≠] z₀, d z ≠ 0 := by
    intro z₀ hz₀
    by_contra hcon
    rw [Filter.not_eventually] at hcon
    have h0 := (hd.analyticOnNhd hH).eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_halfSpace_im_gt 0).isPreconnected (w455757 hz₀) (hcon.mono fun z hz => not_not.mp hz)
    obtain ⟨z₁, hz₁, w713276⟩ := w579870
    exact w713276 (h0 hz₁)
  set G : ℂ → ℂ := fun z => r z * d z ^ e.toNat - n z * d z ^ (-e).toNat with hG
  have hdU : DifferentiableOn ℂ d U := hd.mono w455757
  have w779249 : DifferentiableOn ℂ G U := (hr.mul (hdU.pow _)).sub (hn.mul (hdU.pow _))
  set z₀ : ℂ := ((max B Y + 1 : ℝ) : ℂ) * Complex.I with w494820
  have w957883 : z₀.im = max B Y + 1 := by simp [w494820]
  have hz₀ : z₀ ∈ U := by
    change B < z₀.im
    rw [w957883]
    linarith [le_max_left B Y]
  have w000881 : ∀ᶠ w in 𝓝[≠] z₀, G w = 0 := by
    have hV : {w : ℂ | max B Y < w.im} ∈ 𝓝 z₀ :=
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds
        (by change max B Y < z₀.im; rw [w957883]; linarith)
    filter_upwards [hiso z₀ hz₀, mem_nhdsWithin_of_mem_nhds hV] with w hw hwV
    exact (key w hw).mp (h w (lt_of_le_of_lt (le_max_left _ _) hwV)
      (lt_of_le_of_lt (le_max_right _ _) hwV) hw)
  have h0 := (w779249.analyticOnNhd hUo).eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_halfSpace_im_gt B).isPreconnected hz₀ w000881.frequently
  exact (key z w775185).mpr (h0 hz)

private theorem w780459 {z : ℂ} (hz : 0 < z.im) : (ofComplex z).im = z.im := by
  rw [ofComplex_apply_of_im_pos hz]
  rfl

theorem w778826.w246866 (H : w778826 t N₀ m₀ c F) (hψ : ψ.det = t)
    {R : ℍ → ℍ → ℂ} (h₁ : ∀ τ₂, MDiff fun τ₁ => R τ₁ τ₂) (h₂ : ∀ τ₁, MDiff (R τ₁))
    (hY : ∃ Y : ℝ, ∀ τ₁ τ₂ : ℍ, Y < τ₁.im → Y < τ₂.im → w949631 τ₁ ≠ w949631 τ₂ →
      R τ₁ τ₂ = w189312 c ψ m₀ N₀ τ₁ τ₂) :
    ∃ C : ℝ, ∀ τ₁ τ₂ : ℍ, C < τ₁.im * τ₂.im → w949631 τ₁ ≠ w949631 τ₂ →
      R τ₁ τ₂ = w189312 c ψ m₀ N₀ τ₁ τ₂ := by
  obtain ⟨Y, hY⟩ := hY
  obtain ⟨C₁, hC₁⟩ := H.w582458 hψ
  obtain ⟨C₂, hC₂⟩ := H.w669555 hψ
  set C : ℝ := max (max C₁ C₂) 0 with hC
  have w819175 : 0 ≤ C := le_max_right _ _
  have w773521 : C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have w544196 : C₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hj := UpperHalfPlane.mdifferentiable_iff.mp w435115
  have step : ∀ τ₁ τ₂ : ℍ, Y < τ₂.im → C < τ₁.im * τ₂.im → w949631 τ₁ ≠ w949631 τ₂ →
      R τ₁ τ₂ = w189312 c ψ m₀ N₀ τ₁ τ₂ := by
    intro τ₁ τ₂ w049951 hτ w713276
    have hy := τ₂.im_pos
    have hB : 0 ≤ C / τ₂.im := div_nonneg w819175 hy.le
    have hreg : ∀ z : ℂ, C / τ₂.im < z.im ↔ C < z.im * τ₂.im := fun z => div_lt_iff₀ hy
    have w455757 : {z : ℂ | C / τ₂.im < z.im} ⊆ {z : ℂ | 0 < z.im} :=
      fun z hz => lt_of_le_of_lt hB hz
    have hS : DifferentiableOn ℂ (fun z => w177813 c ψ m₀ (ofComplex z) τ₂)
        {z | C / τ₂.im < z.im} :=
      (hC₁ τ₂).mono fun z hz => lt_of_le_of_lt w773521 ((hreg z).mp hz)
    have hr := (UpperHalfPlane.mdifferentiable_iff.mp (h₁ τ₂)).mono w455757
    have hd : DifferentiableOn ℂ (fun z => w949631 (ofComplex z) - w949631 τ₂) {z | 0 < z.im} :=
      hj.sub (differentiableOn_const _)
    obtain ⟨τ₀, w242663⟩ := w132570 (w949631 τ₂)
    have key := w813079 (Y := Y) (e := w520912 c ψ m₀) hB hr
      (w501120 (N₀ := N₀) w455757 τ₂ hS) hd
      ⟨τ₀, τ₀.im_pos, by simpa [ofComplex_apply] using sub_ne_zero.mpr w242663⟩
      (fun z w552476 w153730 w775185 => by
        have w333658 : 0 < z.im := lt_of_le_of_lt hB w552476
        have := hY (ofComplex z) τ₂ (by rwa [w780459 w333658]) w049951 (sub_ne_zero.mp w775185)
        simpa only [Function.comp_apply, w981659] using this)
      (z := τ₁) ((hreg _).mpr hτ) (by simpa [ofComplex_apply] using sub_ne_zero.mpr w713276)
    simpa only [Function.comp_apply, ofComplex_apply, w981659] using key
  refine ⟨C, fun τ₁ τ₂ hτ w713276 => ?_⟩
  have hy := τ₁.im_pos
  have hB : 0 ≤ C / τ₁.im := div_nonneg w819175 hy.le
  have hreg : ∀ z : ℂ, C / τ₁.im < z.im ↔ C < τ₁.im * z.im := fun z => div_lt_iff₀' hy
  have w455757 : {z : ℂ | C / τ₁.im < z.im} ⊆ {z : ℂ | 0 < z.im} :=
    fun z hz => lt_of_le_of_lt hB hz
  have hS : DifferentiableOn ℂ (fun z => w177813 c ψ m₀ τ₁ (ofComplex z))
      {z | C / τ₁.im < z.im} :=
    (hC₂ τ₁).mono fun z hz => lt_of_le_of_lt w544196 ((hreg z).mp hz)
  have hr := (UpperHalfPlane.mdifferentiable_iff.mp (h₂ τ₁)).mono w455757
  have hd : DifferentiableOn ℂ (fun z => w949631 τ₁ - w949631 (ofComplex z)) {z | 0 < z.im} :=
    (differentiableOn_const _).sub hj
  obtain ⟨τ₀, w242663⟩ := w132570 (w949631 τ₁)
  have key := w813079 (Y := Y) (e := w520912 c ψ m₀) hB hr
    (w921379 (N₀ := N₀) w455757 τ₁ hS) hd
    ⟨τ₀, τ₀.im_pos, by simpa [ofComplex_apply] using sub_ne_zero.mpr (Ne.symm w242663)⟩
    (fun z w552476 w153730 w775185 => by
      have w333658 : 0 < z.im := lt_of_le_of_lt hB w552476
      have := step τ₁ (ofComplex z) (by rwa [w780459 w333658])
        (by rw [w780459 w333658]; exact (hreg z).mp w552476) (sub_ne_zero.mp w775185)
      simpa only [Function.comp_apply, w981659] using this)
    (z := τ₂) ((hreg _).mpr hτ) (by simpa [ofComplex_apply] using sub_ne_zero.mpr w713276)
  simpa only [Function.comp_apply, ofComplex_apply, w981659] using key

end w387988
