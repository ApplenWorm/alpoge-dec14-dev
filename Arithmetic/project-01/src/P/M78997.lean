import P.M20449
import P.M56022

set_option autoImplicit false

open Filter Topology Set

namespace w675311.w776185
namespace w352017
variable {n a : ℕ} {Z : w990568 n} {Γ : Z.M → ℂ}

theorem nz (hP : w871099) (h : w145366 a Z Γ) {c : w289150 n Z.M} (hc : w660551 c) {x : Z.M} (hx : x ∈ c.source) :
    (v511422 (toP c (c x))).det ≠ 0 := fun h0 =>
  ((hP n a Z Γ h).1 c x hc hx).2.1 (by rw [w377796, h0, zero_pow h.1.ne', zero_mul])

theorem v807956 (hP : w871099) (h : w145366 a Z Γ) {c : w289150 n Z.M} (hc : w660551 c) {x : Z.M} (hx : x ∈ c.source) {ζ : ℂ}
    (hζ : ζ ^ a = Γ x) : ∃ (V : Set Z.M) (s : Z.M → ℂ), IsOpen V ∧ x ∈ V ∧ s x = ζ ∧ (∀ x', s x' ^ a = Γ x') ∧
      (∀ x' ∈ V, ContinuousAt (fun x'' => (v511422 (toP (chartAt (E n) x') (chartAt (E n) x' x''))).det * s x'') x') ∧
      w608761 (w229792 s c) (c x) := by
  classical
  have L := (hP n a Z Γ h).1
  obtain ⟨r, w575353, w156232, w460362⟩ := (L c x hc hx).2.2.2 ((v511422 (toP c (c x))).det * ζ)
    (by rw [mul_pow, hζ, w377796, c.left_inv hx])
  have rh' : ∀ᶠ z in 𝓝 (c x), DifferentiableAt ℂ r z := w156232
  have hsrc : ∀ᶠ x' in 𝓝 x, x' ∈ c.source := c.open_source.mem_nhds hx
  have w000881 : ∀ᶠ x' in 𝓝 x, x' ∈ c.source ∧ DifferentiableAt ℂ r (c x') ∧ r (c x') ^ a = w377796 a Γ c (c x') :=
    hsrc.and ((c.continuousAt hx).eventually (rh'.and w460362))
  obtain ⟨V, hV, hVo, hVx⟩ := eventually_nhds_iff.1 w000881
  choose ρ hρ using fun x' => IsAlgClosed.exists_pow_nat_eq (Γ x') h.1
  obtain ⟨s, hs1, w344415⟩ : ∃ s : Z.M → ℂ, (∀ x' ∈ V, s x' = r (c x') / (v511422 (toP c (c x'))).det) ∧
      ∀ x', x' ∉ V → s x' = ρ x' :=
    ⟨fun x' => if x' ∈ V then r (c x') / (v511422 (toP c (c x'))).det else ρ x', fun x' h' => if_pos h',
      fun x' h' => if_neg h'⟩
  have hs : ∀ x' ∈ V, (v511422 (toP c (c x'))).det * s x' = r (c x') := fun x' h' => by
    rw [hs1 x' h', mul_comm]; exact div_mul_cancel₀ _ (nz hP h hc (hV x' h').1)
  refine ⟨V, s, hVo, hVx, mul_left_cancel₀ (nz hP h hc hx) ((hs x hVx).trans w575353), fun x' => ?_, fun x' h' => ?_, ?_⟩
  · by_cases h' : x' ∈ V
    · refine mul_left_cancel₀ (pow_ne_zero a (nz hP h hc (hV x' h').1)) ?_
      rw [← mul_pow, hs x' h', (hV x' h').2.2, w377796, c.left_inv (hV x' h').1]
    · rw [w344415 x' h', hρ]
  · obtain ⟨c', hc', hx', e⟩ : ∃ c' : w289150 n Z.M, w660551 c' ∧ x' ∈ c'.source ∧ chartAt (E n) x' = c' :=
      ⟨_, Z.w499379 x', mem_chart_source _ x', rfl⟩
    rw [e]
    have h0 : ∀ᶠ z in 𝓝 (c' x'), DifferentiableAt ℂ (fun y => (v511422 (v159054 c' c y)).det) z :=
      ((L c' x' hc' hx').2.2.1 c hc (hV x' h').1).2
    have h1 : ContinuousAt (fun x'' => r (c x'')) x' :=
      ContinuousAt.comp (g := r) (hV x' h').2.1.continuousAt (c.continuousAt (hV x' h').1)
    have h2 : ContinuousAt (fun x'' => (v511422 (v159054 c' c (c' x''))).det) x' :=
      ContinuousAt.comp (g := fun y => (v511422 (v159054 c' c y)).det) h0.self_of_nhds.continuousAt (c'.continuousAt hx')
    have h3 : ContinuousAt (fun x'' => r (c x'') * (v511422 (v159054 c' c (c' x''))).det) x' := h1.mul h2
    refine h3.congr ?_
    filter_upwards [hVo.mem_nhds h', c'.open_source.mem_nhds hx'] with x'' h4 h5
    rw [((L c' x'' hc' h5).2.2.1 c hc (hV x'' h4).1).1, ← hs x'' h4]; ring
  · have h1 : ∀ᶠ z in 𝓝 (c x), w229792 s c z = r z := by
      have h0 : V ∈ 𝓝 (c.symm (c x)) := by rw [c.left_inv hx]; exact hVo.mem_nhds hVx
      have h2 : ∀ᶠ z in 𝓝 (c x), c.symm z ∈ V := (c.continuousAt_symm (c.map_source hx)).preimage_mem_nhds h0
      filter_upwards [h2, c.open_target.mem_nhds (c.map_source hx)] with z h3 h4
      have h5 := hs _ h3
      rw [c.right_inv h4] at h5
      exact h5
    show ∀ᶠ z in 𝓝 (c x), DifferentiableAt ℂ (w229792 s c) z
    filter_upwards [rh', h1.eventually_nhds] with z h2 h3
    exact h2.congr_of_eventuallyEq h3

theorem v960740 {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace (E n) Y] (π : Y → Z.M)
    (Ω : Y → ℂ) (e : Y → OpenPartialHomeomorph Y Z.M) (e1 : ∀ y, ⇑(e y) = π) (e2 : ∀ y, y ∈ (e y).source)
    (w694113 : ∀ y x, π ((e y).symm x) = x)
    (w033666 : ∀ y, w608761 (w229792 (Ω ∘ (e y).symm) (chartAt (E n) (π y))) (chartAt (E n) (π y) (π y)))
    (hch : ∀ y : Y, chartAt (E n) y = (e y).trans (chartAt (E n) (π y))) (h : w145366 a Z Γ)
    (w462571 : ∀ y, Ω y ^ a = Γ (π y)) (hbij : ∀ x ζ, ζ ^ a = Γ x → ∃! y, π y = x ∧ Ω y = ζ) :
    ∃ (Y : w990568 n) (π : Y.M → Z.M) (Ω : Y.M → ℂ), v372544 a Z Γ Y π Ω := by
  have hap : ∀ y (c : w289150 n Z.M) y', (e y).trans c y' = c (π y') := fun y c y' => by
    show c (e y y') = c (π y')
    rw [e1]
  have hsrc : ∀ y (c : w289150 n Z.M) y', y' ∈ ((e y).trans c).source ↔ y' ∈ (e y).source ∧ π y' ∈ c.source :=
    fun y c y' => by rw [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage, e1]
  have hsy : ∀ y (c : w289150 n Z.M) z, π (((e y).trans c).symm z) = c.symm z := fun y c z => w694113 y (c.symm z)
  have hcomp : ∀ y y' (c c' : w289150 n Z.M), ⇑((e y').trans c') ∘ ⇑((e y).trans c).symm = ⇑c' ∘ ⇑c.symm :=
    fun y y' c c' => funext fun z => by rw [Function.comp_apply, hap, hsy, Function.comp_apply]
  have w936281 : ∀ y (c : w289150 n Z.M) z, toP ((e y).trans c : w289150 n Y) z = toP c z := fun y c z => by
    unfold toP v159054
    rw [hch, hcomp, hsy]
  have w938110 : ∀ y (c : w289150 n Z.M), w660551 c → w660551 ((e y).trans c : w289150 n Y) := fun y c hc w253539 y' hy' => by
    rw [hch] at hy' ⊢
    rw [hcomp, hcomp, hap, hap]
    exact hc (π w253539) (π y') ⟨((hsrc _ _ _).1 hy'.1).2, ((hsrc _ _ _).1 hy'.2).2⟩
  have w499379 : ∀ y : Y, w660551 (chartAt (E n) y) := fun y => by rw [hch]; exact w938110 y _ (Z.w499379 (π y))
  have w250974 : ∀ y : Y, ∃ (c : w289150 n Y) (θ : E n → Fin n → ℂ), w660551 c ∧ y ∈ c.source ∧
      w693941 (w646849 (fun y => Z.g (π y)) c) θ (c y) := fun y => by
    obtain ⟨c, θ, h1, h2, h3⟩ := Z.w250974 (π y)
    refine ⟨(e y).trans c, θ, w938110 y c h1, (hsrc _ _ _).2 ⟨e2 y, h2⟩, ?_⟩
    have h4 : w646849 (fun y => Z.g (π y)) ((e y).trans c : w289150 n Y) = w646849 Z.g c := funext fun z => by
      unfold w646849
      rw [w936281]
      exact congrArg (fun x => pull (toP c z) (Z.g x)) (hsy y c z)
    rw [h4, hap]; exact h3
  have top : v256876 (n := n) Ω := fun y => by
    refine ⟨(e y).trans (chartAt (E n) (π y)), w938110 y _ (Z.w499379 (π y)), (hsrc _ _ _).2 ⟨e2 y, mem_chart_source _ _⟩, ?_⟩
    have h4 : w229792 Ω ((e y).trans (chartAt (E n) (π y)) : w289150 n Y) =
        w229792 (Ω ∘ (e y).symm) (chartAt (E n) (π y)) := funext fun z => by
      unfold w229792
      rw [w936281]
      rfl
    rw [h4, hap]; exact w033666 y
  have up : ∀ y y' : Y, y' ∈ (chartAt (E n) y).source →
      π y' ∈ (chartAt (E n) (π y)).source ∧ chartAt (E n) y y' = chartAt (E n) (π y) (π y') := fun y y' hy' => by
    rw [hch] at hy' ⊢
    exact ⟨((hsrc _ _ _).1 hy').2, hap _ _ _⟩
  exact ⟨{ M := Y, w499379 := w499379, g := fun y => Z.g (π y), pos := fun y => Z.pos _, w250974 := w250974 }, π, Ω,
    ⟨h, up, fun _ => rfl, top, w462571, hbij⟩⟩

end w352017

theorem w062157 : v285448 → w871099 → w041309 := by
  intro _ hP n a Z Γ h
  obtain ⟨Y, t, π, Ω, h2, hc, w462571, hbij, he⟩ := w352017.v852754 h.1 Γ (fun x => (h.2 x).1)
    (fun x x' => (v511422 (toP (chartAt (E n) x) (chartAt (E n) x x'))).det)
    (fun x => Eventually.mono (chart_source_mem_nhds (E n) x) fun x' hx' => w352017.nz hP h (Z.w499379 x) hx')
    (fun x s => w608761 (w229792 s (chartAt (E n) x)) (chartAt (E n) x x))
    (fun x ζ hζ => w352017.v807956 hP h (Z.w499379 x) (mem_chart_source _ x) hζ)
  choose e e1 e2 w694113 w033666 using he
  letI ch : ChartedSpace (E n) Y :=
    { atlas := range fun y => (e y).trans (chartAt (E n) (π y))
      chartAt := fun y => (e y).trans (chartAt (E n) (π y))
      mem_chart_source := fun y => by
        rw [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage, e1]
        exact ⟨e2 y, mem_chart_source _ _⟩
      chart_mem_atlas := fun y => mem_range_self y }
  exact w352017.v960740 π Ω e e1 e2 w694113 w033666 (fun _ => rfl) h w462571 hbij

end w675311.w776185
