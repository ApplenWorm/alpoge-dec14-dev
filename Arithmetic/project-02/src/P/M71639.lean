import P.M51216

noncomputable section

open Set Filter Topology

namespace w439130.w705092.w057328
open w772194 (v506607 w142498)
open _root_.w439130.w705092.Order

private theorem w394464 {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G]
    [MulAction G Z] {π : Z → X} {Ω : Set X} (h : v431334 G π univ) : v431334 G π Ω where
  covering := fun x _ => h.covering x (mem_univ x)
  cont := h.cont
  inv := h.inv
  surj := fun x _ => h.surj x (mem_univ x)
  trans := fun z z' _ hz' => h.trans z z' (mem_univ _) hz'

private theorem w693908 {X : Type} [TopologicalSpace X] {n : ℕ} {U : w166840 X n} {φ : X → ℝ}
    (h : U.v414791 φ) : U.w021741 φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private theorem w593766 {X : Type} {n : ℕ} (U : w166840 X (n + 1)) (L : v506607 (n + 1) × v506607 (n + 1))
    (s : ℂ) : MvPolynomial.eval (v749107 s) (U.v532100 L).Δ = MvPolynomial.eval (L.1 + s • L.2) U.Δ := by
  simp only [w166840.v532100, MvPolynomial.aeval_eq_bind₁]
  rw [MvPolynomial.eval, MvPolynomial.eval₂Hom_bind₁]
  congr 1
  show _ = MvPolynomial.eval₂Hom (RingHom.id ℂ) _
  congr 1
  funext i
  simp [v749107, mul_comm]

private theorem w706910 {X : Type} {n : ℕ} {U : w166840 X (n + 1)}
    {L : v506607 (n + 1) × v506607 (n + 1)} {s : ℂ} {x : X} (hx : x ∈ (U.v532100 L).v288850 (v749107 s)) :
    x ∈ U.v288850 (L.1 + s • L.2) := by
  obtain ⟨⟨w535796, hxL⟩, hxs⟩ := hx
  have hs : U.p x (Fin.last n) = s := congrFun hxs 0
  refine ⟨w535796, ?_⟩
  show U.p x = L.1 + s • L.2
  rw [← hs]
  exact hxL

private theorem w939001 {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
    (frame : w734406) {n : ℕ} (U : w166840 X (n + 1)) (π : Z → X) (L : v506607 (n + 1) × v506607 (n + 1))
    (hU : U.w169128) (hπ : v431334 G π U.Ω) {f : Z → ℂ} (hf : (U.pull π).w750543 f) :
    ((U.v532100 L).pull π).w750543 f := by
  have hfr := frame (n + 1) X Z G U π hU hπ
  intro O' σ hσ ξ hξ
  obtain ⟨w494166, w617200, w751958⟩ := hσ
  obtain ⟨⟨w976298, w706694⟩, hp⟩ := w751958 ξ hξ
  obtain ⟨O, τ, hτ, hO, w445545⟩ := hfr.2.2.1 (σ ξ) w976298
  have hloc := (hfr.2.1 O τ hτ).2.2 _ hO
  rw [w445545] at hloc
  have w218222 : U.p (π (σ ξ)) (Fin.last n) = ξ 0 := congrFun hp 0
  have hA : L.1 + ξ 0 • L.2 = U.p (π (σ ξ)) := by rw [← w218222]; exact w706694.symm
  have w057948 : Differentiable ℂ fun ζ : v506607 1 => L.1 + ζ 0 • L.2 := by fun_prop
  have ht : Tendsto σ (𝓝 ξ) (𝓝[π ⁻¹' U.Ω] (σ ξ)) :=
    tendsto_nhdsWithin_iff.2 ⟨w617200.continuousAt (w494166.mem_nhds hξ),
      Filter.mem_of_superset (w494166.mem_nhds hξ) fun ζ hζ => (w751958 ζ hζ).1.1⟩
  have heq : (f ∘ σ) =ᶠ[𝓝 ξ] (f ∘ τ) ∘ fun ζ : v506607 1 => L.1 + ζ 0 • L.2 := by
    filter_upwards [ht.eventually hloc, w494166.mem_nhds hξ] with ζ h1 h2
    obtain ⟨⟨-, w625540⟩, w616020⟩ := w751958 ζ h2
    have w396909 : U.p (π (σ ζ)) (Fin.last n) = ζ 0 := congrFun w616020 0
    have w695186 : L.1 + ζ 0 • L.2 = U.p (π (σ ζ)) := by rw [← w396909]; exact w625540.symm
    simp only [Function.comp_apply, w695186]
    exact congrArg f h1.symm
  have hd : DifferentiableAt ℂ ((f ∘ τ) ∘ fun ζ : v506607 1 => L.1 + ζ 0 • L.2) ξ :=
    ((hf O τ hτ).differentiableAt (hτ.1.mem_nhds (hA ▸ hO))).comp ξ (w057948 ξ)
  exact (hd.congr_of_eventuallyEq heq).differentiableWithinAt

private theorem w021329 {X : Type} [TopologicalSpace X] (A : v298554 X) (i : ℕ) (σ : ℂ → A.v752461 i) (m : ℝ)
    (h : A.v858877 (A.proj i ∘ σ) (A.w648708 m)) :
    w218170 (A.N i) (Quotient.mk'' : A.Z → A.v752461 i) σ (w492574 A.c m) := by
  filter_upwards [h] with r hr γ hγ w552306 g hg
  obtain ⟨l, hl, b, hb⟩ := hr γ hγ (fun θ hθ => by
    show A.proj i (Quotient.mk'' (γ θ)) = A.proj i (σ (circleMap 0 r θ))
    rw [w552306 θ hθ]) (g : A.G) hg
  refine ⟨l, hl, b, fun t => ?_⟩
  show A.c t (((g ^ l : A.N i) : A.G) • b) = _
  rw [Subgroup.coe_pow]
  exact hb t

theorem w424939 : w380175 := by
  intro w727006 frame w630204 levels w454279 w482450 w404988 n X _ U A ψ hU hψ w836948 i k V L c hV hmaps w245098 hL hc w450980
  have : Nonempty A.T := ⟨A.t₀⟩
  have w378092 := levels X A i
  have hcont : Continuous (A.proj i) := w378092.2.2.1.continuous
  have hP : v431334 (A.N i) (Quotient.mk'' : A.Z → A.v752461 i) univ := w378092.2.2.2.1
  have hπ : v431334 (A.N i) (Quotient.mk'' : A.Z → A.v752461 i) V.Ω := w394464 hP
  have w517667 : V.w021741 (ψ ∘ A.proj i) :=
    ((w454279 n X U hU).2 (k + 1) (A.v752461 i) V (A.proj i) hV.1 hcont.continuousOn hmaps w245098).2.2.2 ψ hψ
  obtain ⟨f, hf, z₀, hz₀, hfz₀⟩ := w404988 X A i (k + 1) V L c hV hL hc w450980
  obtain ⟨O, hOo, w313416, hO⟩ := w630204 (k + 1) (A.v752461 i) A.Z (A.N i) V Quotient.mk'' f hV hπ hf.1 ⟨z₀, hz₀, hfz₀⟩
  have w706694 := w727006.line k
  refine ((w706694.2.2.1 O hOo w313416).and_eventually (w706694.2.2.2.2.2 (A.v752461 i) V hV.1)).mono ?_
  rintro l ⟨⟨s, hs⟩, w217862, -, -, w877618, -, w123776, -, -⟩
  have hsum : w934487 (V.v532100 l) Quotient.mk'' f L := by
    refine ⟨w939001 frame V Quotient.mk'' l hV.1 hπ hf.1, ?_⟩
    obtain ⟨C, hC⟩ := hf.2
    exact ⟨C, fun x hx => hC x hx.1⟩
  have w069039 : ∀ σ, (V.v532100 l).w650034 σ → U.w650034 (A.proj i ∘ σ) :=
    ((w454279 n X U hU).2 1 (A.v752461 i) (V.v532100 l) (A.proj i) w217862 hcont.continuousOn
      (fun x hx => hmaps hx.1) fun j => w877618 _ (w245098 j)).1
  refine w482450 (A.v752461 i) A.Z (A.N i) A.T (V.v532100 l) Quotient.mk'' A.c f (ψ ∘ A.proj i) L w217862
    (w394464 hP) A.w292255 (fun g s t => A.w475532 g s t) (w123776 _ w517667) (w123776 L (w693908 hL))
    hsum ⟨s, ?_, fun x hx => (hO _ hs).2 x (w706910 hx)⟩
    fun σ a hσ ha => w021329 A i σ (-a) (w836948 (A.proj i ∘ σ) a (w069039 σ hσ) ha)
  show MvPolynomial.eval (v749107 s) (V.v532100 l).Δ ≠ 0
  rw [w593766]
  exact (hO _ hs).1

end w439130.w705092.w057328
