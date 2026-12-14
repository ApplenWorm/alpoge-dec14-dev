import P.M62199

noncomputable section

open Filter Topology Complex
open scoped ContDiff

namespace w675311.w776185
namespace w239012
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : w451715 n V) {y : E n}

theorem w308408 {f f' : E n → V} (h : f =ᶠ[𝓝 y] f') : G.w544493 f y = G.w544493 f' y := by
  simp only [w451715.w544493, w451715.w323049, w451715.w317159, w044465, v024928, h.fderiv_eq]

theorem w650196 {f₁ f₂ f₃ : E n → V} (h₁ : ContDiffAt ℝ ∞ f₁ y) (h₂ : ContDiffAt ℝ ∞ f₂ y) (h₃ : ContDiffAt ℝ ∞ f₃ y) :
    G.w544493 (fun z => f₁ z - f₂ z + f₃ z) y = G.w544493 f₁ y - G.w544493 f₂ y + G.w544493 f₃ y := by
  have h : fderiv ℝ (fun z => f₁ z - f₂ z + f₃ z) y = fderiv ℝ f₁ y - fderiv ℝ f₂ y + fderiv ℝ f₃ y :=
    (((h₁.differentiableAt (by simp)).hasFDerivAt.sub (h₂.differentiableAt (by simp)).hasFDerivAt).add
      (h₃.differentiableAt (by simp)).hasFDerivAt).fderiv
  have a : ∀ j, w044465 j (fun z => f₁ z - f₂ z + f₃ z) y = w044465 j f₁ y - w044465 j f₂ y + w044465 j f₃ y := fun j => by
    simp only [w044465, h, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply]
    module
  have b : ∀ j, v024928 j (fun z => f₁ z - f₂ z + f₃ z) y = v024928 j f₁ y - v024928 j f₂ y + v024928 j f₃ y := fun j => by
    simp only [v024928, h, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply]
    module
  simp only [w451715.w544493, w451715.w323049, w451715.w317159, a, b, map_add, map_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

theorem w958182 {ξ : E n → E n →L[ℝ] ℂ} (h : ContDiffAt ℝ ∞ ξ y) : ContDiffAt ℝ ∞ (fun z => G.e (ξ z)) y :=
  (G.e.contDiff.restrict_scalars ℝ).contDiffAt.comp y h

theorem w698409 {ξ : E n → E n →L[ℝ] ℂ} {f : E n → V} (h : ContDiffAt ℝ ∞ ξ y) (hf : ContDiffAt ℝ ∞ f y) :
    ContDiffAt ℝ ∞ (fun z => G.e (ξ z) (f z)) y :=
  ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := V) (F := V)).contDiff.restrict_scalars ℝ).contDiffAt.comp y ((w958182 G h).prodMk hf)

theorem w464795 {θ : E n → Fin n → ℂ} {ζ : Fin n → E n → E n →L[ℝ] ℂ} (h : ContDiffAt ℝ ∞ θ y) (h' : ∀ j, ContDiffAt ℝ ∞ (ζ j) y) :
    ContDiffAt ℝ ∞ (fun z => ∑ j, θ z j • ζ j z) y := ContDiffAt.sum fun j _ => (contDiffAt_pi.1 h j).smul (h' j)

theorem w974250 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {τ : E n → F} (h : ContDiffAt ℝ ∞ τ y) : ContDiffAt ℝ ∞ (fderiv ℝ τ) y :=
  h.fderiv_right (by simp)

theorem v284890 (A : E n →L[ℝ] E n) (θ : Fin n → ℂ) (v : V) : G.e (∑ j, θ j • (w833574 j ∘L A)) (G.Γ A v) = G.Γ A (G.e (∑ j, θ j • w833574 j) v) := by
  rw [show ∑ j, θ j • (w833574 j ∘L A) = (∑ j, θ j • w833574 j) ∘L A by ext; simp]
  exact (congrArg (· v) (G.w076431 A _)).symm

theorem v537254 [FiniteDimensional ℂ V] (e1 : w143577) (e2 : w586196) (w734877 : w813131) {τ : E n → E n} {f f' : E n → V} {g g₀ : E n → w427199 n}
    {θ w930615 : E n → Fin n → ℂ} {ψ : E n → ℂ} {ξ : E n → E n →L[ℝ] ℂ} (hτ : ContDiffAt ℝ ∞ τ y) (hf' : ContDiffAt ℝ ∞ f' (τ y))
    (hf : ∀ᶠ z in 𝓝 y, f z = G.Γ (fderiv ℝ τ z) (f' (τ z))) (p : w693941 g θ (τ y)) (p₀ : w693941 g₀ w930615 y) (hψ : ContDiffAt ℝ ∞ ψ y)
    (hξ : ∀ᶠ z in 𝓝 y, ξ z = ∑ j, θ (τ z) j • (w833574 j ∘L fderiv ℝ τ z) - ∑ j, w930615 z j • w833574 j + fderiv ℝ ψ z) :
    G.w544493 (fun z => G.e (ξ z) (f z)) y + G.e (ξ y) (G.w544493 f y) =
      I • (G.Γ (fderiv ℝ τ y) (G.L (g (τ y)) (f' (τ y))) - G.L (g₀ y) (f y)) := by
  obtain ⟨s1, d1⟩ := e2 n V G f' τ y hτ hf'
  have sf : ContDiffAt ℝ ∞ f y := s1.congr_of_eventuallyEq hf
  obtain ⟨s2, d2⟩ := e2 n V G _ τ y hτ (w698409 G (w464795 p.self_of_nhds.1 fun j => contDiffAt_const (c := w833574 j)) hf')
  have a := ((((w734877 n V G).1 g θ _ p).self_of_nhds).2 f' hf').1
  have a₀ := ((((w734877 n V G).1 g₀ w930615 _ p₀).self_of_nhds).2 f sf).1
  have b := ((e1 n V G f y sf).2.2.2.2.2.2.2.2.2.1 ψ hψ).2
  have l := w650196 G s2 (w698409 G (w464795 p₀.self_of_nhds.1 fun j => contDiffAt_const (c := w833574 j)) sf) (w698409 G (w974250 hψ) sf)
  have c : G.e (∑ j, θ (τ y) j • (w833574 j ∘L fderiv ℝ τ y)) (G.w544493 f y) = _ := (congrArg _ ((w308408 G hf).trans d1)).trans (v284890 G _ _ _)
  rw [w308408 G ((hf.and hξ).mono fun z h => ?_), l, d2, b, hξ.self_of_nhds, smul_sub, ← map_smul, ← a, ← a₀, map_add, map_add, map_sub,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, c]
  · abel
  · beta_reduce
    rw [h.2, map_add, map_sub, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ← v284890, ← h.1]

end w239012
open w239012

theorem w318635 : v285448 → w192568 → w451723 := by
  intro C iso n V _ _ _ G Z K Z₀ K₀ Φ hΦ e e' he w681963 ⟨η, hη⟩
  have w022064 := (iso n V G Z K Z₀ K₀ Φ hΦ e e' he w681963).1.right
  have tau : ∀ {c₀ : w289150 n Z₀.M} {c : w289150 n Z.M} {x}, w660551 c₀ → w660551 c → x ∈ c₀.source → Φ x ∈ c.source →
      ContDiffAt ℝ ∞ (v037707 Φ c ∘ c₀.symm) (c₀ x) ∧ (v037707 Φ c ∘ c₀.symm) (c₀ x) = c (Φ x) := fun {c₀ c x} h₀ h m₀ m =>
    ⟨((C.D1 n Z₀).2.2.2.1 c₀ _ ((C.D1 n Z₀).1 c₀ h₀).1 (((C.w047994 n Z₀ Z Φ).1 hΦ).2 c ((C.D1 n Z).1 c h).1) x ⟨m₀, trivial, m⟩).1,
      congrArg (fun z => c (Φ z)) (c₀.left_inv m₀)⟩
  have w222901 : w789560 (G.w745287 fun x => G.e (η x)) := (C.w033410 n V G Z₀).1 _ fun x => by
    obtain ⟨c₀, c, w930615, θ, ψ, h₀, h, m₀, m, p₀, p, q⟩ := hη x
    obtain ⟨t1, t2⟩ := tau h₀ h m₀ m
    have s₀ := ((C.D1 n Z₀).1 c₀ h₀).1
    refine ⟨c₀, s₀, m₀, (w958182 G (((w464795 (ContDiffAt.comp (c₀ x) (t2 ▸ p.self_of_nhds.1) t1) fun j => (contDiffAt_const (c := w833574 j)).clm_comp (w974250 t1)).sub
      (w464795 p₀.self_of_nhds.1 fun j => contDiffAt_const (c := w833574 j))).add (w974250 q.self_of_nhds.1))).congr_of_eventuallyEq ?_⟩
    filter_upwards [q, c₀.open_target.mem_nhds (c₀.map_source m₀)] with z a b
    rw [((C.w033410 n V G Z₀).2.1 c₀ s₀ z b).2.2.2, a.2]
    rfl
  have act : ∀ {Z : w990568 n} (K : v827334 G Z) a, w789560 (G.w745287 a) → ∀ s c, w091285 c → ∀ z ∈ c.target,
      G.rep (K.ι (K.v847465 a s)) c z = G.w745287 a c z (G.rep (K.ι s) c z) := fun {Z} K a l s c h z m => by
    rw [show K.ι (K.v847465 a s) = _ from funext ((C.w655658 n V G Z K).1 a l s)]
    exact (((C.w033410 n V G Z).2.1 c h z m).1 a).2.1 _
  have w124441 : ∀ {Z : w990568 n} (K : v827334 G Z) s c, w660551 c → ∀ z ∈ c.target,
      G.rep (K.ι (K.P.L s)) c z = G.L (w646849 Z.g c z) (G.rep (K.ι s) c z) := fun {Z} K s c h z m => by
    rw [← ((C.w033410 n V G Z).2.2.1 c h z m).2.2.2.1]
    exact act K _ ((C.w033410 n V G Z).2.2.2.1 _ (by simp)) s c ((C.D1 n Z).1 c h).1 z m
  have w942729 : ∀ {Z : w990568 n} (K : v827334 G Z) s c, w091285 c → ∀ z ∈ c.target, ContDiffAt ℝ ∞ (G.rep (K.ι s) c) z ∧
      G.rep (K.ι (K.d s)) c z = G.w544493 (G.rep (K.ι s) c) z := fun {Z} K s c h z m => by
    rw [K.d_eq]
    exact ((C.D2 n V G Z).2.2.1 _ ((K.range _).1 ⟨s, rfl⟩)).2 c h z m
  obtain ⟨W, hW⟩ : ∃ W, W = K₀.v847465 fun x => G.e (η x) := ⟨_, rfl⟩
  have key : ∀ s, K₀.d (W s) + W (K₀.d s) = I • (e (K.P.L (e' s)) - K₀.P.L s) := fun s => K₀.inj (funext fun x => by
    obtain ⟨c₀, c, w930615, θ, ψ, h₀, h, m₀, m, p₀, p, q⟩ := hη x
    obtain ⟨t1, t2⟩ := tau h₀ h m₀ m
    have s₀ := ((C.D1 n Z₀).1 c₀ h₀).1
    have s₁ := ((C.D1 n Z).1 c h).1
    have y₀ := c₀.map_source m₀
    have y₁ : (v037707 Φ c ∘ c₀.symm) (c₀ x) ∈ c.target := t2 ▸ c.map_source m
    have pl : ∀ t, ∀ᶠ z in 𝓝 (c₀ x), G.rep (K₀.ι (e t)) c₀ z =
        G.Γ (fderiv ℝ (v037707 Φ c ∘ c₀.symm) z) (G.rep (K.ι t) c ((v037707 Φ c ∘ c₀.symm) z)) := fun t => by
      have o : (v037707 Φ c).source ∈ 𝓝 (c₀.symm (c₀ x)) := by
        rw [c₀.left_inv m₀]
        exact (v037707 Φ c).open_source.mem_nhds ⟨trivial, m⟩
      filter_upwards [c₀.open_target.mem_nhds y₀, (c₀.continuousAt_symm y₀).preimage_mem_nhds o] with z a b
      have := (((C.D2 n V G Z₀).1 (K₀.ι (e t)) (c₀.symm z)).2 c₀ s₀ (c₀.map_target a)).2 _ (((C.w047994 n Z₀ Z Φ).1 hΦ).2 c s₁) b
      rw [c₀.right_inv a] at this
      exact this.trans (congrArg _ (he c s₁ t _ (c.map_source b.2)))
    have w : ∀ t, ∀ z ∈ c₀.target, G.rep (K₀.ι (W t)) c₀ z = G.e (w959177 η c₀ z) (G.rep (K₀.ι t) c₀ z) := fun t z a => by
      rw [hW, act K₀ _ w222901 t c₀ s₀ z a, ((C.w033410 n V G Z₀).2.1 c₀ s₀ z a).2.2.2]
    have w' : G.rep (K₀.ι (W s)) c₀ =ᶠ[𝓝 (c₀ x)] fun z => G.e (w959177 η c₀ z) (G.rep (K₀.ι s) c₀ z) := by
      filter_upwards [c₀.open_target.mem_nhds y₀] using w s
    have p' : w693941 (w646849 Z.g c) θ ((v037707 Φ c ∘ c₀.symm) (c₀ x)) := by rw [t2]; exact p
    have k := v537254 G C.w926895 C.E2 C.E8 (ξ := w959177 η c₀) (f := G.rep (K₀.ι (e (e' s))) c₀) t1 (w942729 K (e' s) c s₁ _ y₁).1 (pl (e' s)) p' p₀
      q.self_of_nhds.1 (q.mono fun z a => a.2)
    rw [← w124441 K _ c h _ y₁, ← (pl _).self_of_nhds, w022064, ← w124441 K₀ s c₀ h₀ _ y₀, ← (w942729 K₀ s c₀ s₀ _ y₀).2, ← w _ _ y₀,
      ← w308408 G w', ← (w942729 K₀ _ c₀ s₀ _ y₀).2] at k
    have r := fun u => (((C.D2 n V G Z₀).1 (K₀.ι u) x).2 c₀ s₀ m₀).1
    refine (r _).trans ((congrArg _ ?_).trans (r _).symm)
    simpa only [w451715.rep, map_add, map_smul, map_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply] using k)
  refine ⟨-I • W, LinearMap.ext fun s => ?_⟩
  change e (K.P.L (e' s)) - K₀.P.L s = K₀.d (-I • W s) + -I • W (K₀.d s)
  rw [map_smul, ← smul_add, key, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul]

end w675311.w776185
