import P.M62199
import P.M55080
set_option autoImplicit false

noncomputable section
open Filter Topology

namespace w675311.w776185
namespace w306342
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {G : w451715 n V} {Z₀ Z : w990568 n} {K₀ : v827334 G Z₀} {K : v827334 G Z}
  {Φ : Z₀.M ≃ₜ Z.M}

theorem v003453 (d2 : w592678) (d3 : w545398) {e : K.S →L[ℂ] K₀.S} {e' : K₀.S →L[ℂ] K.S} (he : w714790 K₀ K Φ e) (r : ∀ u, e (e' u) = u)
    {X : K.S →L[ℂ] K.S} {X₀ : K₀.S →L[ℂ] K₀.S} {a : Z.M → V →L[ℂ] V} {a₀ : Z₀.M → V →L[ℂ] V} (hX : K.w140551 X a) (w640087 : K₀.w140551 X₀ a₀)
    (h : ∀ x, ∃ c : w289150 n Z.M, w091285 c ∧ w091285 (v037707 Φ c) ∧ Φ x ∈ c.source ∧ G.w745287 a c (c (Φ x)) = G.w745287 a₀ (v037707 Φ c) (c (Φ x))) :
    v978183 e e' X = X₀ := by
  have key : ∀ s, e (X s) = X₀ (e s) := fun s => K₀.inj (funext fun x => by
    obtain ⟨c, sc, w582664, m, q⟩ := h x
    have m₀ : x ∈ (v037707 Φ c).source := ⟨trivial, m⟩
    have t : c (Φ x) ∈ c.target := c.map_source m
    have t₀ : c (Φ x) ∈ (v037707 Φ c).target := (v037707 Φ c).map_source m₀
    have e1 : G.rep (K.ι (X s)) c (c (Φ x)) = G.w745287 a c (c (Φ x)) (G.rep (K.ι s) c (c (Φ x))) := by
      rw [show K.ι (X s) = fun x => a x (K.ι s x) from funext (hX s)]
      exact (((d3 n V G Z).2.1 c sc _ t).1 a).2.1 (K.ι s)
    have e2 : G.rep (K₀.ι (X₀ (e s))) (v037707 Φ c) (c (Φ x)) = G.w745287 a₀ (v037707 Φ c) (c (Φ x)) (G.rep (K₀.ι (e s)) (v037707 Φ c) (c (Φ x))) := by
      rw [show K₀.ι (X₀ (e s)) = fun x => a₀ x (K₀.ι (e s) x) from funext (w640087 (e s))]
      exact (((d3 n V G Z₀).2.1 _ w582664 _ t₀).1 a₀).2.1 (K₀.ι (e s))
    have w694113 : G.rep (K₀.ι (e (X s))) (v037707 Φ c) (c (Φ x)) = G.rep (K₀.ι (X₀ (e s))) (v037707 Φ c) (c (Φ x)) := by
      rw [he c sc (X s) _ t, e1, e2, he c sc s _ t, q]
    have w247127 := (((d2 n V G Z₀).1 (K₀.ι (e (X s))) x).2 _ w582664 m₀).1
    have w187560 := (((d2 n V G Z₀).1 (K₀.ι (X₀ (e s))) x).2 _ w582664 m₀).1
    have w850106 := congrArg (G.Γ (w255332 (v037707 Φ c) (c (Φ x)))) w694113
    exact w247127.trans (w850106.trans w187560.symm))
  exact ContinuousLinearMap.ext fun u => (key (e' u)).trans (congrArg X₀ (r u))

end w306342

theorem w559058 : w623878 → w775204 := by
  intro H n V _ _ _ G Z K Z₀ K₀ Φ w956954 sc
  obtain ⟨w309973, w499379⟩ := (H.w047994 n Z₀ Z Φ).2 w956954
  obtain ⟨df', -⟩ := (H.w047994 n Z₀ Z Φ).1 w309973
  obtain ⟨e, he, -⟩ := H.w260135 n V G Z K Z₀ K₀ Φ w309973
  obtain ⟨e', w681963, -⟩ := H.w260135 n V G Z₀ K₀ Z K Φ.symm df'
  have iso := (H.w645496 n V G Z K Z₀ K₀ Φ w309973 e e' he w681963).1
  have w814753 := H.w239012 n V G Z K Z₀ K₀ Φ w309973 e e' he w681963 sc
  obtain ⟨p, b', f'⟩ := (H.w254642 n V G Z).2 K
  obtain ⟨p₀, w554061, f₀'⟩ := (H.w254642 n V G Z₀).2 K₀
  have w942729 : ∀ (Z : w990568 n) (c : w289150 n Z.M), w660551 c → w091285 c := fun Z c h => ((H.D1 n Z).1 c h).1
  have w466947 : ∀ (Z : w990568 n) (K : v827334 G Z), K.w140551 K.P.N fun _ => G.N := fun Z K =>
    (H.w655658 n V G Z K).1 (fun _ => G.N) ((H.w033410 n V G Z).2.2.2.1 (fun _ => G.N) (List.Mem.head _))
  have cN : v978183 e e' K.P.N = K₀.P.N := w306342.v003453 H.D2 H.w033410 he iso.right (w466947 Z K) (w466947 Z₀ K₀) fun x => by
    obtain ⟨c, hc, m⟩ : ∃ c : w289150 n Z.M, w660551 c ∧ Φ x ∈ c.source := ⟨_, Z.w499379 (Φ x), mem_chart_source _ _⟩
    have m₀ : x ∈ (v037707 Φ c).source := ⟨trivial, m⟩
    have t₀ : c (Φ x) ∈ (v037707 Φ c).target := (v037707 Φ c).map_source m₀
    exact ⟨c, w942729 Z c hc, w942729 Z₀ _ (w499379 c hc), m, ((H.w033410 n V G Z).2.2.1 c hc _ (c.map_source m)).2.2.1.trans
      ((H.w033410 n V G Z₀).2.2.1 _ (w499379 c hc) _ t₀).2.2.1.symm⟩
  refine ⟨(H.w442963 K.S K.P K₀.S K₀.P e e' _ _ b' w554061 p p₀ iso f' f₀').1, fun r r₀ b b₀ f f₀ μ μ₀ h => ?_⟩
  obtain ⟨-, -, inv, -⟩ := H.w442963 K.S K.P K₀.S K₀.P e e' r r₀ b b₀ p p₀ iso f f₀
  obtain ⟨-, c2, -, w905775⟩ := H.w455145 K.S K.P K₀.S K₀.P e e' r r₀ b b₀ p p₀ iso f f₀ cN
  obtain rfl : r = r₀ := (H.w442963 K.S K.P K₀.S K₀.P e e' r r₀ b b₀ p p₀ iso f f₀).1
  have k : w645109 μ := fun z => by
    obtain ⟨c, W, a, -⟩ := h (Φ.symm z)
    rw [Φ.apply_symm_apply] at a
    exact ⟨c, W, a⟩
  have k₀ : w645109 μ₀ := fun x => by
    obtain ⟨c, W, -, a⟩ := h x
    exact ⟨_, W, a⟩
  obtain ⟨a1, -, a3, -⟩ := H.K1 n V G Z K μ k
  have w292559 : v978183 e e' (K.w076561 μ) = K₀.w076561 μ₀ := w306342.v003453 H.D2 H.w033410 he iso.right a1 (H.K1 n V G Z₀ K₀ μ₀ k₀).1 fun x => by
    obtain ⟨c, W, ⟨h1, h2, h3⟩, g1, g2, w731638⟩ := h x
    refine ⟨c, w942729 Z c h1, w942729 Z₀ _ g1, h2, ?_⟩
    have u0 : v034485 (w225892 μ₀ (v037707 Φ c) (c (Φ x))) = v034485 (fderiv ℝ W (c (Φ x))) := w731638.self_of_nhds.2
    have u := h3.self_of_nhds.2.trans u0.symm
    have t₀ : c (Φ x) ∈ (v037707 Φ c).target := (v037707 Φ c).map_source g2
    rw [(((H.w033410 n V G Z).2.2.1 c h1 _ (c.map_source h2)).2.2.2.2.2.2.1 μ).1, (((H.w033410 n V G Z₀).2.2.1 _ g1 _ t₀).2.2.2.2.2.2.1 μ₀).1]
    unfold w451715.w076561
    rw [u]
  have w383179 := c2 _ a3
  rw [w905775 w814753] at inv w383179
  have q := w306342.w098801 (w718061 b (K.w076561 μ)) inv
  rw [w383179, w292559] at q
  have v1 := ((H.M0 _).2 (w718061 b (K.w076561 μ)) (w718061 b (K.w076561 μ))).1
  have v2 := ((H.M0 _).2 (w718061 b₀ (K₀.w076561 μ₀)) (w718061 b₀ (K₀.w076561 μ₀))).1
  exact w306342.w339795 (v1.trans (q.symm.trans v2.symm))

end w675311.w776185
