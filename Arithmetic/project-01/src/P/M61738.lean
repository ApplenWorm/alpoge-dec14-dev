import P.M62199

set_option autoImplicit false

noncomputable section

open Filter Topology UniformSpace Complex
open Matrix hiding vec
open scoped InnerProductSpace

namespace w675311.w776185

namespace w032855

theorem mono {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] {n r : ℕ} {O : Set B}
    {θ : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ} {H H' : B → Set (B → Fin r → ℂ)} (h : w467075 n r O θ H)
    (hs : ∀ s ∈ O, H' s ⊆ H s) : w467075 n r O θ H' := by
  refine ⟨h.isOpen, h.comm, h.nil, h.w779923, fun s hO => ?_⟩
  obtain ⟨C, A, Y, h1, h2, h3, h4, h5, w911673⟩ := h.frame s hO
  exact ⟨C, A, Y, h1, h2, h3, h4, h5, fun Ω w976298 => w911673 Ω (hs s hO w976298)⟩

theorem w033662 {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : w451715 n V) (a : ℂ)
    (X Y Z : E n →L[ℝ] E n) (h : v034485 Z = a • v034485 X + v034485 Y) : G.w076561 Z = a • G.w076561 X + G.w076561 Y := by
  unfold w451715.w076561
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : w833574 j ∘L v034485 Z = a • (w833574 j ∘L v034485 X) + w833574 j ∘L v034485 Y := by
    rw [h]
    exact ContinuousLinearMap.ext fun y => rfl
  rw [this, map_add, map_smul, add_mul, smul_mul_assoc]

theorem w560129 {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] (P : w189363 S) : P.T ∈ P.v784864 := by
  have h : ∀ y ∈ ({P.N, P.L, P.Λ} : Set (S →L[ℂ] S)), y ∈ P.v784864 := fun y hy => Algebra.subset_adjoin hy
  exact P.v784864.add_mem (h _ (by simp)) (P.v784864.smul_mem (P.v784864.sub_mem (h _ (by simp)) (h _ (by simp))) _)

theorem w082931 {B F : Type} [AddCommGroup B] [Module ℂ B] [AddCommGroup F] [Module ℂ F] (f : B → F)
    (h : ∀ (a : ℂ) v w, f (a • v + w) = a • f v + f w) : ∃ l : B →ₗ[ℂ] F, ∀ v, l v = f v := by
  have h0 : f 0 = 0 := by
    have := h 1 0 0
    simpa using this
  refine ⟨⟨⟨f, fun v w => ?_⟩, fun a v => ?_⟩, fun _ => rfl⟩
  · simpa using h 1 v w
  · simpa [h0] using h a v 0

theorem w519778 {B S : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    {r : ℕ} (b : Fin r → Completion S) (f : B → S) (t : B) (h : DifferentiableAt ℂ f t) :
    DifferentiableAt ℂ (fun t => co b (f t : Completion S)) t := by
  refine differentiableAt_pi.2 fun i => ?_
  exact ((innerSL ℂ (b i)).comp (Completion.toComplL : S →L[ℂ] Completion S)).differentiableAt.comp t h

theorem w811128 {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {r : ℕ} (b : Fin r → Completion S) (c : ℂ)
    (s : S) : co b ((c • s : S) : Completion S) = c • co b (s : Completion S) := by
  funext i
  simp [co, Completion.coe_smul, inner_smul_right]

end w032855

theorem w409862 : w623878 → w112862 → w357411 → w589592 → w036057 := by
  intro h v2 v3 w490815 n V _ _ _ G Z₀ K₀ B _ _ _ O Z K Φ μ 𝓢 hm
  have hV := h.w844658 n Z₀ B O Z Φ μ 𝓢 hm
  have he : ∀ t, ∃ e : (K t).S →L[ℂ] K₀.S, ∀ ht : t ∈ O, w714790 K₀ (K t) (Φ ⟨t, ht⟩) e := by
    intro t
    by_cases ht : t ∈ O
    · obtain ⟨e, he, -⟩ := h.w260135 n V G (Z t) (K t) Z₀ K₀ (Φ ⟨t, ht⟩) (hV ⟨t, ht⟩).1
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h' => absurd h' ht⟩
  have w681963 : ∀ t, ∃ e : K₀.S →L[ℂ] (K t).S, ∀ ht : t ∈ O, w714790 (K t) K₀ (Φ ⟨t, ht⟩).symm e := by
    intro t
    by_cases ht : t ∈ O
    · obtain ⟨e, he, -⟩ := h.w260135 n V G Z₀ K₀ (Z t) (K t) (Φ ⟨t, ht⟩).symm
        ((h.w047994 n Z₀ (Z t) (Φ ⟨t, ht⟩)).1 (hV ⟨t, ht⟩).1).1
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h' => absurd h' ht⟩
  choose e he using he
  choose e' w681963 using w681963
  have hp : ∀ t : O, w714790 K₀ (K t) (Φ t) (e t) ∧ w714790 (K t) K₀ (Φ t).symm (e' t) := fun t => ⟨he t t.2, w681963 t t.2⟩
  have w794211 : ∀ t, (K t).P.w652286 := fun t => ((h.w254642 n V G (Z t)).2 (K t)).1
  obtain ⟨w702665, b₀, w636983⟩ := (h.w254642 n V G Z₀).2 K₀
  have iso : ∀ t ∈ O, (K t).P.v991277 K₀.P (e t) (e' t) := fun t ht =>
    (h.w645496 n V G (Z t) (K t) Z₀ K₀ (Φ ⟨t, ht⟩) (hV ⟨t, ht⟩).1 (e t) (e' t) (he t ht) (w681963 t ht)).1
  have tr := fun t (ht : t ∈ O) (r : ℕ) (b : Fin r → Completion (K t).S) (fr : (K t).P.w012146 b) =>
    h.w442963 (K t).S (K t).P K₀.S K₀.P (e t) (e' t) r K₀.v857391 b b₀ (w794211 t) w702665 (iso t ht) fr w636983
  have w076561 := fun t (ht : t ∈ O) v => h.K1 n V G (Z t) (K t) (μ t v) ((hV ⟨t, ht⟩).2.1 v)
  refine ⟨fun t ht => ⟨?_, (hV ⟨t, ht⟩).2.1⟩, fun r b fr => ?_⟩
  · obtain ⟨-, b, fr⟩ := (h.w254642 n V G (Z t)).2 (K t)
    exact (tr t ht _ b fr).1
  have hx : ∀ t, ∃ l : B →ₗ[ℂ] (K t).S →L[ℂ] (K t).S, t ∈ O → ∀ v, l v = (K t).w076561 (μ t v) := by
    intro t
    by_cases ht : t ∈ O
    · obtain ⟨l, hl⟩ := w032855.w082931 (fun v => (K t).w076561 (μ t v)) fun a v w => by
        refine (h.w655658 n V G (Z t) (K t)).2.1 _ _ fun s x => ?_
        have h1 := (w076561 t ht v).1 s x
        have h2 := (w076561 t ht w).1 s x
        have h3 := w032855.w033662 G a _ _ _ ((hV ⟨t, ht⟩).2.2 a v w x)
        dsimp only at h1 h2 h3 ⊢
        rw [h3, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, map_add, map_smul, Pi.add_apply,
          Pi.smul_apply, h1, h2, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h' => absurd h' ht⟩
  choose l hl using hx
  have hθ : ∀ t ∈ O, ∀ v, (w718061 (b t) ∘ₗ l t) v = w718061 (b t) ((K t).w076561 (μ t v)) := fun t ht v => by
    rw [LinearMap.comp_apply, hl t ht v]
  refine ⟨fun t => w718061 (b t) ∘ₗ l t, hθ, ?_⟩
  rcases O.eq_empty_or_nonempty with hO | ⟨t₀, ht₀⟩
  · have no : ∀ t, t ∉ O := fun t => by simp [hO]
    exact ⟨hm.isOpen, fun t ht => absurd ht (no t), fun t ht => absurd ht (no t), fun t ht => absurd ht (no t),
      fun t ht => absurd ht (no t)⟩
  obtain rfl : r = K₀.v857391 := (tr t₀ ht₀ r (b t₀) (fr t₀ ht₀)).1
  have w002935 : w191493 O (fun t => (K t).P) (fun t v => (K t).w076561 (μ t v)) (fun t v => (K t).w128196 (μ t v)) K₀.P e e' :=
    ⟨hm.isOpen, w702665, fun t _ => w794211 t, iso,
      fun t ht => h.w239012 n V G (Z t) (K t) Z₀ K₀ (Φ ⟨t, ht⟩) (hV ⟨t, ht⟩).1 (e t) (e' t) (he t ht) (w681963 t ht) (hm.cls ⟨t, ht⟩),
      v2 n V G Z₀ K₀ B O Z K Φ μ 𝓢 e e' hm hp, fun t ht v => (w076561 t ht v).2.2.2.1, fun t ht v => (w076561 t ht v).2.2.2.2.1,
      v3 n V G Z₀ K₀ B O Z K Φ μ 𝓢 e e' hm hp⟩
  have w443008 := h.w959108 B K₀.S K₀.P O (fun t => (K t).S) (fun t => (K t).P) (fun t v => (K t).w076561 (μ t v))
    (fun t v => (K t).w128196 (μ t v)) e e' K₀.v857391 b b₀ w002935 fr w636983 (fun t => w718061 (b t) ∘ₗ l t) hθ fun s hs =>
      ⟨‖LinearMap.toContinuousLinearMap (l s)‖, fun v => by
        have := (LinearMap.toContinuousLinearMap (l s)).le_opNorm v
        rwa [LinearMap.coe_toContinuousLinearMap', hl s hs v] at this⟩
  refine w032855.mono (h.w945029 B n K₀.v857391 O _ _ _ _ w443008) ?_
  rintro s hs x ⟨Ω, w976298, rfl⟩
  have top := fun t (ht : t ∈ O) => h.w774718 n V G (Z t) (K t) (Ω t) (hm.top Ω w976298 t ht)
  have hO : ∀ᶠ t in 𝓝 s, t ∈ O := hm.isOpen.mem_nhds hs
  refine ⟨hO.mono fun t ht => ?_, hO.mono fun t ht => ?_⟩
  · have h1 := ((h.w399263 (K t).S (K t).P (w794211 t) _ (b t) (fr t ht)).2.2.1 _ (w032855.w560129 (K t).P)).2
      (((K t).top (Ω t) : (K t).S) : Completion (K t).S)
    have h2 : (K t).P.T.completion (((K t).top (Ω t) : (K t).S) : Completion (K t).S) =
        (((n : ℂ) • (K t).top (Ω t) : (K t).S) : Completion (K t).S) := by
      rw [← (top t ht).2.2.2.1]
      simp
    rw [h2, w032855.w811128] at h1
    exact h1.symm
  · have w494166 : O ∈ 𝓝 t := hm.isOpen.mem_nhds ht
    have h1 := w032855.w519778 b₀ _ t ((w490815 n V G Z₀ K₀ B O Z K Φ μ 𝓢 e e' hm hp Ω w976298).differentiableAt w494166)
    refine h1.congr_of_eventuallyEq (Filter.eventually_of_mem w494166 fun u hu => ?_)
    exact ((tr u hu _ (b u) (fr u hu)).2.2.2.2.1 _ (top u hu).2.1).symm

end w675311.w776185
