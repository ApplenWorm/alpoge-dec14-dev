import P.M99354
import P.M61738

set_option autoImplicit false

noncomputable section

open Filter Topology UniformSpace Complex
open Matrix hiding vec
open scoped InnerProductSpace

namespace w675311.w776185

theorem w400429 : w623878 → w112862 → w357411 → w036057 → w500002 := by
  intro h v2 v3 w243276 n V _ _ _ G Z₀ B _ _ _ O Z Φ μ 𝓢 hm t₀ ht₀ K₁ r b₁ w681247 v₀
  classical
  obtain ⟨K₀⟩ := (h.w254642 n V G Z₀).1
  obtain ⟨K, rfl⟩ : ∃ K : ∀ t, v827334 G (Z t), K t₀ = K₁ :=
    ⟨Function.update (fun t => (h.w254642 n V G (Z t)).1.some) t₀ K₁, Function.update_self ..⟩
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
  obtain rfl : r = K₀.v857391 := (tr t₀ ht₀ r b₁ w681247).1
  have hb : ∀ t, ∃ b : Fin K₀.v857391 → Completion (K t).S, t ∈ O → (K t).P.w012146 b := by
    intro t
    by_cases ht : t ∈ O
    · obtain ⟨-, b, fr⟩ := (h.w254642 n V G (Z t)).2 (K t)
      have e1 := (tr t ht _ b fr).1
      generalize (K t).v857391 = k at b fr e1
      subst e1
      exact ⟨b, fun _ => fr⟩
    · exact ⟨0, fun h' => absurd h' ht⟩
  choose b' fr' using hb
  obtain ⟨b, rfl, fr⟩ : ∃ b : ∀ t, Fin K₀.v857391 → Completion (K t).S, b t₀ = b₁ ∧ ∀ t ∈ O, (K t).P.w012146 (b t) := by
    refine ⟨Function.update b' t₀ b₁, Function.update_self .., fun t ht => ?_⟩
    by_cases q : t = t₀
    · subst q
      rw [Function.update_self]
      exact w681247
    · rw [Function.update_of_ne q]
      exact fr' t ht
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
  have w := w443008.wt t₀ ht₀ v₀
  rw [hθ t₀ ht₀ v₀] at w
  exact w

end w675311.w776185
