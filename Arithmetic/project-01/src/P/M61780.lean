import P.M42699
set_option autoImplicit false

namespace w341306.w776185
open MvPolynomial Filter Topology Matrix
open scoped InnerProductSpace

theorem w991841 : w211864 → w064238 → w804453 → w099467 → w350400 → w334352 → w525627 := by
  intro w161593 _ gp w597550 hs hc n d r θ h
  obtain ⟨c, c0, hN⟩ := w597550 r
  have inj := (w161593 r).1.1
  refine ⟨c, c0, fun F ξ hF hξ => (map_eq_zero_iff v821038 inj).trans (h.ker F ξ hF hξ), hc n d r θ h, ?_⟩
  intro p Φ ξ η t₀ w611737 w942729 w570637 w219778 pos
  have pos' : 0 < w923969 fun a => v821038 (θ (Φ t₀) (ξ a t₀)) := pos
  obtain ⟨y, on, sp, dt⟩ := (gp _ p fun a => v821038 (θ (Φ t₀) (ξ a t₀))).2.2.2.2.2 pos'
  have le : Submodule.span ℂ (Set.range fun a => v821038 (θ (Φ t₀) (ξ a t₀))) ≤
      (homogeneousSubmodule (Fin n) ℂ d).map (v821038 ∘ₗ θ (Φ t₀)) := Submodule.span_le.2 (by
    rintro _ ⟨a, rfl⟩
    exact ⟨ξ a t₀, (w570637 a).2.self_of_nhds, rfl⟩)
  have ex : ∀ a, ∃ ζ, v821038 (θ (Φ t₀) ζ) = y a := fun a => by
    obtain ⟨ζ, -, e⟩ := le (sp.le (Submodule.subset_span ⟨a, rfl⟩))
    exact ⟨ζ, e⟩
  choose ζ hζ using ex
  obtain rfl : (fun a => v821038 (θ (Φ t₀) (ζ a))) = y := _root_.funext hζ
  have key := fun κ => hs n d r θ h p Φ ξ η t₀ (fun a => θ (Φ t₀) (ζ a)) κ w611737 w942729 w570637 w219778 pos' (fun a => ⟨on.1 a, ζ a, rfl⟩) dt
  refine ⟨key 0 (Finset.sum_nonneg fun a _ => sq_nonneg _), fun m => key _ (hN (θ (Φ t₀) η) p _ ?_ on (sp.ge m))⟩
  obtain ⟨ω, hω, e⟩ := le m
  have e' : θ (Φ t₀) ω = θ (Φ t₀) η := inj e
  rw [← e']
  exact h.nil _ ω ⟨w611737.2.self_of_nhds, w942729⟩ hω

end w341306.w776185
