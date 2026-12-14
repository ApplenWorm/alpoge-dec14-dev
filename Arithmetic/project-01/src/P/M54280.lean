import P.M20449
import P.M74879

noncomputable section
open Filter Topology
open w341306 w341306.w776185

namespace w675311.w776185

theorem w673787 : v285448 → w875126 := by
  intro _ n a Z Γ Y π Ω v
  have ex : ∀ (c : w289150 n Z.M) y, π y ∈ c.source → ∃ c', y ∈ c'.source ∧ w938593 π c' c := fun c y m => w926680.w758238 (v.w667821 y) (mem_chart_source _ y) m
  have fb := fun x => w926680.v892529 (π := π) (x := x) v.w258717.1 (v.w258717.2 x).1 (fun y e => (v.pow y).trans (congrArg Γ e)) (v.bij x)
  have ho : ∀ c' (c : w289150 n Z.M), w938593 π c' c → w660551 c → w660551 c' := fun c' c h k y₀ y m => by
    obtain ⟨p, q⟩ := k (π y₀) (π y) ⟨(h y m.1).1, (v.w667821 y₀ y m.2).1⟩
    rw [← (h y m.1).2] at p
    rw [← (v.w667821 y₀ y m.2).2] at q
    exact ⟨p.congr_of_eventuallyEq (w926680.v951689 h (v.w667821 y₀) m.1 m.2), q.congr_of_eventuallyEq (w926680.v951689 (v.w667821 y₀) h m.2 m.1)⟩
  have tg : ∀ c' (c : w289150 n Z.M), w938593 π c' c → ∀ z ∈ c'.target, z ∈ c.target ∧ π (c'.symm z) = c.symm z ∧ toP c' z = toP c z ∧ w255332 c' z = w255332 c z := fun c' c h z m => by
    obtain ⟨p, q⟩ := w926680.v758432 h m
    have a1 := (w926680.v951689 h (v.w667821 _) (c'.map_target m) (mem_chart_source _ _)).fderiv_eq (𝕜 := ℝ)
    have a2 := (w926680.v951689 (v.w667821 _) h (mem_chart_source _ _) (c'.map_target m)).fderiv_eq (𝕜 := ℝ)
    rw [c'.right_inv m] at a1
    refine ⟨p, q, ?_, ?_⟩
    · rw [toP, toP, ← q]
      exact a1
    · rw [w255332, w255332, ← q, ← (v.w667821 _ _ (mem_chart_source _ (c'.symm z))).2]
      exact a2
  have nb : ∀ (c' : w289150 n Y.M), ∀ y ∈ c'.source, ∀ᶠ z in 𝓝 (c' y), z ∈ c'.target := fun c' y m => c'.open_target.mem_nhds (c'.map_source m)
  have li : ∀ c' (c : w289150 n Z.M), w938593 π c' c → ∀ μ W W', ∀ y ∈ c'.source, W' =ᶠ[𝓝 (c' y)] W → v113175 μ c W (π y) → v113175 (μ ∘ π) c' W' y := fun c' c h μ W W' y m e k => by
    refine ⟨ho c' c h k.1, m, ?_⟩
    have w := k.2.2
    rw [← (h y m).2] at w
    filter_upwards [w, nb c' y m, e.eventuallyEq_nhds] with z p q r
    obtain ⟨-, t1, t2, w823203⟩ := tg c' c h z q
    refine ⟨p.1.congr_of_eventuallyEq r, ?_⟩
    rw [r.fderiv_eq, ← p.2, w225892, w225892, t2, w823203, Function.comp_apply, t1]
  refine ⟨continuous_iff_continuousAt.2 fun y => w926680.v046139 (v.w667821 y) (mem_chart_source _ y), fun x => (fb x).elim fun f p => ⟨f ⟨0, v.w258717.1⟩, p.1 (Set.mem_univ _)⟩, ex,
    fun c' c h => ⟨ho c' c h, tg c' c h, fun μ W y m => li c' c h μ W W y m EventuallyEq.rfl⟩, fun μ => ⟨fun k y => ?_, fun ⟨w, k⟩ => ⟨w ∘ π, fun y => ?_⟩, fun k y => ?_⟩,
    fun c x m => w926680.w364208 fb (ex c) m⟩
  · obtain ⟨c, W, p⟩ := k (π y)
    obtain ⟨c', m, h⟩ := ex c y p.2.1
    exact ⟨c', W, li c' c h μ W W y m EventuallyEq.rfl p⟩
  · obtain ⟨c, p⟩ := k (π y)
    obtain ⟨c', m, h⟩ := ex c y p.2.1
    refine ⟨c', li c' c h μ _ _ y m ((nb c' y m).mono fun z q => ?_) p⟩
    obtain ⟨-, t1, -, w823203⟩ := tg c' c h z q
    rw [w996800, w996800, w823203, Function.comp_apply, t1]
  · obtain ⟨c, W, θ, φ, p, q, r⟩ := k (π y)
    obtain ⟨c', m, h⟩ := ex c y p.2.1
    have e : ∀ᶠ z in 𝓝 (c' y), w646849 Y.g c' z = w646849 Z.g c z := (nb c' y m).mono fun z u => by
      obtain ⟨-, t1, t2, -⟩ := tg c' c h z u
      rw [w646849, w646849, t2, v.g, t1]
    rw [← (h y m).2] at q r
    refine ⟨c', W, θ, φ, li c' c h μ W W y m EventuallyEq.rfl p, (e.and q).mono fun z u => ?_, (e.and r).mono fun z u => ?_⟩
    · rw [u.1]
      exact u.2
    · rw [u.1]
      exact u.2

end w675311.w776185
