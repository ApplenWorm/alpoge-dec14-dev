module
public import P.M22421
import P.M53852
import P.M90306
import P.M49610

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

theorem w304525 {F : Type} [Field F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ)
    (p : ℕ) [Fact p.Prime] : ∃ (τ : ℍ) (e : (Fin 2 → ZMod p) →+ (W.map σ).toAffine.Point),
      w949631 τ = σ (W.c₄ ^ 3 / W.Δ) ∧ Function.Injective e ∧ (∀ T, p • T = 0 → T ∈ e.range) ∧
      ∀ k v, v ≠ 0 → w709496 k p v τ = w365341 k (σ W.c₄) (σ W.c₆) (σ W.b₂) ((e v).xRep 0) := by
  have hV : (W.map σ).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero σ).2 hΔ
  obtain ⟨Λ, e, ⟨hg₂, hg₃⟩, w588651, he, hr, hx⟩ :=
    w963544 w352910 w247113 (W.map σ) hV p
  let τ : ℍ := ⟨Λ.ω₁ / Λ.ω₂, w588651⟩
  have hd : σ W.Δ = (σ W.c₄ ^ 3 - σ W.c₆ ^ 2) / 1728 := by
    rw [eq_div_iff (by norm_num), mul_comm]
    simpa only [map_mul, map_sub, map_pow, map_ofNat] using congrArg σ W.c_relation
  refine ⟨τ, e, ?_, he, hr, fun k v w573381 => ?_⟩
  · rw [w068197 w793698.2.2.2.1 Λ τ rfl, hg₂, hg₃, WeierstrassCurve.map_c₄,
      WeierstrassCurve.map_c₆, map_div₀, map_pow, hd]
    ring
  · obtain ⟨h₀, h₁, h₂⟩ := w811322 p Λ τ rfl v
    have hP : Λ.weierstrassP (w807012 p Λ v) = (e v).xRep 0 + σ W.b₂ / 12 := by
      rw [hx v w573381, WeierstrassCurve.map_b₂]
      ring
    fin_cases k
    · change w709496 0 p v τ = w365341 0 _ _ _ _
      rw [h₀, hP, hg₂, hg₃]
      simp only [w365341, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆]
      ring
    · change w709496 1 p v τ = w365341 1 _ _ _ _
      rw [h₁, hP, hg₂, hg₃]
      simp only [w365341, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆]
      ring
    · change w709496 2 p v τ = w365341 2 _ _ _ _
      rw [h₂, hP, hg₂, hg₃]
      simp only [w365341, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆]
      ring

end w387988.v622112
