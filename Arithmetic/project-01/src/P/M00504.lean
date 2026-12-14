import P.M21129

set_option autoImplicit false
noncomputable section
open UniformSpace
open Matrix hiding vec
open w341306 w341306.w776185
namespace w675311.w776185
theorem w772033 : w012867 → w036057 → w938512 → w605949 → w821432 → w604217 := by
  rintro of w243276 w855738 w161593 w097175 n N d J _ θ ⟨m, Γ, Z, ε, K, hθ⟩ k a b U G w002935 s hs
  have h := fun t ht => hθ (G t) (w855738 n N k d a b J U G w002935 t ht)
  have pj : ∀ t ∈ U, v547096 d (G t) (Z (G t)) (ε (G t)) := fun t ht => (h t ht).1
  obtain ⟨O, w232236, w182991, Φ, μ', mt, w938861⟩ := w097175 n N k d a b J U G (fun t => Z (G t)) (fun t => ε (G t)) w002935 pj s hs
  obtain ⟨rk, hig⟩ := w243276 n (Fin m → ℂ) Γ (Z (G s)) (K (G s)) (E k) O (fun t => Z (G t)) (fun t => K (G t)) Φ μ' ∅ mt
  generalize (K (G s)).v857391 = r at rk
  have ex : ∀ t, ∃ β : Fin r → Completion (K (G t)).S, t ∈ O → ∃ ι : EuclideanSpace ℂ (Fin r × Fin r) →ₗᵢ[ℂ] w807669, (K (G t)).P.w012146 β ∧
      ∀ ξ μ, w473805 d (G t) ξ (ε (G t)) μ → θ (G t) ξ = ((√(r : ℝ) : ℝ) : ℂ)⁻¹ • ι (v821038 (w718061 β ((K (G t)).w076561 μ))) := fun t => by
    by_cases ht : t ∈ O
    · obtain ⟨β, p⟩ := (h t (w182991 ht)).2 r (rk t ht).1
      exact ⟨β, fun _ => p⟩
    · exact ⟨fun _ => 0, fun x => absurd x ht⟩
  choose β hβ using ex
  obtain ⟨θ', e, hi⟩ := hig r β fun t ht => (hβ t ht).elim fun _ p => p.1
  refine ⟨r, O, θ', _, w232236, hi, fun t ht v w => ?_⟩
  obtain ⟨ι, fr, hι⟩ := hβ t ht
  have key : ∀ v, w456816 d θ G t v = ((√(r : ℝ) : ℝ) : ℂ)⁻¹ • ι (v821038 (θ' t v)) := fun v => by
    obtain ⟨μ, hμ⟩ := (w161593.2 n N k d a b J U G (fun t => Z (G t)) (fun t => ε (G t)) w002935 pj t (w182991 ht) v).1
    have c := (of n _ Γ _ (K (G t)) r (β t) fr _ μ ((rk t ht).2 v) ((w161593.1 n N d J _ _ _ _ (pj t (w182991 ht))).2.2 μ hμ).1).2.1 (w938861 t ht v μ hμ)
    rw [(e t ht v).trans c]
    exact hι _ μ hμ
  rw [key, key, inner_smul_left, inner_smul_right, ι.inner_map_map, ← mul_assoc, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg r), Complex.ofReal_natCast]
end w675311.w776185
