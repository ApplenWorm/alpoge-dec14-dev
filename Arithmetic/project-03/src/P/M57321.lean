module
public import P.M18511

@[expose] public section

namespace w439130.w611278

open KaehlerDifferential

private theorem w393647 {g : ℕ} {L₁ E₁ L₂ E₂ : Type} [Field L₁] [Field E₁]
    [Algebra L₁ E₁] [Field L₂] [Field E₂] [Algebra L₂ E₂] (γ : L₁ ≃+* L₂) (Γ : E₁ ≃+* E₂)
    (hΓ : ∀ a, Γ (algebraMap L₁ E₁ a) = algebraMap L₂ E₂ (γ a)) :
    ∃ f : ⋀[E₁]^g Ω[E₁⁄L₁] → ⋀[E₂]^g Ω[E₂⁄L₂],
      (∀ (a : E₁) x, f (a • x) = Γ a • f x) ∧
      ∀ u : Fin g → E₁, f (exteriorPower.ιMulti E₁ g fun j => D L₁ E₁ (u j)) =
        exteriorPower.ιMulti E₂ g fun j => D L₂ E₂ (Γ (u j)) := by
  let _ : Module E₁ Ω[E₂⁄L₂] := Module.compHom _ (Γ : E₁ →+* E₂)
  let _ : Module L₁ Ω[E₂⁄L₂] := Module.compHom _ ((Γ : E₁ →+* E₂).comp (algebraMap L₁ E₁))
  have : IsScalarTower L₁ E₁ Ω[E₂⁄L₂] := ⟨fun c a ω => by
    change Γ (c • a) • ω = Γ (algebraMap L₁ E₁ c) • Γ a • ω
    rw [Algebra.smul_def, map_mul, mul_smul]⟩
  let d : Derivation L₁ E₁ Ω[E₂⁄L₂] := Derivation.mk'
    { toFun := fun x => D L₂ E₂ (Γ x)
      map_add' := fun x y => by simp only [map_add]
      map_smul' := fun c x => by
        change D L₂ E₂ (Γ (c • x)) = Γ (algebraMap L₁ E₁ c) • D L₂ E₂ (Γ x)
        rw [Algebra.smul_def, map_mul, hΓ, ← Algebra.smul_def, Derivation.map_smul,
          algebraMap_smul] }
    (fun a b => by
      change D L₂ E₂ (Γ (a * b)) = Γ a • D L₂ E₂ (Γ b) + Γ b • D L₂ E₂ (Γ a)
      rw [map_mul, Derivation.leibniz])
  let T := d.liftKaehlerDifferential
  have hT : ∀ x, T (D L₁ E₁ x) = D L₂ E₂ (Γ x) := fun x =>
    d.liftKaehlerDifferential_comp_D x
  let _ : Module E₁ (⋀[E₂]^g Ω[E₂⁄L₂]) := Module.compHom _ (Γ : E₁ →+* E₂)
  have hu : ∀ [DecidableEq (Fin g)] (v : Fin g → Ω[E₁⁄L₁]) (i : Fin g) (x : Ω[E₁⁄L₁]),
      (fun j => T (Function.update v i x j)) = Function.update (fun j => T (v j)) i (T x) :=
    fun v i x => funext fun j => Function.apply_update (fun _ => T) v i x j
  let A : Ω[E₁⁄L₁] [⋀^Fin g]→ₗ[E₁] ⋀[E₂]^g Ω[E₂⁄L₂] :=
    { toFun := fun v => exteriorPower.ιMulti E₂ g fun j => T (v j)
      map_update_add' := fun v i x y => by
        rw [hu, hu, hu, map_add, AlternatingMap.map_update_add]
      map_update_smul' := fun v i c x => by
        rw [hu, hu, LinearMap.map_smul]
        exact (exteriorPower.ιMulti E₂ g).map_update_smul _ i (Γ c) _
      map_eq_zero_of_eq' := fun v i j w573381 hij =>
        (exteriorPower.ιMulti E₂ g).map_eq_zero_of_eq _ (congrArg T w573381) hij }
  refine ⟨fun x => exteriorPower.alternatingMapLinearEquiv A x, fun a x => ?_, fun u => ?_⟩
  · exact LinearMap.map_smul _ a x
  · simp only [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    change (exteriorPower.ιMulti E₂ g fun j => T (D L₁ E₁ (u j))) = _
    simp only [hT]

theorem w930532 : w112911 := by
  intro g L E' _ _ _ γ Γ hΓ m m' n n' e hn hnc hn' w235821 hm
  obtain ⟨f, w239453, hι⟩ := w393647 (g := g) γ Γ hΓ
  have key : ∀ p q : w219925 L E' g, (∀ j, (q.coord j : E') = Γ (p.coord j)) →
      (q.coeff : E') = Γ p.coeff → f p.v489398 = q.v489398 := by
    intro p q hc hf
    rw [w219925.v489398, w219925.v489398, w239453, hι, hf]
    simp only [hc]
  calc n.v489398 = f m.v489398 := (key m n hn hnc).symm
    _ = f (e • m'.v489398) := by rw [hm]
    _ = Γ e • n'.v489398 := by rw [w239453, key m' n' hn' w235821]

end w439130.w611278
