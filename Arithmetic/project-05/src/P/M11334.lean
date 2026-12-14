module
public import Mathlib

@[expose] public section

noncomputable section
namespace w387988.w607049

theorem w902966 {E L : Type} [Field E] [Field L] [Algebra E L] {d : ℕ}
    (Θ : Fin d → Derivation E L L)
    (hΘ : ∀ D : Derivation E L L, ∃ a : Fin d → L, ∀ m, D m = ∑ j, a j * Θ j m) :
    Function.Injective (LinearMap.pi fun j => (Θ j).liftKaehlerDifferential) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h0 : ∀ j, (Θ j).liftKaehlerDifferential x = 0 := fun j => congrFun hx j
  refine (Module.forall_dual_apply_eq_zero_iff L x).mp fun f => ?_
  obtain ⟨a, ha⟩ := hΘ (f.compDer (KaehlerDifferential.D E L))
  have hD : f.compDer (KaehlerDifferential.D E L) = ∑ j, a j • Θ j := by
    ext m
    simp [ha m]
  have hf : f = (KaehlerDifferential.linearMapEquivDerivation E L).symm (∑ j, a j • Θ j) := by
    rw [← hD]
    exact ((KaehlerDifferential.linearMapEquivDerivation E L).symm_apply_apply f).symm
  rw [hf, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_smul, LinearMap.smul_apply]
  change a j • (Θ j).liftKaehlerDifferential x = 0
  rw [h0, smul_zero]

theorem w936229 {E L : Type} [Field E] [Field L] [Algebra E L] {d : ℕ}
    (Θ : Fin d → Derivation E L L)
    (hΘ : ∀ D : Derivation E L L, ∃ a : Fin d → L, ∀ m, D m = ∑ j, a j * Θ j m)
    (η : Fin d → KaehlerDifferential E L)
    (hη : ∀ i j, (Θ j).liftKaehlerDifferential (η i) = if i = j then 1 else 0) :
    Module.finrank L (KaehlerDifferential E L) = d := by
  set π : KaehlerDifferential E L →ₗ[L] (Fin d → L) :=
    LinearMap.pi fun j => (Θ j).liftKaehlerDifferential with hπ
  have hsurj : Function.Surjective π := by
    intro v
    refine ⟨∑ i, v i • η i, funext fun j => ?_⟩
    simp [hπ, map_sum, hη]
  have e := LinearEquiv.ofBijective π ⟨w902966 Θ hΘ, hsurj⟩
  rw [e.finrank_eq, Module.finrank_fin_fun]

end w387988.w607049
