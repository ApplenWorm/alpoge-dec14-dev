module

public import P.M70825

@[expose] public section

namespace w920300.w620515

variable {G : Type*} [Group G]

theorem w470657 {H H' : Subgroup G} (h : H ≤ H') : w905217 H' ≤ w905217 H :=
  fun f hf x hx g => hf x (h hx) g

theorem w578551 (H₁ H₂ : Subgroup G) :
    w905217 H₁ ⊓ w905217 H₂ = w905217 (H₁ ⊔ H₂) := by
  ext f
  rw [Submodule.mem_inf]
  constructor
  · rintro ⟨h₁, h₂⟩ h hh g
    let S : Subgroup G :=
      { carrier := {h | ∀ g, f (h * g) = f g}
        mul_mem' := fun {a b} ha hb g => by rw [mul_assoc, ha, hb]
        one_mem' := fun g => by rw [one_mul]
        inv_mem' := fun {a} ha g => by rw [← ha (a⁻¹ * g), mul_inv_cancel_left] }
    have hS : H₁ ⊔ H₂ ≤ S := sup_le (fun x hx => h₁ x hx) (fun x hx => h₂ x hx)
    exact hS hh g
  · intro hf
    exact ⟨w470657 le_sup_left hf, w470657 le_sup_right hf⟩

theorem w721273 (H : Subgroup G) (g : G) : ∀ f ∈ w905217 H, w001676 g f ∈ w905217 H := by
  intro f hf h hh x
  show f (h * x * g) = f (x * g)
  rw [mul_assoc]
  exact hf h hh _

theorem w300955 (H : Subgroup G) {f : G → ℂ} (hf : ∀ x, w001676 x f = f) :
    f ∈ w905217 H := by
  intro h _ g
  have h1 : f (g * (g⁻¹ * h * g)) = f g := congrFun (hf _) g
  simpa [mul_assoc] using h1

theorem w404332 {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
    [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] :
    w229611 L M ≤ w229611 K M := by
  intro σ hσ
  show ∀ x : K, σ (algebraMap K M x) = algebraMap K M x
  intro x
  rw [IsScalarTower.algebraMap_apply K L M]
  exact hσ _

theorem w044374 {M₀ M : Type} [Field M₀] [NumberField M₀] [Field M] [NumberField M]
    [Algebra M₀ M] (K : IntermediateField ℚ M₀) : w229611 K M = w898837 K M := by
  ext σ
  exact ⟨fun h x hx => h ⟨x, hx⟩, fun h x => h x x.2⟩

end w920300.w620515
