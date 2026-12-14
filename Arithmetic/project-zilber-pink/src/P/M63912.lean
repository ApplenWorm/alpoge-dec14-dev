import P.M35656

set_option autoImplicit false
noncomputable section
namespace w581521.w260135
open Matrix
open Lie (w059037 Sub)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def w525142 : Prop := w280016 fun F _ 𝔤 _ _ => IsAlgClosed F → ∀ m (ρ : 𝔤 →ₗ⁅F⁆ w427199 m F),
  (∀ x ∈ Submodule.span F {z | ∃ a r : 𝔤, (∀ b, (ρ r * ρ b).trace = 0) ∧ z = ⁅a, r⁆}, IsNilpotent (ρ x)) ∧
  ((∀ r, (∀ b, (ρ r * ρ b).trace = 0) → r = 0) → LieAlgebra.IsKilling F (LieAlgebra.derivedSeries F 𝔤 1) ∧
    IsCompl (LieAlgebra.derivedSeries F 𝔤 1) (LieAlgebra.center F 𝔤))
structure Loc {n : ℕ} (L : w148367 n) (ι : Type) [Fintype ι] [DecidableEq ι] (c₀ : ℕ) {K : Type} [Field K]
    (O : ValuationSubring K) (β : K) (U : w943200 n K) where
  Z : w943200 n K
  𝔢 : w943200 n K
  𝔰 : w943200 n K
  e : Fin n → w427199 n K
  ρ : w295602 n K →ₗ[K] Matrix ι ι K
  Γ : Subgroup (GL (Fin n) K × GL ι K)
  w720096 : w475863 L c₀ Z 𝔢 U 𝔰
  tor : v261831 L O β Z 𝔰 e
  w317477 : β ∈ O ∧ w055914 L O β 𝔢
  rep : Set.InjOn ρ U ∧ ∀ x ∈ U, (∀ x' ∈ U, ρ (w059037 L K x x') = ρ x * ρ x' - ρ x' * ρ x) ∧ (w231743 O x → w853093 O (β • ρ x)) ∧
    ((∀ a ∈ U, w853093 O (ρ a) → (ρ x * ρ a).trace ∈ O) → w853093 O (β • ρ x))
  grp : ∀ γ ∈ Γ, w853093 O γ.1.1 ∧ w853093 O γ.2.1 ∧ ∀ x ∈ U, γ.1.1 *ᵥ x ∈ U ∧ (x ∈ 𝔰 ⊔ 𝔢 → γ.1.1 *ᵥ x ∈ 𝔰 ⊔ 𝔢) ∧
    γ.2.1 * ρ x = ρ (γ.1.1 *ᵥ x) * γ.2.1
def Loc.w591806 {n : ℕ} {L : w148367 n} {ι : Type} [Fintype ι] [DecidableEq ι] {c₀ : ℕ} {K : Type} [Field K]
    {O : ValuationSubring K} {β : K} {U : w943200 n K} (d : Loc L ι c₀ O β U) : Prop :=
  ∀ Γ' ≤ d.Γ, Γ'.relIndex d.Γ ≠ 0 → Γ'.relIndex d.Γ ≤ Fintype.card ι →
    (∃ π : K, π ≠ 0 ∧ ∀ γ ∈ d.Γ, w853093 O (π⁻¹ • (γ.2.1 - 1)) → γ ∈ Γ') →
    ∀ x ∈ U, w853093 O (d.ρ x) → β • d.ρ x ∈ Submodule.span O ((·.2.1) '' (Γ' : Set (GL (Fin n) K × GL ι K)))
def w001338 : Prop := ∀ n (L : w148367 n) (ι : Type) [Fintype ι] [DecidableEq ι] (c₀ : ℕ), (w715738 L).Nonempty → ∃ c : ℕ,
  ∀ (O : ValuationSubring ℂ) β U (d : Loc L ι c₀ O β U), d.w591806 → w055914 L O ((c.factorial * β) ^ c) U

end w581521.w260135
