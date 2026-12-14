import P.M99922

set_option autoImplicit false
noncomputable section
namespace w399838.v683949
open w581521 w693945 w764516 Matrix
variable (S : w911996)
structure w860522 {D D' : w063846} (𝒰 : Set (w508236 D'.n)) (R : ℕ) (α : w209888.w271790 D D') : Prop where
  hom : D.Hom D' α ∧ ∃ U₀, Top.w488272 D' U₀ ∧ (∀ a, α *ᵥ a ∈ U₀) ∧ (∃ N ≤ R, D'.v699124 U₀ N) ∧ ∀ γ ∈ D'.w499190 3,
    D'.Sub (U₀.map (w430843 γ).mulVecLin) → w234091.w591806 (U₀.map (w430843 γ).mulVecLin) (R * R ^ 2) → U₀.map (w430843 γ).mulVecLin ∈ 𝒰
  w833574 : w094225 D' R ∧ w365036 D' R
  ht : w597595 R (w014535 S D D' α) ∧ w597595 R (w828467 S D')
def w983103 : Prop := ∀ (D : w063846) R R' (ι : Type) [Fintype ι] (E : ι → w063846) (α : ∀ j, w209888.w271790 D (E j)) (β : ∀ j, w209888.w271790 (E j) D) (𝒰 : ∀ j, Set (w508236 (E j).n)),
  w524132 R → R ≤ R' → D.n ≤ R → Fintype.card ι ≤ R → (∀ j, w860522 S (𝒰 j) R (α j) ∧ w599178 R (β j) ∧ ∀ W ∈ 𝒰 j, w597595 R' (w778508 S (E j) W) ∧ ∀ j', ∀ W' ∈ 𝒰 j',
    w597595 R' (w981233 S (E j) (E j') W W')) → (∀ U y, w581521.E.w767836 D U y → Minimal (fun V => D.v970510 V y ∧ V ≠ ⊥) U → ∀ a ∈ U,
      ∑ j, β j *ᵥ α j *ᵥ a = a) → w597595 (A 99 R') (w453021 S D)
end w399838.v683949
