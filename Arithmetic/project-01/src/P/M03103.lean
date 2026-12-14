import P.M90018

set_option autoImplicit false
noncomputable section
namespace w872523
open Matrix Module
open w810138 (w300491 w654877)
open w810138.w645496 (w870640)
open w299695 (w524132)
open Fintype (card)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {Γ ι κ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (L : w911996 Γ ι) (L' : w911996 Γ κ)
def w254213 (X : ℕ) : Prop := ∃ N, 0 < N ∧ N ≤ X ∧ ∀ a ∈ Hom L L' ⊤, w310676 a 1 → ∃ a' ∈ Hom L' L ⊤, a' * a = N • 1
def w956790 (Δ : Subgroup Γ) : Prop := ∃ n, ∀ s, w293067 n (L.ρ s) = 1 → s ∈ Δ
def w678714 (c D : ℕ) : Prop := ∀ Δ, w956790 L Δ → ∀ n : ℕ+, ∃ N, 0 < N ∧ N ≤ (D * Δ.index + 2) ^ c ∧
  ∀ φ : Matrix ι ι (ZMod n), ∃ l : List Δ, N • φ = (l.map fun s => w293067 n (L.ρ s)).sum
def w816164 (M : ℕ) : Prop := ∀ (n : ℕ+) (a : Matrix ι ι (ZMod n)), a.det = 1 → (∃ Y : Matrix ι ι (ZMod n), a = 1 + M • Y) →
  ∃ s ∈ commutator Γ, w293067 n (L.ρ s) = a
def w442154 (D : ℕ) : Prop := ∀ n : ℕ+, (n : ℕ).totient ≤ D * Nat.card (Set.range fun s => (w293067 n (L.ρ s)).det)
def v167553 (X : ℕ) : Prop := ∀ n : ℕ+, Nat.card (GL ι (ZMod n)) ≤ X * Nat.card (Set.range fun s => w293067 n (L.ρ s))
end

def w942839 : Prop := v033979 fun L L' => ∀ χ N, w704041 χ L → Proj (Hom (L.v078602 L') (L.v078602 L') ⊤) N → w254213 L L' N
def w823793 : Prop := ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] (a : Matrix κ ι ℤ),
  (∀ (n : ℕ+) p, v930430 (ZMod n) a *ᵥ p = 0 → p = 0) → w310676 a 1
def w397009 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (j j' : Matrix ι ι ℝ) E, j * j = -1 → j' * j' = -1 →
  v209832 j E → v209832 j' E → w431114 j = w431114 j' → IsLieAbelian (w431114 j) → j = j'
def w904720 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] g Λ (P P' : Matrix (Fin g) ι ℂ) j j', v359387 Λ P j →
  v359387 Λ P' j' → j * j = -1 ∧ (IsLieAbelian (w431114 j) → IsLieAbelian (w431114 j'))
def w511160 : Prop := One fun {Γ ι} _ _ _ L => ∀ χ E, v601406 χ L E → ∃ (L' : w911996 Γ ι) (E' : _) (t : ℕ), L'.j = -L.jᵀ ∧
  (∀ s, (L.ρ s)ᵀ * L'.ρ s = χ s • 1) ∧ v601406 χ L' E' ∧ E ∈ Hom L L' ⊤ ∧ E' ∈ Hom L' L ⊤ ∧ 0 < t ∧ -E' * E = t • 1 ∧
    L'.jᵀ * v930430 ℝ E' = (t : ℝ) • (L.jᵀ * v930430 ℝ E)⁻¹
def w184742 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Q b c : Matrix ι ι ℝ), Q.PosDef → (Q * b).PosDef →
  (Q * c).IsSymm → (∀ k : ℕ, (c * c ^ k).trace = (b * c ^ k).trace) → (Q * c).PosDef
def w177101 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R X : ℕ) (U : AddSubgroup (Matrix ι ι ℤ)) (x : Matrix ι ι ℤ),
  w524132 R → card ι ≤ R → v721114 X (U : Set (Matrix ι ι ℤ)) → (∀ y ∈ U, (∀ z ∈ U, (y * z).trace = 0) → y = 0) →
    (∀ i j, |x i j| ≤ X) → ∃ N : ℕ, ∃ y ∈ U, 0 < N ∧ (∀ i j, |y i j| ≤ w857491 1 R X) ∧ ∀ z ∈ U, ((N • x - y) * z).trace = 0
def w124110 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] h R X (τ : w300491 h) (j : Matrix ι ι ℝ) E w, Sc h R → w107230 j τ →
  Core τ X → v209832 j E → w654877 (1 / (card ι + 1).factorial) (jᵀ * v930430 ℝ E) w →
    ∃ E₀, v209832 j E₀ ∧ ∀ a b, |E₀ a b| ≤ w857491 24 R X
def w190270 : Prop := One fun L => ∀ h R X (τ : w300491 h) χ, Sc h R → w107230 L.j τ → Core τ X → w704041 χ L → v359527 (L.v078602 L) ⊤ X →
  ∃ E, v601406 χ L E ∧ E.det ≤ w857491 30 R X
def w222084 : Prop := ∀ (k : w870640) (ι : Type) [Fintype ι] [DecidableEq ι] (L : w911996 (w409063 k) ι), card ι = 2 →
  FiniteDimensional ℚ k → w704268 k L → w442154 L (finrank ℚ k)
def w950072 : Prop := One fun {_ ι} _ _ _ L => ∀ M D, card ι = 2 → 0 < M → w816164 L M → w442154 L D → v167553 L (D * M ^ 4)
def w967127 : Prop := One fun {_ ι} _ _ _ L => ∀ R k D, card ι = 2 → w524132 R → w678714 L (w299695.E k R) D →
  ∃ M, 0 < M ∧ M ≤ w857491 (k + 5) R D ∧ w816164 L M

end w872523
