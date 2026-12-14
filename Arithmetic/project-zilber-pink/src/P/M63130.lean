module
public import P.M92251

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Field.v690086.v893965
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w883580.Cone w883580.w957514 w883580.w154282

structure v113175 {p : ℕ} [Fact p.Prime] (W : w630197 p) (n : ℕ) (w651553 w479881 : w131897 → ZMod (p ^ n)) (I₀ : Finset v642603)
    (N' : Finset (ZMod p)) (η ζ ρ M : ℝ) {Λ Θ J : Type} [Fintype Θ] [Fintype J] (ν : Θ → Λ) (a a' : J → Λ)
    (sl : Λ → ℤ) (Lv : Λ → w131897 → ℤ) : Prop where
  w825256 : Nonempty Θ
  w688945 : Nonempty J
  w118672 : ∀ j, ((sl (a' j) : ℤ) : ZMod p) = ((sl (a j) : ℤ) : ZMod p)
  edge : ∀ j, Nonempty (w739071 W n (sl (a j)) w651553 w479881 I₀ (Lv (a j)) (Lv (a' j)) η)
  w076362 : ∀ θ, ∃ (v : ℤ) (L' : w131897 → ℤ), ((v : ℤ) : ZMod p) = ((sl (ν θ) : ℤ) : ZMod p) ∧
    (Nonempty (w739071 W n v w651553 w479881 I₀ (Lv (ν θ)) L' η) ∨ Nonempty (w739071 W n v w651553 w479881 I₀ L' (Lv (ν θ)) η))
  law : ∀ (f : Λ → ℝ) (C : ℝ), (∀ l, |f l| ≤ C) →
    𝔼 θ, f (ν θ) ≤ 𝔼 j, (f (a j) + f (a' j)) / 2 + C * ζ
  atom : ∀ c : ZMod p, ((Finset.univ.filter fun θ => ((sl (ν θ) : ℤ) : ZMod p) = c).card : ℝ) /
    Fintype.card Θ ≤ ρ
  off : ∀ θ, ((sl (ν θ) : ℤ) : ZMod p) ∉ N'
  w266978 : ∀ l, w225675 (w851296 W (Lv l)) ≤ M
  w060783 : ∀ θ, ∃ (v : ℤ) (L' : w131897 → ℤ),
    (((v : ℤ) : ZMod (p ^ n)) = ((sl (ν θ) : ℤ) : ZMod (p ^ n)) ∧
        Nonempty (w739071 W n v w651553 w479881 I₀ (Lv (ν θ)) L' η)) ∨
      (((v + p : ℤ) : ZMod (p ^ n)) = ((sl (ν θ) : ℤ) : ZMod (p ^ n)) ∧
        Nonempty (w739071 W n v w651553 w479881 I₀ L' (Lv (ν θ)) η))

end w883580.Field.v690086.v893965
