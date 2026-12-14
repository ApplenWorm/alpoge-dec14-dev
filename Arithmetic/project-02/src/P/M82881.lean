import P.M08135

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

def w682807 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w630197 p) (n : ℕ) (ζ : w745122 W n) (ξ : w672285 W n) (κ : ℝ)
    (Z X : w131897 → ZMod (p ^ n)) (L : ZMod (p ^ n) → w816164 W.M), w970193 ζ ξ κ → w606012 ζ ξ →
    w369767 (fun ω b => w523928 Z X 0 b ω) → (∀ z, w849707 ζ ξ (w523928 Z X z) false (L z)) →
    w860714 ξ (w523928 Z X 0) L

def w296552 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w630197 p) (n : ℕ) (ζ : w745122 W n) (ξ : w672285 W n)
    (V : Bool → w131897 → ZMod (p ^ n)) (L : ZMod (p ^ n) → w816164 W.M), p ≠ 2 → w606012 ζ ξ →
    w369767 (fun ω b => V b ω) → w860714 ξ V L → w682720 ξ V L

def w803675 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w630197 p) (m : ℕ) (ζ : w745122 W (m + 1)) (ξ : w672285 W (m + 1))
    (V : Bool → w131897 → ZMod (p ^ (m + 1))) (L : ZMod (p ^ (m + 1)) → w816164 W.M), w606012 ζ ξ →
    w369767 (fun ω b => V b ω) → w682720 ξ V L → ∀ (z y : v608917 p) (a : Unit × Fin (m + 1) → ℝ≥0),
      ∃ c : ℝ, ∀ᶠ D in atTop, ∀ x : v608917 p, (WittVector.frobenius)^[D + m] x = z →
        w623087 (w287216 (w472139 L D x) • ξ V (w306335 y) a) (ξ V (w306335 (y + z)) a) (c / (p : ℝ) ^ D)

def w043785 : Prop := w154204 fun {p} _ _ {W} _ S U lam o =>
  ∀ (ξ : w672285 W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : w322504.{0} (w702044 p)) (X : w248723 o Ω (w025060 p (w868153 U) (w868153 U)))
    (φ : Ω.tov747052.Hom W.M.tov747052) (hφ : w322504.w289513 φ), w092834 S U lam o ξ →
    (∀ N, w480725 N → w322504.w842033 φ (hφ Unit) (X.ζ N) = S.w966821 (w868153 U) lam ι N) →
    w369767 (fun ω b => w523928 (w357546 ι (v663444 0 : w617383 p o)) (w357546 ι (v663444 1 : w617383 p o)) 0 b ω) ∧
    ∀ z, w849707 (S.v248192 (w868153 U) (o + 1)) ξ (w523928 (w357546 ι (v663444 0 : w617383 p o)) (w357546 ι (v663444 1 : w617383 p o)) z) false
      ((X.w284285 z).map hφ)

def w061620 : Prop := w154204 fun {p} _ _ {W} _ S U lam o =>
  ∀ (ξ : w672285 W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : w322504.{0} (w702044 p)) (X : w248723 o Ω (w025060 p (w868153 U) (w868153 U)))
    (φ : Ω.tov747052.Hom W.M.tov747052) (hφ : w322504.w289513 φ), w092834 S U lam o ξ →
    (∀ N, w480725 N → w322504.w842033 φ (hφ Unit) (X.ζ N) = S.w966821 (w868153 U) lam ι N) →
    ((X.w284285 0).map hφ).up =
      ξ (w523928 (w357546 ι (v663444 0 : w617383 p o)) (w357546 ι (v663444 1 : w617383 p o)) 0) (w306335 0) (Pi.single ((), Fin.last o) 1)

def w770545 : Prop := w154204 fun {p} _ _ _ _ S U lam m =>
  (∀ o, ∃ w005195, w092834 S U lam o w005195) → (w551071 S U lam m fun _ => True) → w855795 S U lam →
    ∀ ξ, w092834 S U lam m ξ → w168363 (S.v248192 (w868153 U) (m + 1)) ξ (w025060 p (w868153 U) (w868153 U))

end w439130.w906888.w565755
