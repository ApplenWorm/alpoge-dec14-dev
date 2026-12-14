import P.M78562

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {n : ℕ}

def w306335 (y : v608917 p) : Matrix Unit Bool (v608917 p) := Matrix.of fun _ b => if b then y else 1

def w523928 (Z X : w131897 → ZMod (p ^ n)) (z : ZMod (p ^ n)) : Bool → w131897 → ZMod (p ^ n) :=
  fun b ω => if b then X ω else Z ω + z * X ω

def w860714 (ξ : w672285 W n) (V : Bool → w131897 → ZMod (p ^ n)) (L : ZMod (p ^ n) → w816164 W.M) : Prop :=
  ∀ (z : ZMod (p ^ n)) (t : (w702044 p)ˣ) (y : v608917 p) (a : Unit × Fin n → ℝ≥0),
    w775657 p (fun D => w287216 ((L z).tor p D (w717125 D t)) • ξ V (w306335 y) a)
      (ξ V (w306335 ((z.val : v608917 p) + WittVector.teichmuller p ((t⁻¹ : (w702044 p)ˣ) : w702044 p) * (y - (z.val : v608917 p)))) a)

def w682720 (ξ : w672285 W n) (V : Bool → w131897 → ZMod (p ^ n)) (L : ZMod (p ^ n) → w816164 W.M) : Prop :=
  ∀ (w : ZMod (p ^ n)) (t : w702044 p) (y : v608917 p) (a : Unit × Fin n → ℝ≥0),
    w775657 p (fun D => w287216 (w506758 L D w (w945090 D t)) • ξ V (w306335 y) a)
      (ξ V (w306335 (y + WittVector.teichmuller p t * (w.val : v608917 p))) a)

def w855795 {D : v873289 W} (S : w911996 D) (U : Set ℝ) (lam : ℝ≥0) : Prop :=
  ∀ (o : ℕ) (ξ : w672285 W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : w322504.{0} (w702044 p)) (X : w248723 o Ω (w025060 p (w868153 U) (w868153 U)))
    (φ : Ω.tov747052.Hom W.M.tov747052) (hφ : w322504.w289513 φ), w092834 S U lam o ξ →
    (∀ N, w480725 N → w322504.w842033 φ (hφ Unit) (X.ζ N) = S.w966821 (w868153 U) lam ι N) → ∀ z : v608917 p, ∃ c : ℝ, ∀ᶠ D in atTop,
      ∀ x : v608917 p, (WittVector.frobenius)^[D + o] x = z →
        w623087 (w287216 (w472139 (fun y => (X.w284285 y).map hφ) D x) • ((X.w284285 0).map hφ).up)
          (ξ (w523928 (w357546 ι (v663444 0 : w617383 p o)) (w357546 ι (v663444 1 : w617383 p o)) 0) (w306335 z) (Pi.single ((), Fin.last o) 1))
          (c / (p : ℝ) ^ D)

end w439130.w906888.w565755
