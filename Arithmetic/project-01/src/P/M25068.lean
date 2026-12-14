import P.M08135
import P.M33844

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

def w401407 : Prop := w154204 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : w672285 W (m + 1)) (w005195 : w672285 W (o + 1)), w092834 S U lam m ξ →
    w092834 S U lam o w005195 → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → w131897 → ZMod (p ^ (m + 1)))
      (w : Matrix Unit A (v608917 p)), w369767 (fun ω α => Z α ω) → w012146 w →
      (∀ k, ∃ r : ℤ, (p : v608917 p) ^ (o + 1) ∣ w () k - r) →
      w005195 (fun α ω => w080701.v040221 p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) =
        ξ Z w (Pi.single ((), ⟨o, ho⟩) 1)

def w444453 : Prop := w154204 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ξ : w672285 W (m + 1)) (w005195 : w672285 W (o + 1)) (ι : ℕ ↪ ℕ)
    (w920358 : w131897 → ZMod (p ^ (m + 1))), w092834 S U lam m ξ → w092834 S U lam o w005195 →
    (fun ω => w080701.v040221 p (o + 1) (w920358 ω)) = w357546 ι (v663444 0 : w617383 p o) →
    w369767 (fun ω b => w523928 w920358 (w357546 ι (v663444 1 : w617383 p m)) 0 b ω) →
    (∃ N : w816164 W.M, w849707 (S.v248192 (w868153 U) (m + 1)) ξ (w523928 w920358 (w357546 ι (v663444 1 : w617383 p m)) 0) true N ∧
      N.up = S.w966821 (w868153 U) lam ι (v657442 (v663444 1 : w617383 p m)) ∧ N.w807418 = S.w966821 (w868153 U) lam ι (hyp (1 : w234091 p m) 1)) ∧
    ∃ N' : w816164 W.M, w849707 (S.v248192 (w868153 U) (o + 1)) w005195
        (fun b ω => w080701.v040221 p (o + 1) (w523928 w920358 (w357546 ι (v663444 1 : w617383 p m)) 0 b ω)) false N' ∧
      N'.up = S.w966821 (w868153 U) lam ι (v657442 (v663444 0 : w617383 p o)) ∧ N'.w807418 = S.w966821 (w868153 U) lam ι (hyp (1 : w234091 p o) 0)

def w005757 : Prop := w010852 → w268939 → w444453

def w298881 : Prop := w154204 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (t : (w702044 p)ˣ) (w920358 : w131897 → ZMod (p ^ (m + 1))) (N N' : w816164 W.M), c ≤ o →
    (fun ω => w080701.v040221 p (o + 1) (w920358 ω)) = w357546 ι (v663444 0 : w617383 p o) →
    w369767 (fun ω b => w523928 w920358 (w357546 ι (v663444 1 : w617383 p m)) 0 b ω) →
    N.up = S.w966821 (w868153 U) lam ι (v657442 (v663444 1 : w617383 p m)) → N.w807418 = S.w966821 (w868153 U) lam ι (hyp (1 : w234091 p m) 1) →
    N'.up = S.w966821 (w868153 U) lam ι (v657442 (v663444 0 : w617383 p o)) → N'.w807418 = S.w966821 (w868153 U) lam ι (hyp (1 : w234091 p o) 0) →
    ∃ C : ℝ, ∀ᶠ D in atTop,
      w623087 (w287216 (N'.tor p D (w717125 D t⁻¹)) •
          S.G (w868153 U) (o + 1) (o + 1) (fun ω => w080701.v040221 p (o + 1) (w920358 ω + (p : ZMod (p ^ (m + 1))) ^ c *
            w357546 ι (v663444 1 : w617383 p m) ω)))
        (w287216 (N.tor p D (w717125 D t)) •
          S.G (w868153 U) (o + 1) (o + 1) (fun ω => w080701.v040221 p (o + 1) (w920358 ω + (p : ZMod (p ^ (m + 1))) ^ c *
            w357546 ι (v663444 1 : w617383 p m) ω)))
        (C / (p : ℝ) ^ D)

def w612058 : Prop := w154204 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : w672285 W (m + 1)) (w005195 : w672285 W (o + 1)) (ι : ℕ ↪ ℕ)
    (w920358 : w131897 → ZMod (p ^ (m + 1))) (c : ℕ) (t : w702044 p), w092834 S U lam m ξ → w092834 S U lam o w005195 →
    (fun ω => w080701.v040221 p (o + 1) (w920358 ω)) = w357546 ι (v663444 0 : w617383 p o) →
    w369767 (fun ω b => w523928 w920358 (w357546 ι (v663444 1 : w617383 p m)) 0 b ω) →
    w005195 (fun b ω => w080701.v040221 p (o + 1) (w523928 w920358 (w357546 ι (v663444 1 : w617383 p m)) 0 b ω))
             (w306335 ((p : v608917 p) ^ c * WittVector.teichmuller p t)) (Pi.single ((), Fin.last o) 1) =
      ξ (w523928 w920358 (w357546 ι (v663444 1 : w617383 p m)) 0) (w306335 ((p : v608917 p) ^ c * WittVector.teichmuller p t))
        (Pi.single ((), ⟨o, ho⟩) 1)

def w517416 : Prop := w521680 → w401407 → w444453 → w298881 → w612058

def w711855 : Prop := w612058 → w154204 fun S U lam m => w551071 S U lam m w359631

end w439130.w906888.w565755
