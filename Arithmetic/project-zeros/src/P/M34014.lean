module

public import P.M28268
public import P.M27881
public import P.M65867
public import P.M21443
public import P.M22305

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w920300.w296662.w565755
open w920300.w296662 w357961 w357961.w075803 w903466 w357961.w560388
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

def w839685 : Prop := w836408 → w154204 fun {p} _ _ {_} _ S U lam m => ∀ R : w206922 S U lam m,
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ (m + 1))) a, w369767 (fun ω α => E α ω) →
    w575309 R E 1 a = S.v248192 (w868153 U) (m + 1) E a

def w529491 : Prop := w154204 fun {p} _ _ {_} _ S U lam m => ∀ R : w206922 S U lam m,
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → w131897 → ZMod (p ^ (m + 1)))
    (w w' : Matrix σ A (v608917 p)) a, w369767 (fun ω α => Z α ω) → w012146 w →
    (∀ α l, (p : v608917 p) ^ (m + 1) ∣ w α l - w' α l) → w575309 R Z w a = w575309 R Z w' a

def w091798 : Prop := w836408 → w474422 → w154204 fun {p} _ _ {_} _ S U lam m => ∀ R : w206922 S U lam m,
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → w131897 → ZMod (p ^ (m + 1))) (w : Matrix σ A (v608917 p)) a
    (g : w354531), w369767 (fun ω α => Z α ω) → w012146 w → g • w575309 R Z w a = w575309 R (fun α => w205776 g (Z α)) w a

def w762519 : Prop := w836408 → w474422 → w056589 → w154204 fun {p} _ _ {_} _ S U lam m =>
  ∀ R : w206922 S U lam m, ∀ {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype σ]
    (Z : A' → w131897 → ZMod (p ^ (m + 1))) (L : Matrix A A' ℤ) (w : Matrix σ A (v608917 p)) a, w369767 (fun ω α => Z α ω) →
    w369767 (fun ω α => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) → w012146 w →
    w575309 R (fun α ω => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) w a =
      w575309 R Z (w * L.map (Int.cast : ℤ → v608917 p)) a

end w920300.w296662.w565755
