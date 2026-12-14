module

public import P.M79430
public import P.M27881
public import P.M65867
public import P.M21443
public import P.M13756

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w296662.w565755.v249888
open w357961 w357961.w075803 w903466 w920300.w296662
open w357961.w560388 (v645707 w623087 w169362)

def w365421 : Prop := w521680 → w134372 fun _ ξ _ => w987148 ξ → w534652 ξ ∧ w736196 ξ

def w406330 : Prop := w521680 → w134372 fun _ ξ κ => w987148 ξ → w046421 ξ κ

def w990386 : Prop := w521680 → w134372 fun _ ξ _ => w987148 ξ → w516118 ξ

def w661221 : Prop := w521680 → w134372 fun _ ξ _ => w987148 ξ → w547288 ξ

def w791816 : Prop := w521680 → w134372 fun {p} _ _ _ {n} ζ ξ _ => w987148 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (M : Matrix σ σ (v608917 p)) (a : σ × Fin n → ℝ≥0), IsUnit M.det →
    (∀ E : σ → w131897 → ZMod (p ^ n), w369767 (fun ω α => E α ω) → ξ E M a = ζ E a) →
    ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → w131897 → ZMod (p ^ n)) (w : Matrix σ A (v608917 p)),
      w369767 (fun ω α => Z α ω) → w012146 w → ξ Z (M * w) a = ξ Z w a

def w721124 : Prop := w521680 → w134372 fun {p} _ _ _ {n} ζ ξ _ => w987148 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ n)) a (t : σ → (w080701.w702044 p)ˣ),
    w369767 (fun ω α => E α ω) → ξ E (Matrix.diagonal fun α => WittVector.teichmuller p (t α : w080701.w702044 p)) a = ζ E a

def w651431 : Prop := w521680 → w134372 fun {p} _ _ _ {n} ζ ξ _ => w987148 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ n)) a (u : σ → v608917 p),
    w369767 (fun ω α => E α ω) → (∀ α, (p : v608917 p) ∣ u α - 1) → ξ E (Matrix.diagonal u) a = ζ E a

def w415993 : Prop := w521680 → w791816 → w721124 → w651431 →
  w134372 fun _ ξ _ => w987148 ξ → w915736 ξ

def w821288 : Prop := w521680 → w134372 fun {p} _ _ _ {n} ζ ξ _ => w987148 ξ → w915736 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ n)) a (α γ : σ) (i : ℕ) (χ : v608917 p), α ≠ γ →
    w369767 (fun ω α => E α ω) → (∀ m, w499190 (fun j => a (α, j)) (m + i) ≤ w499190 (fun j => a (γ, j)) m) →
    ξ E ((1 : Matrix σ σ (v608917 p)).updateRow α (Pi.single α (1 : v608917 p) + ((p : v608917 p) ^ i * χ) • (Pi.single γ (1 : v608917 p) : σ → v608917 p))) a = ζ E a

def w416202 : Prop := w521680 → w791816 → w821288 → w134372 fun _ ξ _ => w987148 ξ → w915736 ξ →
  w643152 ξ

end w920300.w296662.w565755.v249888
