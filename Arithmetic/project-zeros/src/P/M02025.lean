module

public import P.M21139
public import P.M27881
public import P.M65867
public import P.M13756

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w296662.w565755.v249888
open w357961 w357961.w075803 w903466 w920300.w296662

def w166246 : Prop := w521680 → w791816 → w721124 → w134372 fun {p} _ _ _ {n} ζ ξ _ =>
  w987148 ξ → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ n)) a (α γ : σ) (i : ℕ)
    (t : w080701.w702044 p), α ≠ γ → w369767 (fun ω α => E α ω) → (∀ m, w499190 (fun j => a (α, j)) (m + i) ≤ w499190 (fun j => a (γ, j)) m) →
    ξ E ((1 : Matrix σ σ (v608917 p)).updateRow α
      (Pi.single α (1 : v608917 p) + ((p : v608917 p) ^ i * WittVector.teichmuller p t) • (Pi.single γ (1 : v608917 p) : σ → v608917 p)))
      a = ζ E a

def w413537 : Prop := w521680 → w365421 → w990386 → w406330 → w791816 → w721124 → w166246 →
  w134372 fun {p} _ _ _ {n} ζ ξ _ => w987148 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ n)) a (u : σ → v608917 p),
    w369767 (fun ω α => E α ω) → (∀ α, (p : v608917 p) ∣ u α - 1) → ξ E (Matrix.diagonal u) a = ζ E a

end w920300.w296662.w565755.v249888
