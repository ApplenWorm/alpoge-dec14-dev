module

public import P.M38262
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

def w478375 : Prop := (w315844 fun X => Nonempty (w199645 X)) →
  w154204 fun S U lam m => Nonempty (w206922 S U lam m)

def w836408 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (m : ℕ) {A : Type} [Fintype A] [DecidableEq A]
  (Z : A → w131897 → ZMod (p ^ (m + 1))), w369767 (fun ω α => Z α ω) →
    ∀ k, w205776 (v735729 m Z) (w357546 (Function.Embedding.refl ℕ) (v663444 (w585325 A k) : w617383 p m)) = Z k

def w474422 : Prop := w154204 fun {p} _ _ {_} _ S U lam m =>
  ∀ (R : w206922 S U lam m) (h h' : w354531) (g : w234091 p m) (v : w844553 p) (j : ℕ), v 0 = 0 → v.v522967 → j ≤ m + 1 →
    g.1 (v663444 0) = v663444 0 → v481252 g (hyp 1 0) = hyp 1 0 →
    (∀ l, v l ≠ 0 → w205776 h' (w357546 (Function.Embedding.refl ℕ) (v663444 l : w617383 p m)) =
      w205776 h (w357546 (Function.Embedding.refl ℕ) (g.1 (v663444 l)))) →
    h' • w169362 R.hφ (R.Λ.line v j) = h • w169362 R.hφ (R.Λ.line (w988010 g v) j)

def w507401 : Prop := w517719 → w474422

def w056589 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) {A A' : Type} [Fintype A] [DecidableEq A] [Fintype A']
  [DecidableEq A'] (Z : A' → w131897 → ZMod (p ^ (m + 1))) (L : Matrix A A' ℤ), w369767 (fun ω α => Z α ω) →
    w369767 (fun ω α => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) →
    ∃ g : w234091 p m, g.1 (v663444 0) = v663444 0 ∧ v481252 g (hyp 1 0) = hyp 1 0 ∧
      ∀ k, g.1 (v663444 (w585325 A k)) = ∑ β, (L k β : ZMod (p ^ (m + 1))) • (v663444 (w585325 A' β) : w617383 p m)

def w380269 : Prop := w154204 fun {p} _ _ {_} _ S U _ m =>
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ (m + 1))) a (α γ : σ) (i : ℕ)
    (χ : ZMod (p ^ (m + 1))), α ≠ γ → w369767 (fun ω α => E α ω) →
    (∀ k, w499190 (fun j => a (α, j)) (k + i) ≤ w499190 (fun j => a (γ, j)) k) →
    S.v248192 (w868153 U) (m + 1) (Function.update E α fun ω => E α ω + (p : ZMod (p ^ (m + 1))) ^ i * χ * E γ ω) a =
      S.v248192 (w868153 U) (m + 1) E a

end w920300.w296662.w565755
