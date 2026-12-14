module

public import P.M28268
public import P.M78548
public import P.M27881
public import P.M65867
public import P.M21443
public import P.M22305
public import P.M39365

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w920300.w296662.w565755
open w920300.w296662 w357961 w357961.w075803 w903466 w357961.w560388
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {D : v873289 W}

def w054315 {S : w911996 D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : w206922 S U lam m) (h : w354531) (g : w234091 p m) (a : ℕ) :
    w816164 W.M :=
  w816164.map (R.hφ.comp (W.w610832 h)) (w816164.map (R.X.act.w880008 g) (R.X.w110838 a))

def w512938 : Prop := w154204 fun {p} _ _ {_} _ S U lam m => ∀ R : w206922 S U lam m,
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → w131897 → ZMod (p ^ (m + 1))) (h : w354531) (g : w234091 p m) (l : A),
    w369767 (fun ω α => Z α ω) → g.1 (v663444 0) = v663444 0 → v481252 g (hyp 1 0) = hyp 1 0 →
    (∀ k, w205776 h (w357546 (Function.Embedding.refl ℕ) (g.1 (v663444 (w585325 A k)))) = Z k) →
    ∀ a, (w054315 R h g (w585325 A l)).w746031 (S.v248192 (w868153 U) (m + 1) Z a)

def w102501 : Prop := w836408 → w474422 → w154204 fun {p} _ _ {_} _ S U lam m => ∀ R : w206922 S U lam m,
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → w131897 → ZMod (p ^ (m + 1))) (h : w354531) (g : w234091 p m) (l : A),
    w369767 (fun ω α => Z α ω) → g.1 (v663444 0) = v663444 0 → v481252 g (hyp 1 0) = hyp 1 0 →
    (∀ k, w205776 h (w357546 (Function.Embedding.refl ℕ) (g.1 (v663444 (w585325 A k)))) = Z k) →
    ∀ {σ : Type} [Fintype σ] (w : Matrix σ A (v608917 p)) a (t : (w702044 p)ˣ), w012146 w →
      w775657 p (fun D => w287216 ((w054315 R h g (w585325 A l)).tor p D (w717125 D t)) • w575309 R Z w a)
        (w575309 R Z (w419834 l t w) a)

def w270200 : Prop := w836408 → w474422 → w512938 → w102501 → w268939 → w010852 →
  w154204 fun {p} _ _ {_} _ S U lam m => ∀ R : w206922 S U lam m,
  ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (Z Z' : A → w131897 → ZMod (p ^ (m + 1))),
    w369767 (fun ω α => Z α ω) → w369767 (fun ω α => Z' α ω) → ∃ V : B → w131897 → ZMod (p ^ (m + 1)),
      w369767 (fun ω α => Sum.elim Z V α ω) ∧ w369767 (fun ω α => Sum.elim Z' V α ω) ∧
      ∀ b, ∃ N, w849707 (S.v248192 (w868153 U) (m + 1)) (w575309 R) (Sum.elim Z V) (.inr b) N ∧
        w849707 (S.v248192 (w868153 U) (m + 1)) (w575309 R) (Sum.elim Z' V) (.inr b) N

def w057482 : Prop := w836408 → w474422 → w512938 → w102501 → w268939 → w010852 →
  w154204 fun {p} _ _ {_} _ S U lam m => ∀ R : w206922 S U lam m,
  ∀ (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] [DecidableEq A] (i : A ↪ ℕ) (l : A) (c : A → ZMod (p ^ (m + 1))), c l = 1 →
    ∃ N, w849707 (S.v248192 (w868153 U) (m + 1)) (w575309 R)
        (Function.update (fun k => w357546 ι (v663444 (i k) : w617383 p m)) l (w357546 ι (∑ k, c k • v663444 (i k) : w617383 p m))) l N ∧
      N.up = S.w966821 (w868153 U) lam ι (v657442 (∑ k, c k • v663444 (i k) : w617383 p m)) ∧
      N.w807418 = S.w966821 (w868153 U) lam ι (hyp (1 : w234091 p m) (i l))

end w920300.w296662.w565755
