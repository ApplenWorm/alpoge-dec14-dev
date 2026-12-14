module

public import P.M44948
public import P.M27881
public import P.M65867
public import P.M21443
public import P.M22305
public import P.M79179
public import P.M28661
public import P.M39365

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w920300.w296662.w565755
open w920300.w296662 w357961 w357961.w075803 w903466 w357961.w560388
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

def w268939 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w630197 p) [W.IsDense] (D : v873289 W) (S : w911996 D)
  (U : Set ℝ) (lam : ℝ≥0) (m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ), IsOpen U → U ⊆ v383305 p → v364617 p (w868153 U) lam →
    S.w966821 (w868153 U) lam ι (hyp (1 : w234091 p m) l) =
        S.co (w868153 U) lam (m + 1) (w357546 ι (v663444 l : w617383 p m)) ⊞₂ lam • w080701.w457746 W {w573943 p m ι l} ∧
      w080701.w964890 {w573943 p m ι l} (S.w966821 (w868153 U) lam ι (hyp (1 : w234091 p m) l))

def w010852 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w630197 p) (n : ℕ) (ζ : w745122 W n)
  (ξ : w672285 W n) {A : Type} [Fintype A] [DecidableEq A] (Z : A → w131897 → ZMod (p ^ n)) (l : A) (N : w816164 W.M) (h : w354531),
    w369767 (fun ω α => Z α ω) → (∀ a, h • ζ Z a = ζ (fun α => w205776 h (Z α)) a) →
    (∀ {σ : Type} [Fintype σ] (w : Matrix σ A (v608917 p)) a, w012146 w →
      h • ξ Z w a = ξ (fun α => w205776 h (Z α)) w a) →
    w849707 ζ ξ Z l N → w849707 ζ ξ (fun α => w205776 h (Z α)) l (w816164.map (W.w610832 h) N)

end w920300.w296662.w565755
