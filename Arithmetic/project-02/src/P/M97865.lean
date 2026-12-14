import P.M25068

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

def w205921 : Prop := w154204 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (N N' : w816164 W.M),
    N.up = S.w966821 (w868153 U) lam ι (v657442 (v663444 1 : w617383 p m)) → N.w807418 = S.w966821 (w868153 U) lam ι (hyp (1 : w234091 p m) 1) →
    N'.up = S.w966821 (w868153 U) lam ι (v657442 (v663444 0 : w617383 p o)) → N'.w807418 = S.w966821 (w868153 U) lam ι (hyp (1 : w234091 p o) 0) →
    w560912.w469112 (fun b : Bool => if b then N.up else N'.up) (fun b => if b then N.w807418 else N'.w807418)

def w356957 : Prop := w154204 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (w920358 : w131897 → ZMod (p ^ (m + 1))) (N N' : w816164 W.M), c ≤ o →
    (fun ω => w080701.v040221 p (o + 1) (w920358 ω)) = w357546 ι (v663444 0 : w617383 p o) →
    w369767 (fun ω b => w523928 w920358 (w357546 ι (v663444 1 : w617383 p m)) 0 b ω) →
    N.up = S.w966821 (w868153 U) lam ι (v657442 (v663444 1 : w617383 p m)) → N.w807418 = S.w966821 (w868153 U) lam ι (hyp (1 : w234091 p m) 1) →
    N'.up = S.w966821 (w868153 U) lam ι (v657442 (v663444 0 : w617383 p o)) → N'.w807418 = S.w966821 (w868153 U) lam ι (hyp (1 : w234091 p o) 0) →
    w560912.w746031 (N'.up ⊞₂ N.up) (N'.w807418 ⊞₂ N.w807418)
      (S.G (w868153 U) (o + 1) (o + 1) (fun ω => w080701.v040221 p (o + 1) (w920358 ω + (p : ZMod (p ^ (m + 1))) ^ c *
        w357546 ι (v663444 1 : w617383 p m) ω)))

def w336758 : Prop := w154204 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (w920358 : w131897 → ZMod (p ^ (m + 1))) (N' : w816164 W.M), c ≤ o →
    (fun ω => w080701.v040221 p (o + 1) (w920358 ω)) = w357546 ι (v663444 0 : w617383 p o) →
    w369767 (fun ω b => w523928 w920358 (w357546 ι (v663444 1 : w617383 p m)) 0 b ω) →
    N'.up = S.w966821 (w868153 U) lam ι (v657442 (v663444 0 : w617383 p o)) → N'.w807418 = S.w966821 (w868153 U) lam ι (hyp (1 : w234091 p o) 0) →
    ∃ c' : ℝ, ∀ᶠ D in atTop, N'.v286093 p D c'
      (S.G (w868153 U) (o + 1) (o + 1) (fun ω => w080701.v040221 p (o + 1) (w920358 ω + (p : ZMod (p ^ (m + 1))) ^ c *
        w357546 ι (v663444 1 : w617383 p m) ω)))

end w439130.w906888.w565755
