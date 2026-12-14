module

public import P.M89365
public import P.M78548
public import P.M94169
public import P.M27881
public import P.M65867
public import P.M21443
public import P.M22305
public import P.M28661
public import P.M96269

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w296662.w565755.v084879
open w357961 w357961.w075803 w903466 w357961.w560388 w920300.w296662
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

def w740812 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : w322504.{0} (w702044 p)) (κ : ℝ) (X : w248723 m Ω κ) (Λ : w199645 X) (s : w234091 p m) (i : ℕ)
  (v : w844553 p) (j : ℕ), w151472 s i → v 0 = 0 → v i = 0 → v.v522967 → j ≤ m + 1 →
  X.Over {N | w858603 1 i N} (Λ.line v j) ∧
    (Λ.line v j ⊞₂ X.ζ (v642264 (v663444 i) (m + 1 - j))) ⊞₂ X.ζ (v657442 (v663444 i)) =
      X.a s • Λ.pt ((p : v608917 p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (v657442 (v663444 i))

def w544697 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m i : ℕ), ∃ s : w234091 p m, w151472 s i

def w898345 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (g : w234091 p m) (v : w844553 p) (i : ℕ), v 0 = 0 →
  g.1 (v663444 0) = v663444 0 → v481252 g (hyp 1 0) = hyp 1 0 → v.v522967 →
  (w988010 g v) 0 = 0 ∧ (w988010 g v).v522967 ∧ ((∀ l, v l ≠ 0 → g.1 (v663444 l) i = 0) → (w988010 g v) i = 0) ∧
    ∀ c : v608917 p, w988010 g (c • v) = c • w988010 g v

def w560690 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w630197 p) (m : ℕ) (ι : ℕ ↪ ℕ) (h : w354531) (L : Finset ℕ),
  ∃ i ∉ L, w205776 h (w357546 ι (v663444 i : w617383 p m)) = w357546 ι (v663444 i) ∧ ∀ x : W.M.F, w080701.w964890 {w573943 p m ι i} x → h • x = x

def w075859 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w630197 p) [W.IsDense] (D : v873289 W) (S : w911996 D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ v383305 p → v364617 p (w868153 U) lam →
  ∀ (ι : ℕ ↪ ℕ) (i k : ℕ), k ≤ m + 1 →
    w080701.w964890 {w573943 p m ι i} (S.w966821 (w868153 U) lam ι (v642264 (v663444 i : w617383 p m) k)) ∧
      w080701.w964890 {w573943 p m ι i} (S.w966821 (w868153 U) lam ι (v657442 (v663444 i : w617383 p m)))

def w854879 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w630197 p) [W.IsDense] (D : v873289 W) (S : w911996 D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ v383305 p → v364617 p (w868153 U) lam →
  ∀ (ι : ℕ ↪ ℕ) (h : w354531) (a a' : w617383 p m) (j : ℕ), w820074 a → w820074 a' → j ≤ m + 1 → w205776 h (w357546 ι a) = w357546 ι a' →
    h • S.w966821 (w868153 U) lam ι (v642264 a j) = S.w966821 (w868153 U) lam ι (v642264 a' j)

def w694712 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (w : w844553 p),
  ∃ u : List (w617383 p m × w702044 p), (∀ l ∈ u, ∃ k, w k ≠ 0 ∧ ∃ c : ℕ, l.1 = (p : ZMod (p ^ (m + 1))) ^ c • v663444 k) ∧
    (w658767 u).v341837 (m + 1) w

def w575546 : Prop := w327954 → w694712

def w929464 : Prop := w268939 → w854879 → ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w630197 p) [W.IsDense] (D : v873289 W) (S : w911996 D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ v383305 p → v364617 p (w868153 U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : w322504.{0} (w702044 p)) (κ : ℝ) (X : w248723 m Ω κ)
  (φ : Ω.tov747052.Hom W.M.tov747052) (hφ : w322504.w289513 φ), (∀ N, w480725 N → w169362 hφ (X.ζ N) = S.w966821 (w868153 U) lam ι N) →
  ∀ (h : w354531) (g s : w234091 p m) (i E : ℕ) (u : List (w617383 p m × w702044 p)), w151472 s i → i ≠ 0 →
    (∀ l ∈ u, l.1 0 = 0 ∧ l.1 i = 0 ∧ g.1 l.1 0 = 0 ∧ g.1 l.1 i = 0 ∧ w205776 h (w357546 ι l.1) = w357546 ι (g.1 l.1)) →
    w205776 h (w357546 ι (v663444 i : w617383 p m)) = w357546 ι (v663444 i) → (∀ x : W.M.F, w080701.w964890 {w573943 p m ι i} x → h • x = x) →
    h • w169362 hφ (X.a s • X.w857491 E u) = w169362 hφ (X.a s • X.w857491 E (u.map fun l => (g.1 l.1, l.2)))

def w347164 : Prop := w521680 → w694712 → w929464 → w268939 → w854879 → ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w630197 p) [W.IsDense] (D : v873289 W) (S : w911996 D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ v383305 p → v364617 p (w868153 U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : w322504.{0} (w702044 p)) (κ : ℝ) (X : w248723 m Ω κ)
  (φ : Ω.tov747052.Hom W.M.tov747052) (hφ : w322504.w289513 φ), (∀ N, w480725 N → w169362 hφ (X.ζ N) = S.w966821 (w868153 U) lam ι N) →
  ∀ (O : w585063 X) (h : w354531) (g s : w234091 p m) (i : ℕ) (w : w844553 p), w151472 s i → i ≠ 0 → w 0 = 0 → w i = 0 →
    g.1 (v663444 0) = v663444 0 → v481252 g (hyp 1 0) = hyp 1 0 →
    (∀ l, w l ≠ 0 → g.1 (v663444 l) i = 0 ∧ w205776 h (w357546 ι (v663444 l : w617383 p m)) = w357546 ι (g.1 (v663444 l))) →
    w205776 h (w357546 ι (v663444 i : w617383 p m)) = w357546 ι (v663444 i) → (∀ x : W.M.F, w080701.w964890 {w573943 p m ι i} x → h • x = x) →
    h • w169362 hφ (X.a s • O.pt w) = w169362 hφ (X.a s • O.pt (w988010 g w))

def w115611 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w630197 p) [W.IsDense] (D : v873289 W) (S : w911996 D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ v383305 p → v364617 p (w868153 U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : w322504.{0} (w702044 p)) (κ : ℝ) (X : w248723 m Ω κ)
  (φ : Ω.tov747052.Hom W.M.tov747052) (hφ : w322504.w289513 φ), (∀ N, w480725 N → w169362 hφ (X.ζ N) = S.w966821 (w868153 U) lam ι N) →
  ∀ (i : ℕ) (y : Ω.F) (n : w816164 W.M), X.Over {N | w858603 1 i N} y → w080701.w964890 {w573943 p m ι i} n.up →
    w080701.w964890 {w573943 p m ι i} n.w807418 → n.w746031 (w169362 hφ y)

def w876072 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w630197 p) (h : w354531),
  (∀ x y : W.M.F, h • (x ⊞₂ y) = h • x ⊞₂ h • y) ∧
    ∀ (n : w816164 W.M) (x : W.M.F), h • n.up = n.up → h • n.w807418 = n.w807418 → n.w746031 x → n.w746031 (h • x)

def w820635 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w630197 p) [W.IsDense] (D : v873289 W) (S : w911996 D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ v383305 p → v364617 p (w868153 U) lam →
  ∀ (ι : ℕ ↪ ℕ) (i k : ℕ) (x y : W.M.F), k ≤ m + 1 →
    (∀ n : w816164 W.M, w080701.w964890 {w573943 p m ι i} n.up → w080701.w964890 {w573943 p m ι i} n.w807418 →
      n.w746031 x ∧ n.w746031 y) →
    (x ⊞₂ S.w966821 (w868153 U) lam ι (v642264 (v663444 i : w617383 p m) k)) ⊞₂ S.w966821 (w868153 U) lam ι (v657442 (v663444 i : w617383 p m)) =
      (y ⊞₂ S.w966821 (w868153 U) lam ι (v642264 (v663444 i : w617383 p m) k)) ⊞₂ S.w966821 (w868153 U) lam ι (v657442 (v663444 i : w617383 p m)) → x = y

end w920300.w296662.w565755.v084879
