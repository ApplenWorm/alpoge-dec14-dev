module

public import P.M94169
public import P.M27881
public import P.M65867
public import P.M21443
public import P.M22305

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w296662.w565755.v084879
open w357961 w357961.w075803 w903466 w357961.w560388 w920300.w296662
open w357961.w080701 (w702044 w617383 w234091 v663444)

def w411148 : Prop := ∀ (L : Type) [w694147 L] (x y : w560912 L), w623087 x y 0 → x = y

def w829594 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : w322504.{0} (w702044 p)) (κ : ℝ) (X : w248723 m Ω κ) (x y : Ω.F) (k : ℕ) (c : ℝ),
  k ≤ m + 1 → X.Over {N | w858603 1 0 N} x → X.Over {N | w858603 1 0 N} y →
  w623087 ((x ⊞₂ X.ζ (v642264 (v663444 0) k)) ⊞₂ X.ζ (v657442 (v663444 0))) ((y ⊞₂ X.ζ (v642264 (v663444 0) k)) ⊞₂ X.ζ (v657442 (v663444 0))) c → w623087 x y c

def w581356 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : w322504.{0} (w702044 p)) (κ : ℝ) (X : w248723 m Ω κ) (𝒩 : Set (w943200 p m)) (x : ℕ → Ω.F) (y : Ω.F),
  (∀ D, X.Over 𝒩 (x D)) → w775657 p x y → X.Over 𝒩 y

def w200943 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (w : w844553 p), w 0 = 0 →
  ∃ u : List (w617383 p m × w702044 p), (∀ l ∈ u, l.1 0 = 0) ∧ (w658767 u).v341837 (m + 1) w

def w390160 : Prop := w521680 → w200943 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : w322504.{0} (w702044 p)) (κ : ℝ) (X : w248723 m Ω κ) (O : w585063 X) (w w' : w844553 p),
  w 0 = 0 → w' 0 = 0 → w.v341837 (m + 1) w' → O.pt w = O.pt w'

def w632659 : Prop := w521680 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : w322504.{0} (w702044 p)) (κ : ℝ) (X : w248723 m Ω κ) (O : w585063 X) (a : w617383 p m) (j : ℕ),
  a 0 = 0 → w820074 a → j ≤ m + 1 → w684909 O (w018176 a) j (X.ζ (v642264 a j))

def w139229 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : w322504.{0} (w702044 p)) (κ : ℝ) (X : w248723 m Ω κ) (O : w585063 X) (g : w234091 p m) (v : w844553 p) (j : ℕ) (y : Ω.F),
  v 0 = 0 → g.1 (v663444 0) = v663444 0 → v481252 g (hyp 1 0) = hyp 1 0 → w684909 O v j y → w684909 O (w988010 g v) j (X.a g • y)

def w460633 : Prop := w521680 → w829594 → w581356 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : w322504.{0} (w702044 p)) (κ : ℝ) (X : w248723 m Ω κ) (O : w585063 X) (a : ℕ) (t : (w702044 p)ˣ)
  (v : w844553 p) (j : ℕ) (y : Ω.F), a ≠ 0 → v 0 = 0 → j ≤ m + 1 → w684909 O v j y →
  ∃ y', w684909 O (v.update a (WittVector.teichmuller p (t : w702044 p) * v a)) j y' ∧
    w775657 p (fun D => w287216 ((X.w110838 a).tor p D (w717125 D t)) • y) y'

def w823575 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : w322504.{0} (w702044 p)) (κ : ℝ) (X : w248723 m Ω κ) (g : w234091 p m) (i : ℕ) (a : w617383 p m) (j : ℕ),
  a 0 = 0 → a i = 0 → w151472 g i → X.a g • X.ζ (v642264 a j) = X.ζ (v642264 a j)

def w034603 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (g s : w234091 p m) (i : ℕ), w151472 s i → g.1 (v663444 0) = v663444 0 →
  g.1 (v663444 i) = v663444 i → v481252 g (hyp 1 0) = hyp 1 0 → v481252 g (hyp 1 i) = hyp 1 i → s * g = g * s

def w050706 : Prop := w521680 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : w322504.{0} (w702044 p)) (κ : ℝ) (X : w248723 m Ω κ) (s : w234091 p m) (i a : ℕ) (t : (w702044 p)ˣ) (y y' : Ω.F),
  w151472 s i → a ≠ 0 → a ≠ i → X.a s • y = y →
  w775657 p (fun D => w287216 ((X.w110838 a).tor p D (w717125 D t)) • y) y' → X.a s • y' = y'

def w920868 : Prop := w859223 → w434613 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (F : Finset ℕ)
  (C : Set (w844553 p)),
  (∀ a : w617383 p m, w820074 a → (∀ f ∈ F, a f = 0) → w018176 a ∈ C) →
  (∀ v v' : w844553 p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) → v.v341837 (m + 1) v' → v' ∈ C) →
  (∀ (g : w234091 p m) (v : w844553 p), v ∈ C → (∀ f ∈ F, v f = 0) →
    (∀ f ∈ F, g.1 (v663444 f) = v663444 f ∧ v481252 g (hyp 1 f) = hyp 1 f) → w988010 g v ∈ C) →
  (∀ (a : ℕ) (t : (w702044 p)ˣ) (v : w844553 p), v ∈ C → (∀ f ∈ F, v f = 0) → a ∉ F →
    v.update a (WittVector.teichmuller p (t : w702044 p) * v a) ∈ C) →
  ∀ v : w844553 p, v.v522967 → (∀ f ∈ F, v f = 0) → v ∈ C

end w920300.w296662.w565755.v084879
