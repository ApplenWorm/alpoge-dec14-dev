import P.M26685
import P.M90351
import P.M24690
import P.M95040
import P.M30539
import P.M74154

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888
open w357961 w357961.w075803 w903466 w357961.w560388
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

variable {p : ℕ} [Fact p.Prime]

def w945090 (D : ℕ) (t : w702044 p) : w702044 p := (iterateFrobeniusEquiv (w702044 p) p D).symm t
def w717125 (D : ℕ) (t : (w702044 p)ˣ) : (w702044 p)ˣ :=
  Units.map (iterateFrobeniusEquiv (w702044 p) p D).symm.toMonoidHom t

def w775657 (p : ℕ) {L : Type} [w694147 L] (x : ℕ → w560912 L) (y : w560912 L) : Prop :=
  ∃ c : ℝ, ∀ᶠ D in atTop, w623087 (x D) y (c / (p : ℝ) ^ D)

abbrev w844553 (p : ℕ) [Fact p.Prime] : Type := ℕ →₀ v608917 p
def w844553.v522967 (v : w844553 p) : Prop := ∃ l, IsUnit (v l)
def w844553.v341837 (n : ℕ) (v v' : w844553 p) : Prop := ∀ l, (p : v608917 p) ^ n ∣ v l - v' l
def w018176 {m : ℕ} (a : w617383 p m) : w844553 p := a.mapRange (fun x => (x.val : v608917 p)) (by simp)
def w988010 {m : ℕ} (g : w234091 p m) (v : w844553 p) : w844553 p :=
  v.sum fun l x => x • w018176 (g.1 (v663444 l))
def w658767 {m : ℕ} (u : List (w617383 p m × w702044 p)) : w844553 p :=
  (u.map fun l => WittVector.teichmuller p l.2 • w018176 l.1).sum
def w270168 {m : ℕ} (D : ℕ) (u : List (w617383 p m × w702044 p)) : List (w617383 p m × w702044 p) :=
  u.map fun l => (l.1, w945090 D l.2)

section Abstract
variable {m : ℕ} {Ω : w322504.{0} (w702044 p)} {κ : ℝ} (X : w248723 m Ω κ)

def w560354 : Prop := ∀ u u' : List (w617383 p m × w702044 p), (∀ l ∈ u, l.1 0 = 0) →
    (∀ l ∈ u', l.1 0 = 0) →
  (w658767 u).v341837 (m + 1) (w658767 u') →
  ∃ c : ℝ, ∀ᶠ D in atTop, w623087 (X.w857491 D (w270168 D u)) (X.w857491 D (w270168 D u')) (c / (p : ℝ) ^ D)

def w909774 : Prop := ∀ u : List (w617383 p m × w702044 p), ∃ c : ℝ, ∀ᶠ D in atTop, ∀ D' ≥ D,
  w623087 (X.w857491 D (w270168 D u)) (X.w857491 D' (w270168 D' u)) (c / (p : ℝ) ^ D)

structure w585063 where
  pt : w844553 p → Ω.F
  word : ∀ (u : List (w617383 p m × w702044 p)) w, (∀ l ∈ u, l.1 0 = 0) → (w658767 u).v341837 (m + 1) w →
    w775657 p (fun D => X.w857491 D (w270168 D u)) (pt w)
  move : ∀ (g : w234091 p m) (w : w844553 p), w 0 = 0 → g.1 (v663444 0) = v663444 0 → v481252 g (hyp 1 0) = hyp 1 0 →
    X.a g • pt w = pt (w988010 g w)
  w208618 : ∀ a (t : (w702044 p)ˣ) (w : w844553 p), a ≠ 0 → w 0 = 0 →
    w775657 p (fun D => w287216 ((X.w110838 a).tor p D (w717125 D t)) • pt w)
      (pt (w.update a (WittVector.teichmuller p (t : w702044 p) * w a)))

structure w199645 extends w585063 X where
  line : w844553 p → ℕ → Ω.F
  congr : ∀ (v v' : w844553 p) j, v 0 = 0 → v' 0 = 0 → v.v522967 → j ≤ m + 1 →
      v.v341837 (m + 1) v' →
    line v j = line v' j
  int : ∀ (a : w617383 p m) j, a 0 = 0 → w820074 a → j ≤ m + 1 → line (w018176 a) j = X.ζ (v642264 a j)
  w685108 : ∀ (g : w234091 p m) (v : w844553 p) j, v 0 = 0 → v.v522967 → j ≤ m + 1 →
      g.1 (v663444 0) = v663444 0 →
    v481252 g (hyp 1 0) = hyp 1 0 → X.a g • line v j = line (w988010 g v) j
  w237290 : ∀ a (t : (w702044 p)ˣ) (v : w844553 p) j, a ≠ 0 → v 0 = 0 → v.v522967 → j ≤ m + 1 →
    w775657 p (fun D => w287216 ((X.w110838 a).tor p D (w717125 D t)) • line v j)
      (line (v.update a (WittVector.teichmuller p (t : w702044 p) * v a)) j)
  swap : ∀ (g : w234091 p m) (i : ℕ) (v : w844553 p) j, v 0 = 0 → v i = 0 → v.v522967 → j ≤ m + 1 →
    (∀ l, g.1 (v663444 l) = v663444 (Equiv.swap 0 i l)) → X.a g • line v j = line v j
  w119464 : ∀ (v : w844553 p) j, v 0 = 0 → v.v522967 → j ≤ m + 1 →
      X.Over {N | w858603 1 0 N} (line v j)
  w391512 : ∀ (v : w844553 p) j, v 0 = 0 → v.v522967 → j ≤ m + 1 →
    (line v j ⊞₂ X.ζ (v642264 (v663444 0) (m + 1 - j))) ⊞₂ X.ζ (v657442 (v663444 0)) =
        pt ((p : v608917 p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (v657442 (v663444 0))
end Abstract

def w315844 (Q : ∀ {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : w322504.{0} (w702044 p)} {κ : ℝ}, w248723 m Ω κ →
    Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : w322504.{0} (w702044 p)) (κ : ℝ) (X : w248723 m Ω κ), p ≠ 2 → Q X

def w521680 : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : w322504.{0} (w702044 p)) (x : ℕ → M.F),
  ((∃ c : ℝ, ∀ᶠ D in atTop, ∀ D' ≥ D, w623087 (x D) (x D') (c / (p : ℝ) ^ D)) → ∃ y, w775657 p x y) ∧
  (∀ y y', w775657 p x y → w775657 p x y' → y = y') ∧
  ∀ (y y' : M.F) (c : ℝ), M.v296260 = 1 → 0 ≤ c → w623087 y y' c → dist y y' ≤ c

def w859223 : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (A : Type) [Fintype A]
    [DecidableEq A]
  (Q : Matrix A A (v608917 p) → Prop), (∀ a b (c : ℤ), a ≠ b →
      Q (Matrix.transvection a b (c : v608917 p))) →
  (∀ a (t : (w702044 p)ˣ), Q (Matrix.diagonal
      (Function.update 1 a (WittVector.teichmuller p (t : w702044 p))))) → Q 1 →
  (∀ g h, Q g → Q h → Q (g * h)) → (∀ g h, (∀ a b, (p : v608917 p) ^ n ∣ g a b - h a b) → Q g → Q h) →
  (∀ a b (x : v608917 p), a ≠ b → Q (Matrix.transvection a b x)) ∧ ∀ g, g.det = 1 → Q g

def w434613 : Prop := ∀ (p : ℕ) [Fact p.Prime] (A σ : Type) [Fintype A] [DecidableEq A]
    [Fintype σ]
  (w : Matrix σ A (v608917 p)), w012146 w → ∃ (i : σ ↪ A) (g : Matrix (Option A) (Option A) (v608917 p)),
      g.det = 1 ∧
    ∀ α, g (some (i α)) none = 0 ∧ ∀ l, g (some (i α)) (some l) = w α l

def w464698 : Prop := w521680 → w315844 fun X => w560354 X → w909774 X →
    Nonempty (w585063 X)
def w054904 : Prop := w521680 → w859223 → w434613 →
  w315844 fun X => Nonempty (w585063 X) → Nonempty (w199645 X)

section Rule
variable [NeZero p] {W : w630197 p} {n : ℕ}

def w419834 {A σ : Type} [DecidableEq A] (l : A) (t : (w702044 p)ˣ) (w : Matrix σ A (v608917 p)) :
    Matrix σ A (v608917 p) :=
  Matrix.of fun α k => if k = l then WittVector.teichmuller p (t : w702044 p) * w α k else w α k

def w849707 (ζ : w745122 W n) (ξ : w672285 W n) {A : Type} [Fintype A] [DecidableEq A]
    (Z : A → w131897 → ZMod (p ^ n))
    (l : A) (N : w816164 W.M) : Prop :=
  (∀ a, N.w746031 (ζ Z a)) ∧ ∀ {σ : Type} [Fintype σ] (w : Matrix σ A (v608917 p)) a (t : (w702044 p)ˣ),
      w012146 w →
    w775657 p (fun D => w287216 (N.tor p D (w717125 D t)) • ξ Z w a) (ξ Z (w419834 l t w) a)

structure w606012 (ζ : w745122 W n) (ξ : w672285 W n) : Prop where
  base : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ n)) a,
      w369767 (fun ω α => E α ω) →
    ξ E 1 a = ζ E a
  pull : ∀ {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype σ]
    (Z : A' → w131897 → ZMod (p ^ n)) (L : Matrix A A' ℤ) (w : Matrix σ A (v608917 p)) a,
        w369767 (fun ω α => Z α ω) →
    w369767 (fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) → w012146 w →
    ξ (fun α ω => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) w a =
        ξ Z (w * L.map (Int.cast : ℤ → v608917 p)) a
  w163620 : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → w131897 → ZMod (p ^ n))
      (w : Matrix σ A (v608917 p)) a
    (g : w354531), w369767 (fun ω α => Z α ω) → w012146 w → g • ξ Z w a = ξ (fun α => w205776 g (Z α)) w a
  congr : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → w131897 → ZMod (p ^ n))
      (w w' : Matrix σ A (v608917 p)) a,
    w369767 (fun ω α => Z α ω) → w012146 w → (∀ α l, (p : v608917 p) ^ n ∣ w α l - w' α l) → ξ Z w a =
        ξ Z w' a
  w208618 : ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → w131897 → ZMod (p ^ n)) (l : A),
      w369767 (fun ω α => Z α ω) →
    ∃ N, w849707 ζ ξ Z l N
  w215328 : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      (Z Z' : A → w131897 → ZMod (p ^ n)),
    w369767 (fun ω α => Z α ω) → w369767 (fun ω α => Z' α ω) → ∃ V : B → w131897 → ZMod (p ^ n),
      w369767 (fun ω α => Sum.elim Z V α ω) ∧ w369767 (fun ω α => Sum.elim Z' V α ω) ∧
      ∀ b, ∃ N, w849707 ζ ξ (Sum.elim Z V) (.inr b) N ∧
          w849707 ζ ξ (Sum.elim Z' V) (.inr b) N
  w381272 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ n)) a (α γ : σ) (i : ℕ)
      (χ : ZMod (p ^ n)),
    α ≠ γ → w369767 (fun ω α => E α ω) → (∀ k, w499190 (fun j => a (α, j)) (k + i) ≤
        w499190 (fun j => a (γ, j)) k) →
    ζ (Function.update E α fun ω => E α ω + (p : ZMod (p ^ n)) ^ i * χ * E γ ω) a = ζ E a
end Rule

section System
variable [NeZero p] {W : w630197 p} {D : v873289 W} (S : w911996 D) (U : Set ℝ) (lam : ℝ≥0) (m : ℕ)

def w895567 (ξ : w672285 W (m + 1)) : Prop :=
  w606012 (S.v248192 (w868153 U) (m + 1)) ξ ∧
      ∀ (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] [DecidableEq A] (i : A ↪ ℕ) (l : A)
    (c : A → ZMod (p ^ (m + 1))), c l = 1 →
    ∃ N, w849707 (S.v248192 (w868153 U) (m + 1)) ξ
        (Function.update (fun k => w357546 ι (v663444 (i k) : w617383 p m)) l
            (w357546 ι (∑ k, c k • v663444 (i k) : w617383 p m))) l N ∧
      N.up = S.w966821 (w868153 U) lam ι (v657442 (∑ k, c k • v663444 (i k) : w617383 p m)) ∧ N.w807418 =
          S.w966821 (w868153 U) lam ι (hyp (1 : w234091 p m) (i l))

def w092834 (ξ : w672285 W (m + 1)) : Prop :=
  w895567 S U lam m ξ ∧ w970193 (S.v248192 (w868153 U) (m + 1)) ξ (w025060 p (w868153 U) (w868153 U))

def w551071 (ok : ∀ {A : Type}, (A → v608917 p) → Prop) : Prop :=
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : w672285 W (m + 1)) (w005195 : w672285 W (o + 1)),
      w092834 S U lam m ξ →
    w092834 S U lam o w005195 → ∀ {A : Type} [Fintype A] [DecidableEq A]
        (Z : A → w131897 → ZMod (p ^ (m + 1)))
      (w : Matrix Unit A (v608917 p)), w369767 (fun ω α => Z α ω) → w012146 w → ok (w ()) →
      w005195 (fun α ω => w080701.v040221 p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) =
               ξ Z w (Pi.single ((), ⟨o, ho⟩) 1)

def w359631 {A : Type} (w : A → v608917 p) : Prop := ∃ (a b : A) (c : ℕ) (t : w702044 p), a ≠ b ∧ w a = 1 ∧
  w b = (p : v608917 p) ^ c * WittVector.teichmuller p t ∧ ∀ k, k ≠ a → k ≠ b → w k = 0
end System

def w154204 (Q : ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {D : v873289 W}, w911996 D →
    Set ℝ → ℝ≥0 → ℕ → Prop) :
    Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w630197 p) [W.IsDense] (D : v873289 W) (S : w911996 D)
      (U : Set ℝ) (lam : ℝ≥0) (m : ℕ),
    IsOpen U → U ⊆ v383305 p → v364617 p (w868153 U) lam → Q S U lam m

def w517719 : Prop := w521680 → w154204 fun {p} _ _ {W} _ S U lam m =>
  ∀ (ι : ℕ ↪ ℕ) (Ω : w322504.{0} (w702044 p)) (κ : ℝ) (X : w248723 m Ω κ) (φ : Ω.tov747052.Hom W.M.tov747052)
      (hφ : w322504.w289513 φ)
    (Λ : w199645 X) (h : w354531) (g : w234091 p m) (v : w844553 p) (j : ℕ),
    (∀ N, w480725 N → w169362 hφ (X.ζ N) = S.w966821 (w868153 U) lam ι N) → v 0 = 0 → v.v522967 → j ≤ m + 1 →
        g.1 (v663444 0) = v663444 0 →
    v481252 g (hyp 1 0) = hyp 1 0 → (∀ l, v l ≠ 0 → w205776 h (w357546 ι (v663444 l : w617383 p m)) = w357546 ι (g.1 (v663444 l))) →
    h • w169362 hφ (Λ.line v j) = w169362 hφ (Λ.line (w988010 g v) j)

def w257092 : Prop := w521680 → w517719 →
    (w315844 fun X => Nonempty (w199645 X)) →
  w154204 fun S U lam m => ∃ ξ, w895567 S U lam m ξ

def w134372 (Q : ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {n : ℕ}, w745122 W n →
    w672285 W n → ℝ → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w630197 p) (n : ℕ) (ζ : w745122 W n) (ξ : w672285 W n)
      (κ : ℝ), 0 < n → p ≠ 2 →
    v307400 ζ κ → w606012 ζ ξ → Q ζ ξ κ

def w932736 : Prop := w859223 → w434613 → w134372 fun _ ξ _ =>
    w987148 ξ
def w495261 : Prop := w521680 → w134372 fun ζ ξ κ => w987148 ξ → w970193 ζ ξ κ
def w017632 : Prop := w521680 → w134372 fun ζ ξ κ => w970193 ζ ξ κ → ∀ κ₁ l,
    w216828 ζ κ κ₁ l → w230630 ξ l
def w587297 : Prop := w521680 → w154204 fun S U lam m => w551071 S U lam m w359631
def w760748 : Prop := w154204 fun S U lam m => w551071 S U lam m w359631 →
    w551071 S U lam m fun _ => True
def w074784 : Prop := w154204 fun {p} _ _ _ _ S U lam m =>
    (∀ o, ∃ w005195, w092834 S U lam o w005195) →
  (w551071 S U lam m fun _ => True) → ∀ ξ, w092834 S U lam m ξ →
    w168363 (S.v248192 (w868153 U) (m + 1)) ξ (w025060 p (w868153 U) (w868153 U))
def w849815 : Prop := w521680 → w134372 fun ζ ξ κ => w987148 ξ → w970193 ζ ξ κ →
    w168363 ζ ξ κ →
  w369569 ξ κ
def w345014 : Prop := w134372 fun ζ ξ κ => w970193 ζ ξ κ → w369569 ξ κ → w136085 ξ κ
def w225357 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w630197 p) (c : Core W) (n : ℕ)
    (ζ : w745122 c.W' n)
  (ξ : w672285 c.W' n) (κ : ℝ), (w606012 ζ ξ → w606012 (w843581 c ζ) fun Z w a =>
      c.v133105 (ξ Z w a)) ∧
    (w168363 ζ ξ κ → w168363 (w843581 c ζ) (fun Z w a => c.v133105 (ξ Z w a)) κ)
def w990803 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w630197 p) (c : Core W)
    (D : v873289 c.W') (S : w911996 D)
  (U : Set ℝ) (lam : ℝ≥0) (m : ℕ), IsOpen U → U ⊆ v383305 p → v364617 p (w868153 U) lam →
    ∃ ξ, w565755 (w843581 c (S.v248192 (w868153 U) (m + 1))) ξ (w025060 p (w868153 U) (w868153 U)) lam
def w697938 : Prop := w990803 → w829849

theorem w662287 (lim : w521680) (w395860 : w859223) (frame : w434613)
    (congr : w315844 fun X => w560354 X) (w257306 : w315844 fun X => w909774 X)
    (orbit : w464698)
    (line : w054904) (w876644 : w517719) (rule : w257092) (transport : w932736)
    (w727006 : w495261)
    (modulus : w017632) (leaf : w587297) (w308158 : w760748) (action : w074784)
    (w482450 : w849815)
    (fibre : w345014) (inc : w225357) : w990803 := by
  intro p _ _ W c D S U lam m hU hI ok
  have odd : p ≠ 2 := by have := S.w868376; omega
  have lines : w315844 fun X => Nonempty (w199645 X) := fun p _ m Ω κ X h =>
    line lim w395860 frame p m Ω κ X h (orbit lim p m Ω κ X h (congr p m Ω κ X h)
        (w257306 p m Ω κ X h))
  have full : ∀ o, ∃ ξ, w092834 S U lam o ξ := fun o => by
    obtain ⟨ξ, hξ⟩ := rule lim w876644 lines p c.W' D S U lam o hU hI ok
    have ex := S.exact hU hI ok (o + 1)
    exact ⟨ξ, hξ, w727006 lim p _ _ _ ξ _ o.succ_pos odd ex hξ.1
        (transport w395860 frame p _ _ _ ξ _ o.succ_pos odd ex hξ.1)⟩
  obtain ⟨ξ, hξ⟩ := full m
  have act : w168363 (S.v248192 (w868153 U) (m + 1)) ξ (w025060 p (w868153 U) (w868153 U)) :=
    action p c.W' D S U lam m hU hI ok full
      (w308158 p c.W' D S U lam m hU hI ok (leaf lim p c.W' D S U lam m hU hI ok)) ξ hξ
  have ex := (S.exact hU hI ok (m + 1)).v133105 c
  have rule' := (inc p W c _ _ ξ (w025060 p (w868153 U) (w868153 U))).1 hξ.1.1
  have act' : w168363 _ (fun Z w a => c.v133105 (ξ Z w a)) _ := (inc p W c _ _ ξ _).2 act
  have tr : w987148 fun Z w a => c.v133105 (ξ Z w a) :=
      transport w395860 frame p _ _ _ _ _ m.succ_pos odd ex rule'
  have fr := w727006 lim p _ _ _ _ _ m.succ_pos odd ex rule' tr
  have w144888 : w369569 (fun Z w a => c.v133105 (ξ Z w a)) _ :=
      w482450 lim p _ _ _ _ _ m.succ_pos odd ex rule' tr fr act'
  exact ⟨_, ex, fr, modulus lim p _ _ _ _ _ m.succ_pos odd ex rule' fr _ _
      (w097463 c (S.w870895 ok.pf ok.le)), w144888,
    fibre p _ _ _ _ _ m.succ_pos odd ex rule' fr w144888, tr, act'⟩

end w439130.w906888
