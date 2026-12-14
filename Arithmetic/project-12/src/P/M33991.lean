module

public import P.M59895

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784
open Flat (w844658)
variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

def w598649 (T : (∀ v, X v) → ℚ) (A : Type) (z : ∀ p : V × A, X p.1) : ℚ :=
  open Classical in ∑ x : ∀ v, X v, if ∀ p, z p = x p.1 then T x else 0

def w449557 (G : Flat) (T : (∀ v, X v) → ℚ) (y : V → v297605) (c : ℝ) : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (k : A → v297605),
    G.val (w156992 T y) + c * w844658 k ≤ G.val (w156992 (w598649 T A) fun p => y p.1 + k p.2)

def w739545 (T : (∀ v, X v) → ℚ) (y : V → v297605) (f₀ c : ℝ) : Prop :=
  ∀ G : Flat, f₀ ≤ G.val (w156992 T y) → w449557 G T y c

section chain
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]

def w892039 (ξ : E → ℝ) (L : ℝ) : Bool ⊕ E → v297605
  | .inl false => 0
  | .inl true => !₂[0, L]
  | .inr e => !₂[ξ e, 0]

open Classical in
def w539481 (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : ℝ := Real.log #{a : X v | ∃ x, T x ≠ 0 ∧ x v = a}

def w740093 (T : (∀ v, X v) → ℚ) (ξ : E → ℝ) : ℝ :=
  (∫ s in Set.Ioi (0 : ℝ), ⨆ e, if s ≤ ξ e then w539481 T (.inr e) else 0) / 2

structure w462933 (T : (∀ v, X v) → ℚ) (ξ : E → ℝ) (Y : ℝ) (Γ : Type) [Group Γ]
    (ρ : ∀ v, Γ →* Equiv.Perm (X v)) : Prop where
  ne : T ≠ 0
  w625194 : 0 ≤ Y
  range : ∀ e, 0 ≤ ξ e ∧ ξ e ≤ Y
  w030617 : ∀ x x', T x ≠ 0 → T x' ≠ 0 → x (.inl false) = x' (.inl false) → ∀ e, x (.inr e) = x' (.inr e)
  chain : ∀ x x', T x ≠ 0 → T x' ≠ 0 → ∀ e e', ξ e ≤ ξ e' → x (.inr e) = x' (.inr e) → x (.inr e') = x' (.inr e')
  inv : ∀ g x, T (fun v => ρ v g (x v)) = T x
  trans : ∀ (s : Bool) x x', T x ≠ 0 → T x' ≠ 0 → ∃ g, ρ (.inl s) g (x (.inl s)) = x' (.inl s)

end chain

end w357961.v174784
