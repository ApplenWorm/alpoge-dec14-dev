module

public import P.M86327

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
variable {B Z W V Z' W' V' A M P : Type} {X X' : V → Type}

@[reducible] def w933840 (X : V → Type) (Y : A → Type) : V ⊕ A → Type
  | .inl v => X v
  | .inr a => Y a

instance (X : V → Type) (Y : A → Type) [∀ v, Fintype (X v)] [∀ a, Fintype (Y a)] : ∀ p, Fintype (w933840 X Y p)
  | .inl v => inferInstanceAs (Fintype (X v))
  | .inr a => inferInstanceAs (Fintype (Y a))

abbrev w889322 (B Z W V : Type) (X : V → Type) : Type := (B → Z) → (B → W) → (∀ v, X v) → ℚ

namespace w889322

def w842520 (B : Type) (T : (∀ v, X v) → ℚ) : w889322 B Unit Unit V X := fun _ _ => T

def w595371 (S : w889322 B Z W V X) (T : w889322 B Z' W' V X') : w889322 B (Z × Z') (W × W') V fun v => X v × X' v := fun z w =>
  w357961.w595371 (S (fun b => (z b).1) fun b => (w b).1) (T (fun b => (z b).2) fun b => (w b).2)

def w857491 (n : ℕ) (T : w889322 B Z W V X) : w889322 B (Fin n → Z) (Fin n → W) V fun v => Fin n → X v :=
  fun z w x =>
  ∏ i, T (fun b => z b i) (fun b => w b i) fun v => x v i

def push (h : V → V') (T : w889322 B Z W V X) : w889322 B Z W V' fun _ => ∀ v, X v :=
  fun z w => w357961.push h (T z w)

def v949032 [Fintype V] [DecidableEq V] [∀ v, Fintype (X' v)] (S : w889322 B Z W V X) (T : w889322 B Z W V X') : Prop :=
  ∃ L : ∀ v, X v → X' v → ℚ, ∀ z w x, S z w x = w488702 L (T z w) x

def v155653 [Fintype B] [DecidableEq B] [Fintype Z] (S : w889322 B Z' W' V X) (T : w889322 B Z W V X) : Prop :=
  ∃ (f : B → Z → Z') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ), ∀ z' w' x, S z' w' x = open Classical in
    ∑ z : B → Z, if ∀ b, f b (z b) = z' b then
      (∏ b, c b (z b) (w' b)) * T z (fun b => κ b (z b) (w' b)) x else 0

def v038025 [Fintype B] [DecidableEq B] [Fintype Z] (T : w889322 B Z W V X) (u : B → Z → W) (θ : B → Z → ℚ)
    (x : ∀ v, X v) : ℚ :=
  ∑ z : B → Z, (∏ b, θ b (z b)) * T z (fun b => u b (z b)) x

def v276697 [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] (T : w889322 B Z W V X) (node : A → B)
    (x : ∀ p, w933840 X (fun _ : A => Z × W) p) : ℚ :=
  open Classical in
  ∑ z : B → Z, ∑ w : B → W,
    if ∀ a, x (.inr a) = (z (node a), w (node a)) then T z w fun v => x (.inl v) else 0

def w975943 (b : B) (A : Type) : w889322 B Bool Unit A fun _ => Bool := fun z _ x =>
  open Classical in if (∀ b', b' ≠ b → z b' = false) ∧ ∀ a, x a = z b then 1 else 0

def v829320 (T : w889322 B Z W V X) (node : A → B) (w801339 : B → Finset M) :
    w889322 B (Z × M) W (V ⊕ A) (w933840 X fun _ => M) :=
  fun z w x => open Classical in
    if (∀ b, (z b).2 ∈ w801339 b) ∧ ∀ a, x (.inr a) = (z (node a)).2 then
      T (fun b => (z b).1) w fun v => x (.inl v) else 0

end w889322

def w699384 {P₀ J : Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype J] (y : V → P₀ ⊕ J)
    (φ : J → (∀ v, X v) → ℚ) (S : (∀ v, X v) → ℚ) (x : ∀ v, X v) : ℚ :=
  open Classical in
  ∑ x' : ∀ v, X v, if ∀ v, (y v).isLeft → x' v = x v then (∏ j, φ j x') * S x' else 0

def w320931 {P₀ J : Type} (y : V → P₀ ⊕ J) (φ : J → (∀ v, X v) → ℚ) : Prop :=
  ∀ j x x', (∀ v, y v = .inr j → x v = x' v) → φ j x = φ j x'

structure w838692 (P B : Type) [Fintype B] [DecidableEq B] (G : ℝ) where
  val : ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)],
    w889322 B Z W V X → (V → P) → ℝ
  zero : ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (y : V → P),
    val (0 : w889322 B Z W V X) y = 0
  res : ∀ {Z W V : Type} {X X' : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] [∀ v, Fintype (X' v)]
    {S : w889322 B Z W V X} {T : w889322 B Z W V X'} (y : V → P), S.v949032 T → S ≠ 0 → val S y ≤ val T y
  step : ∀ {Z W Z' W' V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype Z'] [Fintype W'] [Fintype V]
    [DecidableEq V] [∀ v, Fintype (X v)]
    {S : w889322 B Z' W' V X} {T : w889322 B Z W V X} (y : V → P), S.v155653 T → S ≠ 0 → val S y ≤ val T y
  mul : ∀ {Z W Z' W' V : Type} {X X' : V → Type} [Fintype Z] [Fintype W] [Fintype Z'] [Fintype W'] [Fintype V]
    [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X' v)]
    {S : w889322 B Z W V X} {T : w889322 B Z' W' V X'} (y : V → P), S ≠ 0 → T ≠ 0 →
    val (S.w595371 T) y = val S y + val T y
  push : ∀ {Z W V V' : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [Fintype V']
    [DecidableEq V'] [∀ v, Fintype (X v)]
    (h : V → V') {T : w889322 B Z W V X} (y : V' → P), T ≠ 0 → val (T.push h) y = val T (y ∘ h)
  w995867 : ∀ {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ)
    (y : V → P), (∀ u v, y u = y v) → val (w889322.w842520 B T) y = 0
  add : ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)]
    {S T : w889322 B Z W V X} (y : V → P), S ≠ 0 → T ≠ 0 → S + T ≠ 0 →
    Real.exp (val (S + T) y / G) ≤ Real.exp (val S y / G) + Real.exp (val T y / G)

variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype A] [DecidableEq A] [Fintype M] {G : ℝ}

namespace w838692
variable (ψ : w838692 P B G)

def I (b : B) (pos : A → P) : ℝ := ψ.val (w889322.w975943 b A) pos / Real.log 2

def w024565 {P₀ Q : Type} (F : v412880 Q) (ι : P₀ → Q) (e : P₀ → P) : Prop :=
  ∀ {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ)
    (y : V → P₀),
    ψ.val (w889322.w842520 B T) (e ∘ y) = F.val (w156992 T (ι ∘ y))

def v663963 {P' : Type} (f : P' → P) : w838692 P' B G where
  val T y := ψ.val T (f ∘ y)
  zero _ := ψ.zero _
  res _ := ψ.res _
  step _ := ψ.step _
  mul _ := ψ.mul _
  push h _ _ := ψ.push h _
  w995867 T _ h := ψ.w995867 T _ fun u v => congrArg f (h u v)
  add _ := ψ.add _

end w838692

def w952187 {Q : Type} (F : v412880 Q) (T : w889322 B Z W V X) (y : V → Q) (node : A → B) (pos : A → Q) (s : ℝ)
    (r : B → ℝ) : Prop :=
  ∀ (M : Type) [Fintype M] (w801339 : B → Finset M) (u : B → Z × M → W) (θ : B → Z × M → ℚ),
    (T.v829320 node w801339).v038025 u θ ≠ 0 →
    F.val (w156992 ((T.v829320 node w801339).v038025 u θ) (Sum.elim y pos)) ≤ s + ∑ b, r b * Real.log (w801339 b).card

end w357961.v174784
