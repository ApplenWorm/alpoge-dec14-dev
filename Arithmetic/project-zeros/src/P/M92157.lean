module

public import P.M61536
public import P.M85615
public import P.M84136

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784
open Flat (w844658)

structure w930260 : Type 1 where
  V : Type
  X : V → Type
  [w091526 : Fintype V]
  [w121722 : DecidableEq V]
  [w433045 : ∀ v, Fintype (X v)]
  T : (∀ v, X v) → ℚ
  y : V → v297605
  wt : ∀ v, X v → ℝ
  w579066 : ℝ

attribute [instance] w930260.w091526 w930260.w121722 w930260.w433045

def w375664 (p : v297605) : v297605 := !₂[p 0, -p 1]

namespace w930260
def w830936 (F : Flat) (a : w930260) : ℝ := (w819932 F.tov412880 a.y).w167355 a.T a.wt + a.w579066
open Classical in
def ex (F : Flat) (G : ℝ) (a : w930260) : ℝ := if a.T = 0 then 0 else Real.exp (a.w830936 F / G)
def v764731 (a : w930260) (x : ∀ v, a.X v) : ℝ := ∑ v, a.wt v (x v) + a.w579066

def up (a : w930260) (c : ℝ) : w930260 := { a with w579066 := a.w579066 + c }
def w488279 (a : w930260) (T : (∀ v, a.X v) → ℚ) : w930260 := { a with T := T }
def w511638 (a : w930260) (y : a.V → v297605) (wt : ∀ v, a.X v → ℝ) (w579066 : ℝ) : w930260 :=
  { a with y := y, wt := wt, w579066 := w579066 }
def v563462 (a : w930260) (t : ℝ) : w930260 := a.w511638 (fun v => t • a.y v) (fun v x => t * a.wt v x) (t * a.w579066)
def shift (a : w930260) (c : v297605) : w930260 := a.w511638 (fun v => a.y v + c) a.wt a.w579066
def v388146 (a : w930260) : w930260 := a.w511638 (fun v => w375664 (a.y v)) a.wt a.w579066

def mul (a b : w930260) : w930260 where
  V := a.V ⊕ b.V
  X := Sum.rec a.X b.X
  w433045 := Sum.rec a.w433045 b.w433045
  T z := a.T (fun v => z (.inl v)) * b.T fun v => z (.inr v)
  y := Sum.elim a.y b.y
  wt := Sum.rec a.wt b.wt
  w579066 := a.w579066 + b.w579066

open Classical in
def v791575 {V : Type} [Fintype V] [DecidableEq V] (M : Type) [Fintype M] (y : V → v297605) : w930260 where
  V := V
  X _ := M
  T z := if ∀ u v, z u = z v then 1 else 0
  y := y
  wt _ _ := 0
  w579066 := 0

open Classical in
def w426217 (a : w930260) {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (v₀ : a.V)
    (c : a.X v₀ → M) (q : Q → v297605) : w930260 where
  V := a.V ⊕ Q
  X := Sum.rec a.X fun _ => M
  w433045 := Sum.rec a.w433045 fun _ => inferInstance
  T z := if ∀ p, z (.inr p) = c (z (.inl v₀)) then a.T fun v => z (.inl v) else 0
  y := Sum.elim a.y q
  wt := Sum.rec a.wt fun _ _ => 0
  w579066 := a.w579066

open Classical in
def w088085 {ι : Type} {L : ι → Type} {X : ∀ i, L i → Type} [∀ i, Fintype (L i)]
    [∀ i, DecidableEq (L i)] [∀ i l, Fintype (X i l)] (i : ι) (T : (∀ l, X i l) → ℚ)
    (z : ∀ p : Σ i, L i, Option (X p.1 p.2)) : ℚ :=
  if ∀ j l, j ≠ i → z ⟨j, l⟩ = none then ∑ x, if ∀ l, z ⟨i, l⟩ = some (x l) then T x else 0 else 0

open Classical in
def v509552 (a : w930260) {M : Type} [Fintype M] (v₀ : a.V) (c : a.X v₀ → M) (Y : M → w930260) : w930260 where
  V := a.V ⊕ Σ m, (Y m).V
  X := Sum.rec a.X fun p => Option ((Y p.1).X p.2)
  w433045 := Sum.rec a.w433045 fun _ => inferInstance
  T z := a.T (fun v => z (.inl v)) *
    w088085 (X := fun m => (Y m).X) (c (z (.inl v₀))) (Y _).T fun p => z (.inr p)
  y := Sum.elim a.y fun p => (Y p.1).y p.2
  wt := Sum.rec (fun v x => a.wt v x + if h : v = v₀ then (Y (c (h ▸ x))).w579066 else 0)
    fun p o => o.elim 0 ((Y p.1).wt p.2)
  w579066 := a.w579066

open Classical in
def w998683 (a : w930260) (v₀ : a.V) (g : a.X v₀ → ℝ) : w930260 :=
  a.w511638 a.y (fun v x => a.wt v x + if h : v = v₀ then g (h ▸ x) else 0) a.w579066
end w930260

structure v324924 (𝕜 : Type) {V V' : Type} (X : V → Type) (X' : V' → Type) (y : V → v297605)
    (y' : V' → v297605) : Type 1 where
  Z : Type
  [w532904 : Fintype Z]
  place : Z → v297605
  p : V → Z
  p' : V' → Z
  hp : ∀ v, y v = place (p v)
  hp' : ∀ v, y' v = place (p' v)
  A : Z → (∀ v, X v) → (∀ v, X' v) → 𝕜
  loc : ∀ z x₁ x₂ x₁' x₂', (∀ v, p v = z → x₁ v = x₂ v) → (∀ v, p' v = z → x₁' v = x₂' v) →
    A z x₁ x₁' = A z x₂ x₂'

attribute [instance] v324924.w532904

def w930260.v155653 (a b : w930260) : Prop :=
  ∃ S : v324924 ℚ a.X b.X a.y b.y, (∀ x, a.T x = ∑ x', (∏ z, S.A z x x') * b.T x') ∧
    ∀ x x', b.T x' ≠ 0 → (∀ z, S.A z x x' ≠ 0) → a.v764731 x ≤ b.v764731 x'

def w930260.w671985 : w930260 → w930260 → Prop := Relation.ReflTransGen w930260.v155653

def w930260.w943908 (a b : w930260) : Prop :=
  ∃ (S : v324924 (Polynomial ℚ) a.X b.X a.y b.y) (e : ℕ),
    (∀ x, ∀ i ≤ e, (∑ x', (∏ z, S.A z x x') * Polynomial.C (b.T x')).coeff i =
      if i = e then a.T x else 0) ∧
    ∀ x x', b.T x' ≠ 0 → (∀ z, S.A z x x' ≠ 0) → a.v764731 x ≤ b.v764731 x'

structure v879065 (A : Type) : Type 1 where
  L : Type
  X : L → Type
  [w806939 : Fintype L]
  [w705742 : DecidableEq L]
  [w433045 : ∀ l, Fintype (X l)]
  T : A → (∀ l, X l) → ℚ
  d : L → v297605
  wt : ∀ l, X l → ℝ
  w579066 : ℝ

attribute [instance] v879065.w806939 v879065.w705742 v879065.w433045

namespace v879065
variable {A B : Type}
def w570589 (e : v879065 A) : ℝ := ⨆ l, ‖e.d l‖
def v764731 (e : v879065 A) (x : ∀ l, e.X l) : ℝ := ∑ l, e.wt l (x l) + e.w579066
def up (e : v879065 A) (c : ℝ) : v879065 A := { e with w579066 := e.w579066 + c }
def v563462 (e : v879065 A) (t : ℝ) : v879065 A :=
  { e with d := fun l => t • e.d l, wt := fun l x => t * e.wt l x, w579066 := t * e.w579066 }
def v388146 (e : v879065 A) : v879065 A := { e with d := fun l => w375664 (e.d l) }
def v663963 (e : v879065 A) (f : B → A) : v879065 B := { e with T := fun b => e.T (f b) }

open Classical in
def v425603 (A : Type) [Fintype A] : v879065 A where
  L := Unit
  X _ := A
  T ω z := if z () = ω then 1 else 0
  d _ := 0
  wt _ _ := 0
  w579066 := 0

def mul (e : v879065 A) (e' : v879065 B) : v879065 (A × B) where
  L := e.L ⊕ e'.L
  X := Sum.rec e.X e'.X
  w433045 := Sum.rec e.w433045 e'.w433045
  T ω z := e.T ω.1 (fun l => z (.inl l)) * e'.T ω.2 fun l => z (.inr l)
  d := Sum.elim e.d e'.d
  wt := Sum.rec e.wt e'.wt
  w579066 := e.w579066 + e'.w579066

open Classical in
def v361912 {P : Type} [Fintype P] {A : P → Type} (e : ∀ p, v879065 (A p)) : v879065 (∀ p, A p) where
  L := Σ p, (e p).L
  X l := (e l.1).X l.2
  T ω z := ∏ p, (e p).T (ω p) fun l => z ⟨p, l⟩
  d l := (e l.1).d l.2
  wt l := (e l.1).wt l.2
  w579066 := ∑ p, (e p).w579066

open Classical in
def w683382 {ι : Type} [Fintype ι] (a : ι → v879065 A) : v879065 (ι × A) where
  L := Option (Σ i, (a i).L)
  X := Option.rec ι fun p => Option ((a p.1).X p.2)
  w433045 := Option.rec inferInstance fun _ => inferInstance
  T ω z := if z none = ω.1 then
    w930260.w088085 (X := fun i => (a i).X) ω.1 ((a ω.1).T ω.2) fun p => z (some p) else 0
  d := fun o => o.elim 0 fun p => (a p.1).d p.2
  wt := Option.rec (fun i => (a i).w579066) fun p o => o.elim 0 ((a p.1).wt p.2)
  w579066 := 0

def v155653 (e e' : v879065 A) : Prop :=
  (∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l) ∧ ∃ S : v324924 ℚ e.X e'.X e.d e'.d,
    (∀ ω x, e.T ω x = ∑ x', (∏ z, S.A z x x') * e'.T ω x') ∧
    ∀ ω x x', e'.T ω x' ≠ 0 → (∀ z, S.A z x x' ≠ 0) → e.v764731 x ≤ e'.v764731 x'

def w671985 : v879065 A → v879065 A → Prop := Relation.ReflTransGen v155653
def Eqv (e e' : v879065 A) : Prop := e.w671985 e' ∧ e'.w671985 e
def w712604 [Fintype A] (e : v879065 A) : Prop := e.Eqv (v425603 A)
end v879065

def v796793 {A B : Type} [Fintype A] [Fintype B] (s : ℝ) (t : v879065 B) (u : v879065 A) (k : B → A → ℚ) :
    w930260 where
  V := t.L ⊕ u.L
  X := Sum.rec t.X u.X
  w433045 := Sum.rec t.w433045 u.w433045
  T z := ∑ β, ∑ α, k β α * t.T β (fun l => z (.inl l)) * u.T α fun l => z (.inr l)
  y := Sum.elim (fun l => t.d l + !₂[0, s]) u.d
  wt := Sum.rec t.wt u.wt
  w579066 := t.w579066 + u.w579066

open Classical in
def v908891 {A : Type} [Fintype A] (s : ℝ) (t u : v879065 A) : w930260 :=
  (v796793 s t u fun β α => if β = α then 1 else 0).up (-(s * Real.log (Fintype.card A)))

open Classical in
def w482381 {A ι κ : Type} [Fintype A] [Fintype ι] [Fintype κ] (s : ℝ) (b : κ → v879065 A)
    (a : ι → v879065 A) (m : Matrix κ ι ℚ) : w930260 :=
  (v796793 s (v879065.w683382 b) (v879065.w683382 a) fun β α => if β.2 = α.2 then m β.1 α.1 else 0).up
    (-(s * Real.log (Fintype.card A)))

def v879065.w464261 (F : Flat) {A : Type} [Fintype A] (τ : v879065 A) : ℝ := (v908891 0 τ (v879065.v425603 A)).w830936 F

def w180259 (F : Flat) {S C R : Type} (𝒰 : Filter S) {A : S → Type} [∀ σ, Fintype (A σ)] (s : ℝ)
    (u : C → ∀ σ, v879065 (A σ)) (t : R → ∀ σ, v879065 (A σ)) (r : w879198 C R) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ),
    Tendsto (fun σ => (w482381 s (fun k => (t (b k).c σ).up (-(s * (b k).h)))
      (fun i => (u (a i).c σ).up (s * (a i).h)) m).ex F s) 𝒰 (𝓝 (r.N b a m))

def w023300 {S C : Type} (𝒰 : Filter S) {A : S → Type} (u : C → ∀ σ, v879065 (A σ)) : Prop :=
  ∀ c, Tendsto (fun σ => (u c σ).w570589) 𝒰 (𝓝 0)

end w357961.v174784
