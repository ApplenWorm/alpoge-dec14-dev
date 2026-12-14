import P.M20694
import P.M12020

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace w018216
open Polynomial NumberField Height Module
open Polynomial.Bivariate (swap)

abbrev w340002 : Type := AlgebraicClosure ℚ

section w897473
variable {L : Type} [Field L]

def ev (G : L[X][X]) (z : L × L) : L := evalEval z.1 z.2 G

def w225583 (L : Type) [Field L] (p q : ℕ) : Submodule L (L × L → L) :=
  Submodule.span L (ev '' (box p q : Set L[X][X]))

def v857391 {w300491 : Type} (V : Submodule L (w300491 → L)) (Z : Finset w300491) : ℕ :=
  finrank L (V.map (LinearMap.funLeft L L (Subtype.val : Z → w300491)))

def v892529 (G : L[X][X]) (x : L) : L[X] := G.map (evalRingHom x)

open Classical in
def w715738 (G : L[X][X]) (x : L) : Finset L := (v892529 G x).roots.toFinset

def v155653 (O₁ O₂ : L[X][X]) (x x' : L) : Prop := ∃ y ∈ w715738 O₁ x, x' ∈ w715738 (swap O₂) y

def v359527 (O₁ O₂ : L[X][X]) (x : L) : Prop :=
  (w715738 O₁ x).card = w901615 O₁ ∧ ∀ y ∈ w715738 O₁ x, (w715738 (swap O₂) y).card = w166291 O₂

def w353116 (O₁ O₂ : L[X][X]) (x : L) : L :=
  ((w901615 O₁ * w166291 O₂ : ℕ) : L) * x - ∑ y ∈ w715738 O₁ x, ∑ x' ∈ w715738 (swap O₂) y, x'

def w262278 (G : L[X][X]) (n : ℕ) : L → Prop :=
  Nat.rec (motive := fun _ => L → Prop) (fun _ => True)
    (fun _ ih v => (v892529 G v).Splits ∧ (v892529 (swap G) v).Splits ∧ (∀ r ∈ w715738 G v, ih r) ∧ ∀ r ∈ w715738 (swap G) v, ih r) n

theorem w784912 (G : L[X][X]) (v : L) : w262278 G 0 v := trivial

theorem w156664 (G : L[X][X]) (n : ℕ) (v : L) : w262278 G (n + 1) v ↔ (v892529 G v).Splits ∧ (v892529 (swap G) v).Splits ∧
    (∀ r ∈ w715738 G v, w262278 G n r) ∧ ∀ r ∈ w715738 (swap G) v, w262278 G n r := Iff.rfl

def w316019 {r : ℕ} (v : AbsoluteValue L ℝ) (M : Matrix (Fin r) (Fin r) L) : ℝ :=
  ∑ i, Real.log (⨆ l, v (M i l)) - Real.log (v M.det)

end w897473

section w262670
variable {K L : Type} [Field K] [Field L] [NumberField L]

structure w502244 (s s' : K →+* L) (p₀ : ℕ) where
  S : Finset (FinitePlace L)
  p : FinitePlace L → ℕ
  prime : ∀ w ∈ S, (p w).Prime
  w641148 : ∀ w ∈ S, p₀ < p w
  small : ∀ w ∈ S, w ((p w : ℕ) : L) < 1
  law : ∀ w ∈ S, ∀ a : K, w (s a) ≤ 1 → w (s' a - s a) < 1

variable {s s' : K →+* L} {p₀ : ℕ}

def w502244.v153197 (Λ : w502244 s s' p₀) (w : FinitePlace L) : ℝ := -Real.log (w ((Λ.p w : ℕ) : L))

def w502244.wt (Λ : w502244 s s' p₀) : ℝ := ∑ w ∈ Λ.S, Λ.v153197 w

def w502244.v851367 (Λ : w502244 s s' p₀) (D : ℕ) (c c' : FinitePlace L → L) : ℝ :=
  ∑ w ∈ Λ.S, w202979 D w (Λ.p w) ![c w, 1] ![c' w, 1]

structure w370243 (K L : Type) [Field K] [Field L] [NumberField L] where
  a : FinitePlace L → K
  c : FinitePlace L → K
  ne : ∀ w, c w ≠ 0

def w370243.u (τ : w370243 K L) (s : K →+* L) (x : L) : FinitePlace L → L := fun w => (x - s (τ.a w)) / s (τ.c w)

def w739545 (σ σ' : K →+* w340002) (p₀ : ℕ) (θ : ℝ) : Prop :=
  ∀ Y : Finset w340002, ∃ (L : Type) (_ : Field L) (_ : NumberField L) (j : L →+* w340002) (s s' : K →+* L),
    j.comp s = σ ∧ j.comp s' = σ' ∧ (∀ y ∈ Y, y ∈ j.range) ∧ ∃ Λ : w502244 s s' p₀, θ * finrank ℚ L ≤ Λ.wt

def w775258 (U : ℝ) (n : ℕ) (A : Set L) : Prop :=
  ∃ g : Fin (n ^ 2) → L[X], Submodule.span L (Set.range g) = degreeLT L (n ^ 2) ∧
    ∀ x ∈ A, logHeight (fun a => (g a).eval x) ≤ 2 * n * U

end w262670

structure w478944 where
  (D Q s₀ m j₀ M M' T s₁ j₁ E N p₀ : ℕ)
  hD : 1 ≤ D
  hQ : 1 ≤ Q
  hm : s₀ ^ 2 = m + 1
  w078760 : 3 ≤ m
  w095346 : 8 * j₀ * D ≤ m + 1
  w175550 : 64 * Q * s₀ < j₀
  hM : 6 * (m + 1) + 1 ≤ M
  hM' : 5760 * m ^ 2 * Q * D ≤ M'
  hT : 3456 * M' * m ^ 4 ≤ T
  hj₁ : 4 * T * j₁ * D ≤ s₁ ^ 2
  w096075 : 32 * T * Q * s₁ < j₁
  hs₁ : 2 * (m + 1) ≤ s₁
  hE : 60 * m ^ 3 * (44 * m ^ 4 * M ^ 2) * s₁ ≤ E
  hN : 4096 * m ^ 2 * M' * (3 * m ^ 2 * (16 * m ^ 4 * M * E + 8 * m ^ 2 * s₁ ^ 2 + 8 * m ^ 3)) ≤ N
  hp : 4 * m * s₁ ^ 2 + 2 ≤ p₀

namespace w478944
variable (P : w478944)
def w950745 : ℕ := 44 * P.m ^ 4 * P.M ^ 2
def w370372 : ℕ := 16 * P.m ^ 4 * P.M * P.E + 8 * P.m ^ 2 * P.s₁ ^ 2 + 8 * P.m ^ 3
def fail : ℕ := 3 * P.m ^ 2 * P.w370372
def v665522 : ℝ := P.M / (P.M - 1)
end w478944

section Setup
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

structure v886155 (L : Type) [Field L] [NumberField L] (P : w478944) (U : ℝ) where
  hh : L → ℝ
  nonneg : ∀ x, 0 ≤ hh x
  close : ∀ x, |hh x - logHeight₁ x| ≤ U
  B₀ : L[X]
  B₁ : L[X]
  w157829 : B₀.natDegree ≤ P.E
  w273849 : B₁.natDegree ≤ P.E
  w229978 : B₁ ≠ 0
  w113656 : ∀ c : L, B₀ - C c * B₁ ≠ 0
  mul : ∀ x, B₁.eval x ≠ 0 → hh (B₀.eval x / B₁.eval x) = P.E * hh x
  w658116 : w775258 U P.s₀ {x | P.s₀ * hh x ≤ U}
  w075055 : w775258 U P.s₁ {x | P.s₁ * hh x ≤ U}

def v886155.w077896 {P : w478944} {U : ℝ} (A : v886155 L P U) (s : K →+* L) (X : Finset K) (t : K → K) : Prop :=
  ∀ x ∈ X, A.B₁.eval (s x) ≠ 0 ∧ s (t x) = A.B₀.eval (s x) / A.B₁.eval (s x) ∧ P.E * P.s₀ * A.hh (s x) ≤ U

structure v232698 (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] where
  P : w478944
  U : ℝ
  s : K →+* L
  s' : K →+* L
  Λ : w502244 s s' P.p₀
  A : v886155 L P U
  A' : v886155 L P U
  X : Finset K
  t : K → K
  hD : finrank ℚ K ^ 2 ≤ P.D
  hU : (finrank ℚ L : ℝ) ≤ U
  hwt : U ≤ P.Q * Λ.wt
  hX : P.m + 1 ≤ X.card
  w117456 : A.w077896 s X t
  fits' : A'.w077896 s' X t

namespace v232698
variable (S : v232698 K L)

def v201174 (x : K) : L × L := (S.s x, S.s' x)

def v641011 (τ : w370243 K L) (z : L × L) : ℝ := S.Λ.v851367 S.P.D (τ.u S.s z.1) (τ.u S.s' z.2)

def w283051 (τ : w370243 K L) (x x' : L) : ℝ := S.Λ.v851367 S.P.D (τ.u S.s x) (τ.u S.s x')

open Classical in
def on (G : L[X][X]) : Finset K := S.X.filter fun x => ev G (S.v201174 x) = 0

open Classical in
def w106374 (τ : w370243 K L) (A : Finset K) : Prop :=
  A ⊆ S.X ∧ A.card = S.P.m + 1 ∧
    ∀ w ∈ S.Λ.S, ∀ c : L, 2 * (A.filter fun a => v157470 w ![τ.u S.s (S.s a) w, 1] ![c, 1] < 1).card ≤ A.card

def w558534 (τ : w370243 K L) : Prop :=
  ∀ (c : FinitePlace L → L) (T : Finset L),
    (∀ x ∈ T, S.P.s₀ * S.A.hh x ≤ S.U ∧ 8 * S.Λ.v851367 S.P.D (τ.u S.s x) c ≤ S.Λ.wt) → T.card ≤ S.P.m

def w138053 (w385834 : L[X][X]) : Prop :=
  w385834 ≠ 0 ∧ w385834 ∈ box S.P.m S.P.m ∧ ∀ x ∈ S.X, ev w385834 (S.v201174 x) = 0 ∧ ev w385834 (S.v201174 (S.t x)) = 0

def v818032 (w385834 : L[X][X]) : Prop :=
  S.w138053 w385834 ∧ ∀ x ∈ S.X, w262278 w385834 (2 * S.P.m + 2) (S.s x) ∧ w262278 w385834 (2 * S.P.m + 2) (S.s' x)

def w322395 (w385834 w131897 : L[X][X]) : Prop := w030724 S.P.m w131897 ∧ w131897 ∣ w385834 ∧ S.P.N < (S.on w131897).card

def w478512 (ρ : ℝ) (z : L × L) : Prop :=
  S.P.E * S.A'.hh z.2 ≤ ρ * S.P.v665522 * (S.P.E * S.A.hh z.1) + 2 * S.P.w950745 * S.U ∧
    S.P.E * S.A.hh z.1 ≤ ρ⁻¹ * S.P.v665522 * (S.P.E * S.A'.hh z.2) + 2 * S.P.w950745 * S.U

def w346737 (w131897 : L[X][X]) (ρ : ℝ) : Prop :=
  1 ≤ S.P.m * ρ ∧ ρ ≤ S.P.m ∧ ∃ w213904 : Finset (L × L), w213904.card ≤ 8 * S.P.m ^ 4 * S.P.M * S.P.E ∧
    ∀ z, ev w131897 z = 0 → z ∉ w213904 → S.w478512 ρ z

def w227749 (w385834 O₁ O₂ : L[X][X]) (ρ₁ ρ₂ : ℝ) : Prop :=
  S.v818032 w385834 ∧ S.w322395 w385834 O₁ ∧ S.w322395 w385834 O₂ ∧ S.w346737 O₁ ρ₁ ∧ S.w346737 O₂ ρ₂ ∧ ρ₁ ≤ ρ₂ ∧
    w166291 O₁ * w901615 O₂ ≤ w901615 O₁ * w166291 O₂ ∧ ¬ (w166291 O₂ = 1 ∧ Associated O₁ O₂)

def w580189 (τ₁ τ₂ : w370243 K L) (ρ : ℝ) (z : L × L) : Prop :=
  S.w478512 ρ z ∧ (S.P.s₁ * S.A.hh z.1 ≤ S.U → S.P.s₁ * S.A'.hh z.2 ≤ S.U →
    S.P.T * S.v641011 τ₁ z ≤ S.Λ.wt ∧ S.P.T * S.v641011 τ₂ z ≤ S.Λ.wt)

def v232321 (O₁ O₂ : L[X][X]) (τ : w370243 K L) (x : L) (w056596 : Finset L) : Prop :=
  (∀ v, v ∈ w056596 ↔ Relation.ReflTransGen (v155653 O₁ O₂) x v) ∧ w056596.card ≤ S.P.m ∧
    ∀ v ∈ w056596, v359527 O₁ O₂ v ∧ (∃ v', v155653 O₁ O₂ v v' ∧ v' ≠ v) ∧ S.P.T * S.w283051 τ x v ≤ 2 * S.P.m * S.Λ.wt

end v232698
end Setup
end w018216
