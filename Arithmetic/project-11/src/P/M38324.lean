import P.M54094
import P.M94603
import P.M34407
import P.M16595
import P.M82343

noncomputable section
namespace w403962.w408800
open w439130 w439130.V w439130.V.w214750 _root_.w351061 NumberField MvPolynomial Module Matrix w439130.V.w618655
  w322274
open w322274.v131027 (v485645)
open Fintype (card)

def v547350 {K F : Type} [Field K] [Field F] (z : w439130.V.v294081 K F) : Prop :=
  ∀ f ∈ z.A, z.val f ≠ 0 → f⁻¹ ∈ z.A

def w845992 (e : ℕ) {τ K F : Type} [Field K] [Field F] (y : τ → K)
    (z : w439130.V.v294081 K F) : Prop :=
  ∀ f, w854558 e y f → f ∈ z.A

structure w289150 : Type 1 extends w198709 where
  γ : Type
  ι : Type
  [w671907 : Fintype γ]
  [w876142 : Fintype ι]
  c : γ → K
  w : ι → K
  m : ℕ
  j : Fin m → γ
  z : w439130.V.v294081 K ℚ
  isLocal : v547350 z
  mem : (∀ k, c k ∈ z.A) ∧ (∀ l, w l ∈ z.A) ∧ ∀ i, T i ∈ z.A

attribute [instance] w289150.w671907 w289150.w876142

def bound (Λ : ℝ) (w : Option Nat.Primes) : ℝ := w.elim (Real.exp Λ) fun _ => 1

def v296260 (E : Finset Nat.Primes) : ℝ := ∑ q ∈ E, Real.log (q : ℕ)

namespace w289150
variable (X : w289150)

def y : Fin X.m ⊕ Fin X.s → X.K := Sum.elim (X.c ∘ X.j) X.T

def v074912 (g : ℕ) : Prop :=
  w003258.Field.w459884 g X.tow198709 X.y X.c X.w

def w639170 (g : ℕ) (J : ℝ) : Prop := (∀ l, ht (X.z.val (X.w l)) ≤ g * J) ∧ ∀ i,
    ht (X.z.val (X.T i)) ≤ g * J

def v665907 (N : ℕ) (J : ℝ) : Prop := N ≤ J ∧ ∀ k, N * ht (X.z.val (X.c k)) ≤ J

def w069332 (e : ℕ) (r : ℝ) : Prop := w536890 e (X.z.val ∘ X.y) ∨ w764877 e r (X.z.val
    ∘ X.T)

def w262278 (G : ℕ → ℕ) (g : ℕ) (J : ℝ) : Prop :=
  X.v074912 g ∧ X.w639170 g J ∧ ∃ g' ≥ g, X.v665907 (G g') J ∧ ¬ X.w069332 (G g) (J / (g' + 1))

def w131981 (g e : ℕ) (J : ℝ) : Prop := X.v074912 g ∧ X.w639170 g J ∧ X.v665907 e J ∧ w845992 e X.y X.z

def w302273 (g : ℕ) (Φ : Finset X.K) : Prop :=
  w439130.V.w618655.Field.w133511 g X.y Φ ∧ (∀ f ∈ Φ, f ≠ 0) ∧ ∀ i, X.T i ∈ Φ ∧ 1 + X.T i ∈ Φ ∧ 1 +
      (X.T i)⁻¹ ∈ Φ

def w026923 (g : ℕ) {κ : Type} (v : κ → Derivation ℚ X.K X.K) : Prop :=
  (∀ a, ∀ x ∈ X.κ, v a x = 0) ∧ LinearIndependent X.K v ∧ ∀ a i, w854558 g X.y (v a (X.T i))

def w901989 (g : ℕ) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  X.w026923 g v ∧ ∀ a b, ⁅v a, v b⁆ ∈ Submodule.span X.K (Set.range v)

def w806907 (E : Finset Nat.Primes) (w : Option Nat.Primes) (f : X.K) : Prop :=
  ∀ q, w = some q → q ∉ E → w322274.w440787 w (X.z.val f) = 1

def row {κ : Type} (v : κ → Derivation ℚ X.K X.K) (f : X.K) : κ → ℚ :=
    fun a => X.z.val (v a f / f)

open Classical in
def w497895 (E : Finset Nat.Primes) (Φ : Finset X.K) {κ : Type} [Fintype κ] [DecidableEq κ]
    (v : κ → Derivation ℚ X.K X.K) (w : Option Nat.Primes) : ℝ :=
  w322274.v542752 (w322274.v131027.v485645 w)
      fun f : Φ => if X.w806907 E w f then X.row v f else 0

def w907786 (E : Finset Nat.Primes) (Φ : Finset X.K) {κ : Type} [Fintype κ] [DecidableEq κ]
    (v : κ → Derivation ℚ X.K X.K) : ℝ := ∑ᶠ w, Real.log (X.w497895 E Φ v w)

def w481695 (E : Finset Nat.Primes) (Φ : Finset X.K) {r : ℕ}
    (v : Fin r → Derivation ℚ X.K X.K) : ℝ :=
  X.w907786 E Φ X.D - X.w907786 E Φ v

def w794445 (E : Finset Nat.Primes) (Φ : Finset X.K) {r : ℕ}
    (v : Fin r → Derivation ℚ X.K X.K) (Λ : ℝ) : Prop :=
  ∃ e : Matrix (Fin r) (Fin r) ℚ, e.det ≠ 0 ∧
    ∀ w, ∀ f ∈ Φ, X.w806907 E w f → ∀ a, w322274.w440787 w ((e *ᵥ X.row v f) a) ≤ bound Λ w

def w136014 (E : Finset Nat.Primes) (Φ : Finset X.K) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K)
    (Λ : ℝ) : Prop :=
  ∃ θ : Fin r → ℚ, θ ≠ 0 ∧ ∀ w, ∃ (f : Fin r → X.K) (c : Fin r → ℚ),
    (∀ k, f k ∈ Φ ∧ X.w806907 E w (f k) ∧ w322274.w440787 w (c k) ≤ bound (-Λ) w) ∧ w965591 v
        f ≠ 0 ∧
      ∀ a, θ a = ∑ k, c k * X.row v (f k) a

def w465757 (g : ℕ) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  ∃ (b : ℕ) (t : Fin b → X.K), b + r = X.s ∧ AlgebraicIndependent X.κ t ∧
    (∀ k, w854558 g X.y (t k)) ∧ ∀ a k, v a (t k) = 0

structure v938478 (X X' : w289150) where
  j : X.K →+* X'.K
  e : Fin X.s ↪ Fin X'.s
  coord : ∀ i, X'.T (e i) = j (X.T i)
  const : ∀ x ∈ X.κ, j x ∈ X'.κ
  size : ∀ g x, w854558 g X.y x → w854558 g X'.y (j x)
  val : ∀ x ∈ X.z.A, j x ∈ X'.z.A ∧ X'.z.val (j x) = X.z.val x

def v938478.w127107 {X X' : w289150} (ε : v938478 X X') {τ : Type} (ω : τ → ℚ) : Prop :=
  ∃ a : τ → X'.ι, (∀ t, X'.z.val (X'.w (a t)) = ω t) ∧ ∀ u : Derivation ℚ X'.K X'.K,
    (∀ x ∈ X'.κ, u x = 0) → (∀ x, u (ε.j x) = 0) → (∀ t, u (X'.w (a t)) = 0) → u = 0

def w631321 (G : ℕ → ℕ) {τ : Type} (ω : τ → ℚ) (g e : ℕ) (J : ℝ) : Prop :=
  ∃ (X' : w289150) (ε : v938478 X X') (g₁ : ℕ), ε.w127107 ω ∧ g ≤ g₁ ∧ g₁ ≤ e ∧ X'.w262278 G g₁ J
end w289150

variable (G G' : ℕ → ℕ)

def w625587 : Prop := ∀ (G G' : ℕ → ℕ) (X : w289150) (g g₁ k : ℕ) (J : ℝ), w767388 G → g ≤ g₁ → g₁ ≤
  G^[k] g → (∀ b ≥ g, G^[k + 3] b ≤ G' b) → X.w262278 G' g J → X.w262278 G g₁ J

def w189488 : Prop := ∀ (X : w289150) (g : ℕ) (J : ℝ), (X.w262278 G g J → X.w131981 g g J) ∧
  (X.w131981 g (G g) J → ∀ f, w854558 g X.y f → (f ≠ 0 → X.z.val f ≠ 0) ∧ ht (X.z.val f) ≤ G g *
      J ∧
    (f ∈ X.κ → ht (X.z.val f) ≤ G g * (1 + ∑ k, ht (X.z.val (X.c k)))))

def _root_.w439130.V.w214750.v258121 : Prop :=
  ∀ (X : w289150) (g : ℕ) (J : ℝ) (τ : Type) [Fintype τ] (ω : τ → ℚ), card τ ≤ g →
  (∀ t, ht (ω t) ≤ g * J) → X.w262278 G' g J → X.w631321 G ω g (G' g) J

def w870039 : Prop := ∀ (X : w289150) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (Λ J : ℝ), X.w131981 g (G g) J → X.w302273 g Φ → X.w026923 g v →
    X.w136014 E Φ v Λ ∨ X.w794445 E Φ v (Λ + G g)

def w316587 : Prop := ∀ (X : w289150) (E : Finset Nat.Primes) (Φ Φ' : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.w131981 g (G g) J → X.w302273 g Φ → X.w302273 g Φ' →
    Φ ⊆ Φ' → X.w026923 g v → X.w481695 E Φ v ≤ X.w481695 E Φ' v + G g

def w286896 : Prop := ∀ (X : w289150) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (Λ J : ℝ), X.w262278 G' g J → X.w302273 g Φ → X.w901989 g v →
    -(g * J) ≤ Λ → X.w136014 E Φ v Λ →
      ∃ (X' : w289150) (Φ' : Finset X'.K) (r' g₁ : ℕ) (v' : Fin r' → Derivation ℚ X'.K X'.K), r' < r ∧
        g ≤ g₁ ∧ X'.w262278 G g₁ J ∧ X'.w302273 g₁ Φ' ∧ X'.w901989 g₁ v' ∧
            X.w481695 E Φ v + min Λ (r * Λ) ≤ X'.w481695 E Φ' v' + J / (g + 1)

def w248512 : Prop := ∀ (X : w289150) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.w131981 g (G g) J → X.w302273 g Φ →
    X.w901989 g v → (∀ Φ', X.w302273 (G g) Φ' → Φ ⊆ Φ' →
        X.w794445 E Φ' v (-(J / (g + 1)))) → X.w465757 (G g) v

def w501200 : Prop := ∀ (X : w289150) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.w262278 G g J → X.w302273 g Φ → X.w026923 g v →
    X.w465757 g v → X.w481695 E Φ v ≤ v296260 E + J / (g + 1)

def w664388 (n : ℕ) : Prop := ∀ (X : w289150) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), r < n → X.w262278 G g J → X.w302273 g Φ →
    X.w901989 g v → X.w481695 E Φ v ≤ v296260 E + J / (g + 1)

def _root_.w439130.V.w214750.w139311 (q : ℕ → Prop) : Prop :=
  ∀ (X : w289150) (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) (J : ℝ), q X.s →
    X.w262278 G g J → X.w302273 g Φ → X.w794445 E Φ X.D (v296260 E + J / (g + 1))

def w990610 : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) ≤ g → (∀ i, v992012 g (ρ i)) →
        ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
    ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (a : InfinitePlace F → σ → σ ⊕ ν)
      (b : FinitePlace F → σ → σ ⊕ ν), w439130.V.w618655.v732650 ρ x v → G g ≤ ∑ l, ht (x l) →
          (∀ w, w439130.V.w618655.w015344 x v (a w) ≠ 0) → (∀ w, w439130.V.w618655.w015344
              x v (b w) ≠ 0) →
      (1 / (g + 1) : ℝ) * ∑ l, Height.logHeight₁ (x l) + Real.log |(discr F : ℝ)| <
        w439130.V.w449595 (w439130.V.w618655.w015344 x v)
            (fun I s => x (I s)) a b → w536890 (G g) (x ∘ .inl)

def w199544 (G G₁ H G' : ℕ → ℕ) : Prop := Lift G G₁ ∧ (∀ b, G₁ b ≤ H b) ∧ Lift H G'

def w842031 (G : ℕ → ℕ) (b : ℕ) : ℕ := w126701^[4 * b + 8] G b

def w644813 : Prop := ∀ G G', Lift G G' → v074912.v602443 G → w439130.V.w618655.w332159 G →
    w189488 G'
def w910214 : Prop := w625587 → ∀ n G G₁ H G', w199544 G G₁ H G' → w189488 G → w870039 G →
  w316587 G → w248512 G → w501200 G → w286896 G H → w664388 G n →
      w664388 G' (n + 1)
def w165741 : Prop := w625587 → w322274.v786994.w306177 → ∀ n G G₁ H G',
  w199544 G G₁ H G' → w189488 G → w870039 G → w286896 G H → w664388 G n →
    w439130.V.w214750.w139311 G' (· ≤ n)
def w564004 : Prop := w625587 → ∀ G, w767388 G → w767388 (w842031 G) ∧ (∀ b, G b ≤ w842031 G b) ∧
  ((∀ n, w439130.V.w214750.w139311 (w126701^[4 * n + 4] G) (· ≤ n)) → w855058 (w842031 G) fun G' =>
      w439130.V.w214750.w139311 G' fun _ => True)
def w812464 : Prop := ∀ e C, w622430 e C → w818979

end w403962.w408800
