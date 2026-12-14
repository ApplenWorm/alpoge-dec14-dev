import P.M51688
import P.M57796
import P.M01729

namespace w595962

open w242173.K w807688 AlgebraicGeometry Matrix Height Module NumberField

structure w095571 {K : w870640} (A : w589644 K) (σ : K →+* ℂ) (g k N m : ℕ) where
  w667821 : A.X.left.Opens
  parameter : Fin g → Γ(A.X.left, w667821)
  exp : (Fin g → ℂ) →+ w300491 A σ
  Ω : Matrix (Fin g) (Fin g) ℂ
  linear : Matrix (Fin g) (Fin g) ℂ
  w961102 : w874488 A.X (Fin m)
  form : Fin m → V (Fin g) → ℂ
  dim_eq : dim A = g
  w930496 : w236420 parameter exp
  w499241 : w421579 Ω
  det_ne_zero : linear.det ≠ 0
  ne_zero : k ≠ 0
  kernel : ∀ v, exp (linear *ᵥ v) = 0 → v ∈ v610481 Ω
  exponent : ∀ v ∈ v610481 Ω, k • exp (linear *ᵥ v) = 0
  w357069 : ∀ l, w750543 Ω (N ^ 2 : ℕ) (form l)
  periodic : ∀ l x, exp (linear *ᵥ w443008 Ω x) = 0 → v159054 (N ^ 2 : ℕ) x (form l) = form l
  w223354 : ∀ b, (fun x => v779970 N Ω ((N : ℝ) • x) b) ∈ Submodule.span ℂ (Set.range form)
  w817967 : ∀ x, w961102.w375031 (exp (linear *ᵥ w443008 Ω x)).v207258 (form · x)

def w164741 {K ι : Type} [Field K] [NumberField K] (z : ℕ → ι → K) (η : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ j : ℕ in Filter.atTop, logHeight (z j) ≤ (η + ε) * j ^ 2

def w573386 (g k N d c : ℕ) (p : ℤ → Prop) : Prop := ∀ (K : w870640) [NumberField K] (A : w589644 K) σ m
  (X : w095571 A σ g k N m) (P : w300491 A (RingHom.id K)) (z : ℕ → Fin m → K) (η : ℝ), finrank ℚ K ≤ d →
  p (discr K) → w127876 P → (∀ j, X.w961102.w375031 (j • P).v207258 (z j)) → w164741 z η →
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ) (y : _ → L),
    v760179 i y (w071700 N X.Ω) ∧ finrank ℚ L ≤ c ∧ 1 + logHeight y ≤ c * η

def w342026 (g N : ℕ) : Prop := g ≠ 0 ∧ 2 * w493923 g ≤ N ∧ 16 ∣ N

def w699907 : Prop :=
  (w313156.v878938 → ∀ g k N n, w342026 g N → ∃ c, w573386 g k N n c (·.natAbs ≤ n)) ∧
  (w313156.w547078 → ∃ c : ℕ → ℕ, Computable c ∧ ∀ g k N n, g + k + N ≤ n → w342026 g N →
    w573386 g k N n (c n) (·.natAbs ≤ n)) ∧
  (w313156.w402570 → ∀ g k N d, w342026 g N → ∃ c, w573386 g k N d c fun _ => True)

def w211150 : Prop := ∀ (K : w870640) [NumberField K] (A : w589644 K) (e : w340002 →+* ℂ) g (F : w683817 A e g) χ E
  k N, w063272 χ → w223412 F.complex E k → k ≠ 0 → (∀ s, w403993 (F.law s) (χ s) E E) → N ≠ 0 →
  16 ∣ N → ∃ m, Nonempty (w095571 A (e.comp (algebraMap K w340002)) g k N m)

def w006378 : Prop := ∀ (K : w870640) [NumberField K] (A : w589644 K) σ g k N m (X : w095571 A σ g k N m)
  (P : w300491 A (RingHom.id K)), N ≠ 0 → 16 ∣ N → w127876 P →
  ∃ z : ℕ → Fin m → K, (∀ j, X.w961102.w375031 (j • P).v207258 (z j)) ∧ ∃ η, w164741 z η

def w947550 : Prop := ∀ N, N ≠ 0 → 16 ∣ N → ∃ (K : w870640) (_ : NumberField K) (A : w589644 K) (σ : _) (m : ℕ)
  (_ : w095571 A σ 1 1 N m) (P : w300491 A (RingHom.id K)), w127876 P

end w595962
