module
public import P.M12791
public import P.M55377
public import P.M63776
public import P.M48907

@[expose] public section

noncomputable section
namespace w439130.V.w214750.w772755
open w351061 Module w439130.V.w618655 w439130.V.w618655.Field w439130.V.w564828 w439130.V.w564828.v786994 w439130.V.w214750.v131027 w439130.V.v651840
open w439130.V.w564828.v131027 (w110534)
open w439130.V.w564828.w772755 (v333374 v440608 w585074 w997846 v452639)
open Fintype (card)
variable (G : ℕ → ℕ)

def w211262 : Prop := ∀ (X : w289150) (r g e : ℕ) (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), g ≤ e →
  X.w131981 g (G e) J → X.w901989 g v → ∃ v' : Fin r → Derivation ℚ X.K X.K, X.w026923 (G g) v' ∧
    Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v) ∧ (∀ a b, ⁅v' a, v' b⁆ = 0) ∧
    ∀ E Φ Λ, X.w302273 e Φ → X.w794445 E Φ v Λ → X.w794445 E Φ v' Λ

def w708222 : Prop := ∀ (K : Type) [Field K] [CharZero K] (r : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ]
  (v : Fin r → Derivation ℚ K K) (x : τ → K), w585074 v x →
    ∃ (m : τ → ℕ) (a : ∀ b, Fin (m b) → Fin r), (∀ b, m b < card τ) ∧
      (Matrix.of fun b l => v333374 (v ∘ a b) (x l)).det ≠ 0

def w405352 : Prop := ∀ (X : w289150) (g m : ℕ) (u : Fin m → Derivation ℚ X.K X.K) (x : X.K), X.v074912 g → m ≤ g →
  (∀ a, (∀ y ∈ X.κ, u a y = 0) ∧ ∀ i, w854558 g X.y (u a (X.T i))) → w854558 g X.y x →
    w854558 (G g) X.y (v333374 u x)

def w547372 : Prop := ∀ (X : w289150) (r g k : ℕ) (v : Fin r → Derivation ℚ X.K X.K), X.v074912 g →
  X.w026923 g v → k ≤ g → X.w465757 (G g) v ∨
    ∃ i : Fin (r + 1) → Fin X.s, w585074 v (v440608 (k := k) (X.T ∘ i))

def w856203 : Prop := ∀ (X : w289150) (r g : ℕ) (v : Fin r → Derivation ℚ X.K X.K), X.v074912 g → X.w026923 g v →
  ∃ (N : ℕ) (u : Fin N → X.K), N ≤ G g ∧ (∀ l, w854558 (G g) X.y (u l)) ∧
    ∀ (n k m : ℕ) (i : Fin n → Fin X.s) (a : Fin m → Fin r) (b : Fin n → Fin k), ∃ P : MvPolynomial (Fin N) ℤ,
      P.totalDegree ≤ n * k + G g * m ∧ v992012 (G (g + n + k + m)) P ∧
        MvPolynomial.aeval u P = v333374 (v ∘ a) (v440608 (X.T ∘ i) b)

def w512530 : Prop := ∀ g : ℕ, ∃ k ≤ G g, 0 < k ∧ ∀ (X : w289150) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
  (i : Fin (r + 1) → Fin X.s) (J : ℝ), X.w131981 g (G g) J → X.w026923 g v → (∀ a b, ⁅v a, v b⁆ = 0) →
    ∃ y : (Fin (r + 1) → Fin k) → ℚ, y ≠ 0 ∧ (∀ w b, w440787 w (y b) ≤ bound (k * J) w) ∧
      ∀ m < g * k, ∀ a : Fin m → Fin r, ∑ b, y b * X.z.val (v333374 (v ∘ a) (v440608 (X.T ∘ i) b)) = 0

def w433260 : Prop := ∀ (X : w289150) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (Λ J : ℝ), X.w131981 g (G g) J → X.w302273 g Φ → X.w026923 g v →
    X.w794445 E Φ v Λ → X.w907786 E Φ v ≤ r * Λ + G r

def w409673 : Prop := ∀ (X : w289150) (E : Finset Nat.Primes) (Φ S : Finset X.K) (r m g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.w131981 g (G g) J → X.w302273 g Φ → X.w026923 g v → w133511 g X.y S → m ≤ g →
    ∃ Φ' : Finset X.K, X.w302273 (G g) Φ' ∧ Φ ⊆ Φ' ∧ ∀ w, ∃ (f : Fin r → X.K) (c : Matrix (Fin r) (Fin r) X.K),
      (∀ k, f k ∈ Φ ∧ X.w806907 E w (f k)) ∧ c * (Matrix.of fun a k => v a (f k) / f k) = 1 ∧
      ∀ x ∈ S, w440787 w (X.z.val x) ≤ 1 → ∀ a : Fin m → Fin r,
        w440787 w (X.z.val (v333374 (fun j => ∑ b, c (a j) b • v b) x)) * X.w497895 E Φ v w ^ 2 ^ m ≤
          X.w497895 E Φ' v w ^ 2 ^ m

def w219670 : Prop := ∀ (K τ : Type) [Field K] [CharZero K] [Fintype τ] (z : v294081 K ℚ) (r m : ℕ)
  (v : Fin r → Derivation ℚ K K) (c : Fin m → Fin r → K) (h : K) (x : τ → K) (y : τ → ℚ),
  (∀ n ≤ m, ∀ a : Fin n → Fin r, v333374 (v ∘ a) h ∈ z.A ∧ (∀ j b, v333374 (v ∘ a) (c j b) ∈ z.A) ∧
    ∀ l, v333374 (v ∘ a) (x l) ∈ z.A) →
  (∀ n < m, ∀ a : Fin n → Fin r, ∑ l, y l * z.val (v333374 (v ∘ a) (x l)) = 0) →
    ∑ l, y l * z.val (v333374 (fun j => ∑ b, c j b • v b) (h * x l)) =
      z.val h * ∑ a : Fin m → Fin r, (∏ j, z.val (c j (a j))) * ∑ l, y l * z.val (v333374 (v ∘ a) (x l))

def w683255 : Prop := ∀ (X : w289150) (E : Finset Nat.Primes) (Φ : Finset X.K) (r n k m g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (i : Fin n → Fin X.s) (y : (Fin n → Fin k) → ℚ) (Λ h J : ℝ), X.w131981 g (G g) J →
  X.w302273 g Φ → X.w026923 g v → n + k + m ≤ g → (∀ j, ht (X.z.val (X.T j)) ≤ h * J) → X.w794445 E Φ v (-Λ) →
  (∀ w b, w440787 w (y b) ≤ bound (k * J) w) →
  (∀ j < m, ∀ a : Fin j → Fin r, ∑ b, y b * X.z.val (v333374 (v ∘ a) (v440608 (X.T ∘ i) b)) = 0) →
  (∃ a : Fin m → Fin r, ∑ b, y b * X.z.val (v333374 (v ∘ a) (v440608 (X.T ∘ i) b)) ≠ 0) →
    ∃ Φ', X.w302273 (G g) Φ' ∧ Φ ⊆ Φ' ∧ m * Λ ≤ k * (1 + n * h) * J + 2 ^ m * (X.w907786 E Φ' v - X.w907786 E Φ v) + G g

def w739132 : Prop := ∀ (X : w289150) (g : ℕ), X.v074912 g →
  (∀ ξ : Fin X.s → X.K, (∀ i, w854558 g X.y (ξ i)) → w693344 X.D ξ ≠ 0 → ∃ D, w771384 X.κ D ξ ∧ X.w026923 (G g) D) ∧
    ∀ (b : ℕ) (t : Fin b → X.K), (∀ k, w854558 g X.y (t k)) → AlgebraicIndependent X.κ t →
      ∃ D, w850248.w101243 X.κ D t ∧ X.w026923 (G g) D

def w947733 : Prop := ∀ (X : w289150) (b r g : ℕ) (t : Fin b → X.K) (D : Fin b → Derivation ℚ X.K X.K)
  (v : Fin r → Derivation ℚ X.K X.K), X.v074912 g → b + r = X.s → w850248.w101243 X.κ D t → X.w026923 g D → X.w026923 g v →
  (∀ a k, v a (t k) = 0) → ∃ Δ : X.K, Δ ≠ 0 ∧ w854558 (G g) X.y Δ ∧ ∀ (ξ : Fin X.s → X.K)
    (D' : Fin X.s → Derivation ℚ X.K X.K), w771384 X.κ D' ξ → ∀ B : Fin b → Fin X.s, Function.Injective B →
      ∃ B' : Fin r → Fin X.s, ∀ τ : Fin b → X.K, (∀ a, τ a ∈ w603589 X.κ t) →
        (w693344 D τ * w693344 v (ξ ∘ B')) ^ 2 = (Δ * w693344 X.D ξ * w693344 (D' ∘ B) τ) ^ 2

open Classical in
def w707301 (X : w289150) {b : ℕ} (D : Fin b → Derivation ℚ X.K X.K) (τ : Fin b → X.K) (w : Option Nat.Primes) : ℝ :=
  Real.log (w440787 w (X.z.val (w693344 D τ))) -
    w.elim 0 fun q => if ∃ k, w440787 w (X.z.val (τ k)) ≠ 1 then Real.log (q : ℕ) else 0

def w156505 : Prop := ∀ (X : w289150) (b g : ℕ) (t : Fin b → X.K) (D : Fin b → Derivation ℚ X.K X.K) (J : ℝ)
  (τ : Option Nat.Primes → Fin b → X.K), X.w262278 G g J → AlgebraicIndependent X.κ t → (∀ k, w854558 g X.y (t k)) →
  w850248.w101243 X.κ D t → (∀ w, w693344 D (τ w) ≠ 0 ∧ ∀ k, τ w k ∈ w603589 X.κ t ∧ w854558 g X.y (τ w k)) →
    (Function.support fun w => w707301 X D (τ w) w).Finite ∧ ∑ᶠ w, w707301 X D (τ w) w ≤ J / (g + 1)

def w702722 : Prop := ∀ (X : w289150) (E : Finset Nat.Primes) (Φ : Finset X.K) (b r g : ℕ) (t : Fin b → X.K)
  (D : Fin b → Derivation ℚ X.K X.K) (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.w131981 g (G g) J → X.w302273 g Φ →
  b + r = X.s → AlgebraicIndependent X.κ t → (∀ k, w854558 g X.y (t k)) → w850248.w101243 X.κ D t → X.w026923 g D →
  X.w026923 g v → (∀ a k, v a (t k) = 0) → ∃ Δ : ℚ, Δ ≠ 0 ∧ ∀ w, ∃ τ : Fin b → X.K, w693344 D τ ≠ 0 ∧
    (∀ k, τ k ∈ w603589 X.κ t ∧ w854558 (G g) X.y (τ k)) ∧
      Real.log (X.w497895 E Φ X.D w) + Real.log (w440787 w Δ) ≤ Real.log (X.w497895 E Φ v w) + w707301 X D τ w +
        w.elim (G g : ℝ) fun q => (if q ∈ E then Real.log (q : ℕ) else 0) + if (q : ℕ) ≤ G g then (G g : ℝ) else 0

def w181169 : Prop := w306177 → ∀ G G', Lift G G' → v074912.v602443 G → w189488 G → w857359 G →
  w211262 G'
def w671460 : Prop := v452639 → w708222
def w553378 : Prop := ∀ G G', v383889 1 G G' → v074912.v602443 G → w405352 G'
def w890596 : Prop := w306177 → w708222 → ∀ G G', Lift G G' → v074912.v602443 G →
  w405352 G → w547372 G'
def w102515 : Prop := ∀ G G', Lift G G' → v074912.v602443 G → w857359 G → w856203 G'
def w324656 : Prop := ∀ G G', Lift G G' → w189488 G → w857359 G → w856203 G → w512530 G'
def w546854 : Prop := w110534 → w625208 → ∀ G G', Lift G G' → w224376 G → w433260 G'
def w881289 : Prop := w110534 → w406620 → ∀ G G', Lift G G' → v074912.v602443 G → w189488 G → w857359 G →
  w224376 G → w405352 G → w409673 G'
def w352357 : Prop := w110534 → w219670 → ∀ G G', Lift G G' → v074912.v602443 G → w189488 G → w857359 G →
  w224376 G → w405352 G → w409673 G → w683255 G'
def w727071 : Prop := w708222 → ∀ G G', v383889 1 G G' → v074912.v602443 G → w189488 G → w224376 G →
  w405352 G → w211262 G → w547372 G → w512530 G → w433260 G → w683255 G →
  w248512 G'
def w212915 : Prop := w850248.w248227 → w306177 → ∀ G G', Lift G G' → v074912.v602443 G → w739132 G'
def w203980 : Prop := w306177 → ∀ G G', Lift G G' → v074912.v602443 G → w947733 G'
def w560557 : Prop := w625587 → w866641 → w283361 → w416564 → ∀ G G', Lift G G' → v074912.v602443 G →
  w189488 G → v518328.w242247 G → v126221.w230557 G → w284779 G → w156505 G'
def w908092 : Prop := ∀ G G', Lift G G' → v074912.v602443 G → w189488 G → w857359 G → w224376 G →
  w739132 G → w947733 G → v518328.w088180 G → w702722 G'
def w443164 : Prop := w625587 → w110534 → ∀ G G', Lift G G' → w189488 G → w224376 G → w739132 G →
  w156505 G → w702722 G → w501200 G'

end w439130.V.w214750.w772755
