module
public import P.M72369
public import P.M84017

@[expose] public section

noncomputable section
namespace w439130.V.w214750.v518328
open w351061 NumberField MvPolynomial w439130.V.w618655 w439130.V.w618655.Field w439130.V.v651840 w439130.V.w564828 w439130.V.w564828.v879065
open Fintype (card)
variable (G : ℕ → ℕ)

def w242247 : Prop := ∀ (E : w198150) (g : ℕ), card E.τ ≤ g →
  {f | w854558 g E.y f}.Finite ∧ {f | w854558 g E.y f}.ncard ≤ G g

def w810085 : Prop := ∀ (E : w198150) (g : ℕ) (P : Polynomial E.K) (x : E.K), card E.τ ≤ g → P ≠ 0 → P.natDegree ≤ g →
  (∀ k, w854558 g E.y (P.coeff k)) → P.eval x = 0 → w854558 (G g) E.y x

def w761419 : Prop := ∀ (E : w198150) (g : ℕ) (γ : Type) [Fintype γ] (c : γ → E.K) (x : E.K), E.w889322 g c →
  w854558 g E.y x → IsAlgebraic (gen c) x →
    (minpoly (gen c) x).natDegree ≤ G g ∧ ∀ k, w854558 (G g) E.y ((minpoly (gen c) x).coeff k : E.K)

def w014991 (E : w198150) (O : ValuationSubring E.K) (strict : Prop) (D : Derivation ℚ E.K E.K) (L : Set E.K) (g : ℕ) :
    Prop := ∀ f ∈ L, w854558 g E.y f → w352120 O strict D f

def w281902 : Prop := ∀ (E : w198150) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g : ℕ) (γ : Type)
  [Fintype γ] (c : γ → E.K), (∀ q : ℚ, (q : E.K) ∈ O) → E.w889322 g c → ∀ strict D, w014991 E O strict D (gen c) (G g) →
    w014991 E O strict D {x | IsAlgebraic (gen c) x} g

def w688094 : Prop := ∀ (E : w198150) [IsAlgClosed E.K] (g : ℕ) (γ : Type) [Fintype γ] (c : Option γ → E.K) (f : E.K),
  E.w889322 g c → f ∈ gen c → f ≠ 0 → w854558 g E.y f →
    ∃ (a : E.K) (R : Finset E.K) (n : E.K → ℤ), f = a * ∏ b ∈ R, (c none - b) ^ n b ∧ w133511 (G g) E.y R ∧
      w854558 (G g) E.y a ∧ IsAlgebraic (gen (c ∘ some)) a ∧
      ∀ b ∈ R, IsAlgebraic (gen (c ∘ some)) b ∧ (n b).natAbs ≤ G g

def w349211 : Prop := ∀ (E : w198150) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g : ℕ) (γ : Type)
  [Fintype γ] (c : Option γ → E.K), E.w889322 g c → Transcendental (gen (c ∘ some)) (c none) → ∀ strict D,
    w014991 E O strict D {x | IsAlgebraic (gen (c ∘ some)) x} (G g) →
      ∃ D' : Derivation ℚ E.K E.K, (∀ x ∈ gen (c ∘ some), D' x = D x) ∧ w014991 E O strict D' (gen c) g

def w933618 : Prop := ∀ (E : w198150) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g : ℕ) (γ : Type) [Fintype γ]
  (c : γ → E.K), (∀ q : ℚ, (q : E.K) ∈ O) → E.w889322 g c → ∀ strict D, w014991 E O strict D (gen c) (G g) →
    ∃ D' : Derivation ℚ E.K E.K, (∀ x ∈ gen c, D' x = D x) ∧ w014991 E O strict D' Set.univ g

def w249398 : Prop := ∀ (E : w198150) (g : ℕ) (α β : Type) [Fintype α] [Fintype β] (a : α → E.K) (b : β → E.K),
  E.w889322 g a → E.w889322 g b → (∀ O : ValuationSubring (AlgebraicClosure E.K), (∀ q : ℚ, (q : AlgebraicClosure E.K) ∈ O) →
    (∀ i, algebraMap E.K _ (a i) ∈ O) → ∃ k, 1 ≤ O.valuation (algebraMap E.K _ (b k))) →
  ∀ (F : Type) [Field F] [CharZero F] (z : v294081 E.K F) (w : AbsoluteValue F ℝ), w845992 (G g) E.y z →
    (∀ i, w (z.val (a i)) ≤ 1) → ∃ N ≤ G g, 0 < N ∧ ∃ k, w (N : F) ≤ w542240 w (G g) * w (z.val (b k))

def w088180 : Prop := ∀ (X : w289150) (g b : ℕ) (J : ℝ) (ξ : Fin X.s → X.K) (D : Fin X.s → Derivation ℚ X.K X.K)
  (t : Fin b → X.K), X.w131981 g (G g) J → w771384 X.κ D ξ → X.w026923 g D → (∀ i, w854558 g X.y (ξ i)) →
  AlgebraicIndependent X.κ t → (∀ k, w854558 g X.y (t k)) → ∀ w, ∃ (τ : Fin b → X.K) (B : Fin b → Fin X.s),
    (∀ k, τ k ∈ w603589 X.κ t ∧ w854558 (G g) X.y (τ k)) ∧ 1 ≤ G g * w440787 w (X.z.val (w693344 (D ∘ B) τ)) ∧
    ∀ q : Nat.Primes, w = some q → G g < q → 1 ≤ w440787 w (X.z.val (w693344 (D ∘ B) τ)) ∧
      ((∀ i, w440787 w (X.z.val (ξ i)) = 1) →
        1 < w440787 w (X.z.val (w693344 (D ∘ B) τ)) ∨ ∀ k, w440787 w (X.z.val (τ k)) = 1)

def v607959 (X : w289150) {K₁ : Type} [Field K₁] [CharZero K₁] [Algebra X.K K₁] (𝒯 : v298554 X.K K₁ X.s) : Prop :=
  𝒯.κ = X.κ ∧ 𝒯.T = X.T

def w276188 : Prop := ∀ (X : w289150) (g : ℕ) (K₁ : Type) [Field K₁] [CharZero K₁] [Algebra X.K K₁]
  (𝒯 : v298554 X.K K₁ X.s), X.v074912 g → v607959 X 𝒯 → ∃ (Φ : Finset X.K) (N : ℕ), 0 < N ∧ N ≤ G g ∧ w133511 (G g) X.y Φ ∧
    (∀ f ∈ Φ, f ≠ 0) ∧ ∀ (F : Type) [Field F] [NumberField F] (z : v294081 K₁ F),
      w845992 (G g) (algebraMap X.K K₁ ∘ X.y) z → ∀ x, w854558 g (algebraMap X.K K₁ ∘ X.y) x →
      w011663 N (z.val x) (fun a => z.val (𝒯.D a x / x)) (fun f : Φ => z.val (algebraMap X.K K₁ f))
        fun (f : Φ) a => z.val (𝒯.D a (algebraMap X.K K₁ f) / algebraMap X.K K₁ f)

def w638840 : Prop := ∀ (F Ξ : Type) [Field F] [Fintype Ξ] (w : AbsoluteValue F ℝ) (t : ℕ) (x : Ξ → F)
  (j : (Fin t → Ξ) → F), j ≠ 0 → ∃ τ : Fin t → Ξ, j τ ≠ 0 ∧ ∀ a f, w (j (Function.update τ a f)) ≤ w (j τ) ∧
    (w (x f) = 1 → w (x (τ a)) ≠ 1 → w (j (Function.update τ a f)) < w (j τ))

def w585111 : Prop := ∀ G G', Lift G G' → w242247 G'
def w082989 : Prop := ∀ G G', Lift G G' → v074912.v602443 G → w810085 G'
def w240355 : Prop := ∀ G G', Lift G G' → v074912.v602443 G → w761419 G'
def w372726 : Prop := w157996 → w691154 → w878579 → ∀ G G', v383889 1 G G' → v074912.v602443 G →
  w810085 G → w761419 G → w281902 G'
def w382002 : Prop := ∀ G G', Lift G G' → v074912.v602443 G → w810085 G → w688094 G'
def w900626 : Prop := w850248.w248227 → ∀ G G', Lift G G' → v074912.v602443 G → w242247 G → w810085 G →
  w688094 G → w349211 G'
def w285942 : Prop := ∀ G G', v383889 1 G G' → w281902 G → w349211 G → w933618 G'
def w085989 : Prop := ∀ G G', Lift G G' → v074912.v602443 G → w921464 G → w249398 G'
def w911939 : Prop := w850248.w248227 → w850248.w469660 → w995348 → w638840 →
  ∀ G G', Lift G G' → v074912.v602443 G → w242247 G → w933618 G → w249398 G → w088180 G'
def w709367 : Prop := w850248.w469660 → w995348 → w638840 → ∀ G G', Lift G G' → v074912.v602443 G →
  w242247 G → w281902 G → w249398 G → w276188 G'

end w439130.V.w214750.v518328
