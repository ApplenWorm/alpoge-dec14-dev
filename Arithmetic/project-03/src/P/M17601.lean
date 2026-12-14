import P.M25731
import P.M52103
import P.M74768
import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point

noncomputable section
namespace w439130.w611278.Dual
open AlgebraicGeometry NumberField w681870 w217432 v790910 w123946 MvPolynomial

def w531524 {K : Type} [Field K] (A : w864268 K) : Prop := ∃ 𝒩 : w611878 A (𝓞 K), IsProper 𝒩.hom

def w155026 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (a : K →+* L)
  (A : w864268 K), w531524 A → ∃ (A' : w864268 L) (ψ : A.v777681 →+* A'.v777681),
    w765773 a (algebraMap K _) (algebraMap L _) ψ ∧ w531524 A'

def w492558 : Prop := ∀ (K : w870640) [NumberField K], (∃ A : w864268 K, A.dim = 0 ∧ w531524 A) ∧
  ∀ A B : w864268 K, w531524 A → w531524 B →
    ∃ C : w864268 K, C.dim = A.dim + B.dim ∧ w531524 C

def w088232 : Prop := ∀ (W : WeierstrassCurve.Projective w340002) [W.IsElliptic] (x : W.Point → Fin 3 → w340002),
  (∀ P, P.point = ⟦x P⟧) →
    v602443 (RingHom.id w340002) (fun (a : W.Point × W.Point) (j : Fin 2) => x (![a.1, a.2] j)) fun a => x (a.1 - a.2)

def w387226 : Prop := ∀ (W : WeierstrassCurve.Projective w340002) [W.IsElliptic], Prime W.polynomial ∧
  (∀ p : MvPolynomial (Fin 3) w340002, (∀ y, W.Equation y → eval y p = 0) → W.polynomial ∣ p) ∧
  (∀ y, y ≠ 0 → W.Equation y → W.Nonsingular y) ∧ Nat.card {P : W.Point // 2 • P = 0} = 4

def w718939 {K : w870640} (A : w589644 K) (c : v209447 A.X (Fin 3)) (f : MvPolynomial (Fin 3) K) : Prop :=
  ∀ (R : Type) [CommRing R] (e : K →+* R) (y : Fin 3 → R), (∃ j, IsUnit (y j)) →
    ((∃ P : w300491 A e, c.w588642 P.v207258 y) ↔ eval₂ e y f = 0)

def w812402 : Prop := w088232 → w387226 → ∀ (K : w870640) [NumberField K] (W : WeierstrassCurve.Projective K)
  [W.IsElliptic], ∃ (A : w589644 K) (c : v209447 A.X (Fin 3)), v790910.dim A = 1 ∧ w718939 A c W.polynomial

def w146436 : Prop := ∀ (O B : Type) [CommRing O] [CommRing B] [Algebra O B] (W : WeierstrassCurve.Projective O)
  (k : Fin 3) (φ : MvPolynomial (Fin 3) O →ₐ[O] B), IsUnit W.Δ → Function.Surjective φ →
    RingHom.ker φ = Ideal.span {W.polynomial, X k - 1} → Algebra.Smooth O B

def w072280 : Prop := w146436 → ∀ (K : w870640) [NumberField K] (W : WeierstrassCurve.Projective (𝓞 K)) (A : w589644 K)
  (c : v209447 A.X (Fin 3)), IsUnit W.Δ → w718939 A c (map (algebraMap (𝓞 K) K) W.polynomial) →
    w531524 (⟨A.X, A.grp, A.proper, A.integral⟩ : w864268 K)

def w503450 : Prop := w155026 → w492558 → w088232 → w387226 → w812402 → w146436 →
  w072280 → w918756

end w439130.w611278.Dual
