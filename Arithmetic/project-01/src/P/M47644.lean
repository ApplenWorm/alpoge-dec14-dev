import P.M08980
import P.M99866

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w042895
open w357961 w357961.w560388.w846893 MvPolynomial NumberField w439130.v896959 w439130.w000119

def w375800 : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (r K : ℕ) (G : MvPolynomial (Fin 2) R) (s₀ n₀ M : R) (i : Fin 5),
    map f (w597723 r K G s₀ n₀ M i) = w597723 r K (map f G) (f s₀) (f n₀) (f M) i

def w481252 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : 𝓞 F) (o : ℝ), 2 ≤ r →
    G.IsHomogeneous q → 0 ≤ o → (∀ c, w168457 (G.coeff c) ≤ o) → r * w168457 s₀ ≤ o → w168457 n₀ ≤ o → w168457 M ≤ o →
    ∀ i, (w597723 r K G s₀ n₀ M i).totalDegree ≤ q + r ^ 4 + K + 1 ∧
      ∀ c, w168457 ((w597723 r K G s₀ n₀ M i).coeff c) ≤ 2 * o

def w246908 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), w168457 (x * y) ≤ w168457 x + w168457 y ∧ w370835 x ≤ w168457 x

def w682044 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {ι : Type} (n : ℕ) (z : ι → v608917 p) (a : ι) (E : ℕ), 0 < n → IsUnit (z a) →
    ev (w080701.w702044 p) (fun _ : ι => n) z (w199037 p (fun _ : ι => n) (w080701.w702044 p) (X a ^ E)) ≠ 0

def w272142 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q j : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ), 1 ≤ q → G.IsHomogeneous q →
    Squarefree (map (algebraMap (𝓞 F) F) G) → eval ![0, 1] (w051846 j G) ≠ 0 → 0 ≤ B →
    (∀ i, w168457 ((w051846 j G).coeff i) ≤ B) →
    ∃ (w965044 : 𝓞 F) (u w : Polynomial (𝓞 F)), w965044 ≠ 0 ∧
      u * w193011 (w051846 j G) + w * Polynomial.derivative (w193011 (w051846 j G)) = Polynomial.C w965044 ∧
      w168457 w965044 ≤ 8 * q ^ 2 * (B + 1)

def w541874 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* v608917 p) (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (w965044 : 𝓞 F) (u w : Polynomial (𝓞 F)), 1 ≤ q → G.IsHomogeneous q →
    u * w193011 G + w * Polynomial.derivative (w193011 G) = Polynomial.C w965044 → IsUnit (σ (eval ![0, 1] G)) →
    IsUnit (σ w965044) → ∃ θ : Fin q → v608917 p, Function.Injective (fun v => (θ v).coeff 0) ∧
      map σ G = w328949 (σ (eval ![0, 1] G)) θ

def w131092 (s : ℕ) (w187845 kf : ℕ → ℕ) (q n : ℕ) : ℕ :=
  w160667 s (w187845 (w246861 s q n)) (kf (w246861 s q n)) 1 q n

def w242830 (B : ℕ → ℕ) (s : ℕ) (w187845 kf : ℕ → ℕ) (q n : ℕ) : ℕ :=
  100 * (q + w265872 q n) ^ 5 * (3 * w701306 q s (w246861 s q n) (w187845 (w246861 s q n)) + 9 + B (w131092 s w187845 kf q n)) +
    B (w131092 s w187845 kf q n)

def w023345 : Prop :=
  w072961 → w399591 → w249830 → ∀ (B : ℕ → ℕ) (s : ℕ) (w187845 kf : ℕ → ℕ) (q n : ℕ), 3 ≤ q →
    w316428 q s w187845 kf → w984917 B → w074723 q (1 / (n + 1)) (w242830 B s w187845 kf q n)

def w537872 : Prop :=
  w375800 → w481252 → w246908 → w682044 → w272142 → w541874 → w023345

end w439130.w906888.w042895
