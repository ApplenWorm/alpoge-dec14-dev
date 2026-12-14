import Mathlib
import P.M12807
import P.M39456
set_option autoImplicit false
noncomputable section
namespace w901613.L
open MvPolynomial
open E291425

section
variable {k : Type} [Field k] {N : ℕ}
def v050344 (f : E291425.v838904 k N) (q : w704041 k N) : Prop := ∃ c : k, f.pull q = C c * q ^ f.d
def v601406 (f : E291425.v838904 k N) (q : w704041 k N) : Prop := Prime q ∧ w042895 q ∧ ∃ l, 0 < l ∧ v050344 (f.pow l) q
def v033979 (f : E291425.v838904 k N) : Prop := ∃ q q', v601406 f q ∧ v601406 f q' ∧ ¬ Associated q q'
def v957874 (n : Fin (N + 1) → k) : w704041 k N := ∑ i, C (n i) * X i
def w455305 (v : Fin (N + 1) → k) (q : w704041 k N) : w704041 k N := ∑ i, C (v i) * pderiv i q
def w460606 (A B D : w704041 k 2) : Prop := ∀ y, eval y A = 0 → eval y B = 0 → eval y D = 0 → y = 0
end
abbrev P (N : ℕ) := w704041 w687479 N
abbrev w463224 (N : ℕ) := E291425.v838904 w687479 N

def w364396 : Prop := ∀ N (f : w463224 N) (p : P N), Prime p → ∃ q, Prime q ∧ ∀ a, p ∣ f.pull a ↔ q ∣ a
def w193504 : Prop := (∀ A B : P 1, (∀ y, eval y A = 0 → eval y B = 0 → y = 0) → IsRelPrime A B) ∧
  ∀ n : Fin 3 → w687479, n ≠ 0 → Prime (v957874 n) ∧ ∀ A : P 2, (eval 0 A = 0 → ∃ y, y ≠ 0 ∧ eval y (v957874 n) = 0 ∧ eval y A = 0) ∧
    ∀ p s, n = crossProduct p s → (∀ a b : w687479, eval (a • p + b • s) A = 0) → v957874 n ∣ A
def w355539 : Prop := ∀ (A B D u : P 2) (n : ℕ), w042895 A → w042895 B → w042895 D → 0 < A.totalDegree → 0 < B.totalDegree →
  0 < D.totalDegree → w460606 A B D → D ^ n * u ∈ Ideal.span {A, B} → u ∈ Ideal.span {A, B}
def w812281 : Prop := w193504 → w355539
def w412175 : Prop := ∀ N (f : w463224 N), 2 ≤ f.d → (∀ q, Prime q → v050344 f q → q ^ (f.d - 1) ∣ f.v511422) ∧
  (∀ q l n, v050344 (f.pow l) q → v050344 (f.pow (l * n)) q) ∧
  ∀ s : Finset (P N), (∀ q ∈ s, v601406 f q) → (∀ q ∈ s, ∀ q' ∈ s, Associated q q' → q = q') → ∑ q ∈ s, q.totalDegree ≤ N + 1
def w277860 : Prop := w364396 → w412175
def w687109 : Prop := ∀ N (f : w463224 N) (M q : P N), w042895 M → v050344 f M → Prime q → q ∣ M → v601406 f q
def w340818 : Prop := w364396 → w687109
def w276437 : Prop := ∀ (f : w463224 2) (q : P 2), 2 ≤ f.d → Prime q → q.IsHomogeneous 2 → ¬ v050344 f q
def w535231 : Prop := w193504 → w355539 → w276437
def w316072 : Prop := ∀ q : P 2, Prime q → q.IsHomogeneous 3 → ∃ v w n : Fin 3 → w687479, v ≠ 0 ∧ n ≠ 0 ∧ v957874 n ∣ w455305 v q ∧
  w460606 (v957874 n) (w455305 w q) q
def w170719 : Prop := w193504 → w316072
def w472383 : Prop := ∀ (f : w463224 2) (q : P 2), 2 ≤ f.d → Prime q → q.IsHomogeneous 3 → ¬ v050344 f q
def w839182 : Prop := w364396 → w193504 → w355539 → w412175 → w316072 → w472383
def w547352 : Prop := ∀ (σ R : Type) [CommRing R] [Algebra w687479 R] (g : σ → Polynomial R) (b : σ → ℕ) (φ : MvPolynomial σ w687479)
  (n : ℕ), (∀ i, (g i).natDegree ≤ b i) → weightedTotalDegree b φ ≤ n → (aeval g φ).natDegree ≤ n ∧
    (aeval g φ).coeff n = aeval (fun i => (g i).coeff (b i)) (weightedHomogeneousComponent b n φ)
def w207974 : Prop := ∀ (f f' : w463224 2) (G H : Fin 3 → P 2) (e e' : ℕ), 3 ≤ f.d → f'.d = f.d → 0 < e → 0 < e' →
  (∀ i, (G i).IsHomogeneous e ∧ (H i).IsHomogeneous e') → f.F 2 = X 2 ^ f.d → f'.F 2 = X 2 ^ f.d → G 2 = X 2 ^ e →
    H 2 = X 2 ^ e' → (∃ i, ¬ X 2 ∣ G i) → (∃ i, ¬ X 2 ∣ H i) → (∀ i, bind₁ G (H i) = X 2 ^ (e * e' - 1) * X i) →
    (∀ i, bind₁ H (G i) = X 2 ^ (e * e' - 1) * X i) → (∀ i, bind₁ G (f'.F i) = f.pull (G i)) → e = 1
def w693898 : Prop := w193504 → w547352 → w207974
def w157879 : Prop := ∀ N (k : ℕ) (γ : Fin (N + 1) → P N), 1 ≤ N → w450223 k γ → ∃ (G H : Fin (N + 1) → P N) (h M M' : P N) (e e' : ℕ),
  h ≠ 0 ∧ (∀ i, γ i = h * G i ∧ (G i).IsHomogeneous e ∧ (H i).IsHomogeneous e') ∧ w042895 M ∧ w042895 M' ∧
    (∀ p, Prime p → (∃ i, ¬ p ∣ G i) ∧ ∃ i, ¬ p ∣ H i) ∧ (∀ i, bind₁ G (H i) = M * X i ∧ bind₁ H (G i) = M' * X i) ∧
    M.totalDegree + 1 = e * e' ∧ bind₁ G M' = M ^ e ∧ Function.Injective (bind₁ G) ∧ (e = 1 → w900565 γ)
def w234798 : Prop := w193504 → w157879 → w866352
def w811879 : Prop := ∀ (f f' : w463224 2) (k : ℕ) (γ : Fin 3 → P 2), 2 ≤ f.d → f'.d = f.d → w450223 k γ →
  (∀ i j, f.pull (γ i) * bind₁ γ (f'.F j) = f.pull (γ j) * bind₁ γ (f'.F i)) → w900565 γ ∨ v033979 f ∨ v033979 f'
def w170018 : Prop := w364396 → w412175 → w687109 → w276437 → w472383 → w207974 → w157879 → w811879
def w838171 : Prop := ∃ c : ℕ, ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : w201436 K δ) (σ : K →+* w687479) (g : w463224 2),
  g.d = δ → (∀ i, g.F i = map σ (f.F i)) → v033979 g → ¬ v893965 (c * Module.finrank ℚ K ^ 4) {x : v954643 K 2 | x ≠ 0 ∧ f.v930451 x}
def w439448 : Prop := w412175 → w276437 → w472383 → w838171
def w547508 : Prop := w811879 → w838171 → w013658

end w901613.L
