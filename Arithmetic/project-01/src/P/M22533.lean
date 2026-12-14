import P.M04392

set_option autoImplicit false
noncomputable section
namespace w419881.w788649
open Filter Set MvPolynomial w957154.A Matrix
section w395860
variable {ι κ M : Type}
abbrev w689164 (κ ι : Type) (e c : ℕ) := (Fin e → κ) × (Fin c → Option ι)
def v454453 {e c : ℕ} (s : κ → ℂ) (y : ι → ℂ) (w : w689164 κ ι e c) : ℂ := (∏ i, s (w.1 i)) * ∏ i, (w.2 i).elim 1 y
def v580090 [Fintype M] (a : M → ℤ) (m : M → ℂ) : ℂ := ∑ w, a w * m w
def v725453 [Fintype M] (a : M → ℤ) : ℕ := ∑ w, (a w).natAbs
def w123946 (p : Ideal (v921748 ι)) : Prop := (range fun τ => w317241 τ p).Finite
def w833697 (s : κ → v921748 ι) : Prop := ∀ τ, w731930 τ s = s
def w059429 (S : Set (ι → ℂ)) : Set (ι → ℂ) := {y | ∃ τ : v298013, τ ∘ y ∈ S}
def v601406 (A : w574571) : Prop := ∀ (κ : Type) [Fintype κ] (x : κ → ℂ) (τ : v298013), (∀ k, IsAlgebraic ℚ (x k)) → A.h (τ ∘ x) = A.h x
def w380327 [Fintype M] {X : Type} (S : Set X) (m : X → M → ℂ) (T : ℕ) (a b : M → ℤ) (q : ℕ) : Prop := 0 < q ∧ T * v725453 b ≤ q ∧ ∀ x ∈ S, q * v580090 a (m x) = v580090 b (m x)
end w395860

def w849985 : Prop := ∀ (A : w289605) (M : Type) [Fintype M] (m : M → ℂ) (a b : M → ℤ), v580090 a m ≠ 0 → (∀ T q, w380327 univ (fun _ : Unit => m) T a b q → Real.log T ≤ A.h m) ∧
  ∀ z : ℂ, z * v580090 a m = v580090 b m → A.h ![1, z] ≤ A.h m + (v725453 a + v725453 b)
def w776300 : Prop := ∀ (A : w289605) (ι κ : Type) [Fintype ι] [Fintype κ] e c (s : κ → ℂ) (y : ι → ℂ), s ≠ 0 → (v454453 s y : w689164 κ ι e c → ℂ) ≠ 0 ∧
  A.h (v454453 s y : w689164 κ ι e c → ℂ) = e * A.h s + c * A.h (ev (w255389 ι) y)

def w719271 : Prop := (∀ a : ℂ, (∀ τ : v298013, τ a = a) → a ∈ range ((↑) : ℚ → ℂ)) ∧ ∀ a : ℂ, (range fun τ : v298013 => τ a).Finite ↔ IsAlgebraic ℚ a
def w763814 : Prop := ∃ A, v601406 A
def w025473 : Prop := ∀ (ι : Type) [Fintype ι] (y : ι → ℂ), ∃ p : Ideal (v921748 ι), p.IsPrime ∧ w123946 p ∧ ∃ᶠ x in gen p, x ∈ w059429 {y}
def w275580 : Prop := ∀ (M : Type) [Fintype M] (W : Submodule ℂ (M → ℂ)), (∀ τ : v298013, ∀ w ∈ W, τ ∘ w ∈ W) → W ≤ .span ℂ {w ∈ W | ∃ a : M → ℤ, w = fun k => (a k : ℂ)}
def v642264 {n : ℕ} (P : MvPolynomial (Fin n) ℤ) : ℕ := ∑ m ∈ P.support, (P.coeff m).natAbs
def w242693 : Prop := ∀ n (P : MvPolynomial (Fin n) ℤ) (δ T : ℕ), P ≠ 0 → 0 < T → (∀ i, P.degreeOf i ≤ δ) → ∃ (a w : MvPolynomial (Fin n) ℤ) (q : ℕ), 0 < q ∧ T * v642264 w ≤ q ∧
  v642264 w ≤ (T * (2 * δ + 1) ^ n + 2) ^ 2 ^ n ∧ (∀ i, a.degreeOf i ≤ 2 * δ ∧ w.degreeOf i ≤ 2 * δ) ∧ P ∣ q • a - w ∧ (P ∣ a → w ≠ 0)
def w096297 : Prop := ∀ (A : w289605) (w : Polynomial ℂ) (L : ℝ), w ≠ 0 → (∀ i, IsIntegral ℤ (w.coeff i)) → (∀ τ : v298013, ∑ i ∈ w.support, ‖τ (w.coeff i)‖ ≤ L) →
  (w.roots.map fun z => A.h ![1, z]).sum ≤ Real.log L
def w686082 : Prop := ∀ r, ∃ c : ℝ, ∀ (ι : Type) [Fintype ι] (p : Ideal (v921748 ι)) (s : Fin (r + 1) → Fin 2 → v921748 ι) A (Λ : ℕ), v973332 p r → v601406 A → w123946 p → (∀ i, w833697 (s i) ∧ s i 1 ∉ p) →
  (w524132 p fun k : Fin (r + 1) → Fin 2 => ∏ i, s i (k i)) → (∃ᶠ y in gen p, ∑ i, A.h (ev (s i) y) ≤ c * (Λ + 1)) ∨
    ∃ (e : ℕ) (a b : w689164 (Fin (r + 1) → Fin 2) ι e 0 → ℤ) (q : ℕ), let m := fun y => v454453 (fun k => ∏ i, ev (s i) y (k i)) y
      w380327 (w142202 p) m (3 ^ (Λ * (e + 1))) a b q ∧ ∃ y ∈ w142202 p, v580090 a (m y) ≠ 0
def w928303 : Prop := w572055 fun ι _ p _ => ∀ (κ : Type) [Fintype κ] (s : κ → v921748 ι) (u v : ℕ), w123946 p → w833697 s → Sub (v657442 p (w255389 ι) ^ v) (v657442 p s ^ u) → ∃ c, ∀ j i, ∃ a b : w689164 κ ι (u * j) c → ℤ,
  (∀ y ∈ w142202 p, y i ^ (v * j) * v580090 a (v454453 (ev s y) y) = v580090 b (v454453 (ev s y) y)) ∧ ∃ y ∈ w142202 p, v580090 a (v454453 (ev s y) y) ≠ 0

end w419881.w788649
