import P.M57200
import P.M73631
set_option autoImplicit false
noncomputable section
namespace w581521.w964983
open Matrix Complex Filter Topology Metric
open w810138 (w478944 ex)
open w810138.w468798 (v017302 w927159 w906474 w069117 w073487)
open MvPolynomial

def w566318 {X κ : Type} [Fintype κ] {N : ℕ} (φ : (Fin N → ℂ) → X) (f : κ → X → ℂ) : Prop :=
  Function.Injective (fderiv ℂ (fun w : Fin (N + 1) → ℂ => fun i => (1 + w 0) * f i (φ (Fin.tail w))) 0)
structure w287287 (X : Type) (N : ℕ) where
  R : ℕ → Submodule ℂ (X → ℂ)
  J : ℕ → Submodule ℂ (X → ℂ)
  ι : Type
  fin : Finite ι
  K : ι → Set (Fin N → ℂ)
  O : ι → Set (Fin N → ℂ)
  G : ι → Set (Fin N → ℂ)
  π : ι → (Fin N → ℂ) → X
  l : ι → (Fin N → ℂ) → ℂ
  r : ℕ
  t : Fin r → X → ℂ
  one : 1 ∈ R 0 ∧ ∀ i, t i ∈ R 1
  top : ∀ a, IsCompact (K a) ∧ IsOpen (O a) ∧ K a ⊆ O a ∧ O a ⊆ closure (G a) ∧ ∀ p ∈ G a, l a p ≠ 0
  ext : ∀ a j, ∀ f ∈ R j, ∃ F, AnalyticOnNhd ℂ F (O a) ∧ (∀ p ∈ O a ∩ G a, F p = l a p ^ j * f (π a p)) ∧
    (f ∈ J j → ∀ p ∈ O a \ G a, F p = 0)
  w511153 : ∀ x, ∃ a, ∃ p ∈ K a ∩ G a, ∃ μ : ℂ, μ ≠ 0 ∧ ∀ j, ∀ f ∈ R j, f x = μ ^ j * f (π a p)
  low : ∃ ε > 0, ∀ a, ∀ p ∈ K a ∩ G a, ε ≤ ‖l a p‖ * ‖fun i => t i (π a p)‖
structure w013798 (X : Type) (N : ℕ) extends w287287 X N where
  φ : X → (Fin N → ℂ) → X
  ne : Nonempty X
  mul : ∀ i j, J j ≤ R j ∧ ∀ f ∈ R i, (∀ g ∈ R j, f * g ∈ R (i + j) ∧ (f * g = 0 → f = 0 ∨ g = 0)) ∧ ∀ g ∈ J j, f * g ∈ J (i + j)
  loc : ∀ x, φ x 0 = x ∧ ∀ j, ∀ f ∈ R j, AnalyticAt ℂ (fun v => f (φ x v)) 0
  pt : ∀ x, (∃ j, ∃ χ ∈ J j, χ x ≠ 0) ∧ ∃ j, ∃ f : Fin (N + 1) → X → ℂ, 0 < j ∧ (∀ i, f i ∈ R j) ∧ w566318 (φ x) f
  wr : ∀ j (f : Fin (N + 1) → X → ℂ), (∀ i, f i ∈ R j) → ∃ e, ∃ w ∈ R e, ∀ x, w x ≠ 0 ↔ w566318 (φ x) f

def w801769 : Prop := ∀ X N (A : w287287 X N), ∃ C : ℕ, ∀ j, Module.Finite ℂ (A.R j) ∧ Module.finrank ℂ (A.R j) ≤ C * (j + 1) ^ N ∧
  ∀ f ∈ A.R j, ∃ B : ℝ, ∀ x, ‖f x‖ ≤ B * ‖fun i => A.t i x‖ ^ j
def w764201 : Prop := ∀ (X : Type) (r : ℕ) (t : Fin r → X → ℂ), ∃ (m : ℕ) (η : Fin m → X → ℂ) (C : ℝ),
  (∀ i, η i ∈ Submodule.span ℂ (Set.range t)) ∧ (∀ x, ‖fun i => t i x‖ ≤ C * ‖fun i => η i x‖) ∧
    ∀ k (P : MvPolynomial (Fin m) ℂ), P.IsHomogeneous k → (∀ x, eval (fun i => η i x) P = 0) → P = 0
def w913544 : Prop := ∀ (κ : Type) [Fintype κ] (m : ℕ) (P : Ideal (MvPolynomial κ ℂ)) (h : MvPolynomial κ ℂ) (i : Fin m → κ) (j : κ)
  (C : ℝ) (e : ℕ), P.IsPrime → h ∉ P → (∀ Q, rename i Q ∈ P → Q = 0) →
    (∀ z ∈ zeroLocus ℂ P, eval z h ≠ 0 → ‖z j‖ ≤ C * ‖z ∘ i‖ ^ e) →
    ∃ Q : Polynomial (MvPolynomial (Fin m) ℂ), Q.Monic ∧ Q.eval₂ (rename i).toRingHom (X j) ∈ P
def w073226 : Prop := w810138.F.w701412 → w913544
def w319661 : Prop := ∀ X N (A : w013798 X N) (κ : Type) [Fintype κ] (b : κ → ℕ) (u : κ → X → ℂ) (c : κ) (j : ℕ) (κ' : Type) [Fintype κ']
  (i : κ' → κ), (∀ k, u k ∈ A.R (b k)) → u c ∈ A.J (b c) → 0 < j → (∀ k, b (i k) = j) →
    (∃ C : ℝ, ∀ x, ‖fun k => A.t k x‖ ^ j ≤ C * ‖fun k => u (i k) x‖) → (∀ x, u c x ≠ 0 → w566318 (A.φ x) (u ∘ i)) →
    let S := {z : κ → ℂ | ∃ (s : ℂ) (x : X), z = fun k => s ^ b k * u k x}
    (vanishingIdeal ℂ S).IsPrime ∧ ∀ z ∈ zeroLocus ℂ (vanishingIdeal ℂ S), z c ≠ 0 → z ∈ S
def w048158 : Prop := w810138.w666576 → w801769 → w319661
def w240745 : Prop := ∀ X N (A : w013798 X N), ∃ e, ∀ j, e ≤ j →
  A.R (j + 1) ≤ Submodule.span ℂ (Set.range A.t) * A.R j ∧ A.J (j + 1) ≤ Submodule.span ℂ (Set.range A.t) * A.J j
def w783279 : Prop := w801769 → w764201 → w913544 → w319661 → w240745
def w004194 : Prop := ∀ X N (A : w013798 X N), ∃ (e r : ℕ) (θ : X → Fin r → ℂ) (𝒯 : Finset (Finset (Fin r))), 0 < e ∧
  (∀ j f, f ∈ A.R (e * j) ↔ ∃ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous j ∧ ∀ x, f x = eval (θ x) P) ∧
  w810138.F.v827334 Set.univ θ 𝒯 ∧ (∀ T ∈ 𝒯, ∃ i, T = {i} ∧ (fun x => θ x i) ∈ A.J e) ∧ ∀ x, w566318 (A.φ x) fun i y => θ y i
def w444564 : Prop := w801769 → w319661 → w240745 → w004194
def w327609 : Prop := ∀ (D : w063846) (M : ℕ) U y, 0 < M → 3 ∣ M → D.w496948 U y → ∃ (k : ℕ) (A : w287287 (D.v460018 U y) (D.w457948 U y)), 0 < k ∧
  ∀ j φ, (φ ∈ A.R j ↔ ∃ f, D.w387038 M (k * j) f ∧ φ = fun x => f x.1) ∧
    (φ ∈ A.J j ↔ ∃ f, D.w387038 M (k * j) f ∧ (∀ γ, w323984 D.L D.y₀ γ → w854751 D (k * j) (v276258 D γ (k * j) f)) ∧ φ = fun x => f x.1)
def w473800 : Prop := w883958 → N.w722121 → N.w781405 → N.w943397 → w067304 → F.w249175 → F.w311857 → F.w973823 → F.w997614 → F.w194522 → w731612 → w388141 → w412839 → w383603 → w327609
def w621137 : Prop := F.w311857 → w388141 → w418758 → w327609 → w801769 → F.w982208
def w033876 : Prop := w883958 → N.w722121 → N.w781405 → F.w249175 → F.w311857 → v783488.w832119 → v783488.v824674 → v783488.w580855 → w731612 → w388141 → w418758 → w412839 → w383603 → w671498 → w327609 →
  w004194 → w006228

end w581521.w964983
