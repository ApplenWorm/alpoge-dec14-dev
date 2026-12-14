import P.M12807
import P.M17326
import P.M99711
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w901613
open MvPolynomial Module E291425 Matrix
noncomputable section
variable {K : Type} [Field K] {δ : ℕ}

def w201436.up (f : w201436 K δ) (σ : K →+* w687479) (y : v954643 w687479 2) : v954643 w687479 2 := fun i => eval₂ σ y (f.F i)
def w767836 (f : w201436 K δ) (σ : K →+* w687479) (b : ℕ) (x : v954643 w687479 2) : Prop :=
  ¬ v893965 b {y : v954643 w687479 2 | y ≠ 0 ∧ ∃ (m n : ℕ) (c : w687479), (f.up σ)^[m] y = c • (f.up σ)^[n] x}
def Flat (f : w201436 K δ) (σ : K →+* w687479) (g : GL (Fin 3) w687479) (U : ℝ) : Prop := ∀ y : v954643 w687479 2,
  (∃ (m n : ℕ) (c : w687479), m < n ∧ (f.up σ)^[n] y = c • (f.up σ)^[m] y) → w955610.v818239 (g.1 *ᵥ y) ≤ U
structure w478944 (σ : K →+* w687479) (m : ℕ) where
  ι : Fin 3 → v514832 K 1
  q : v514832 K 2
  hom : (∀ i, (ι i).IsHomogeneous m) ∧ q.IsHomogeneous m
  w458269 : ∀ t : v954643 w687479 1, (∀ i, eval₂ σ t (ι i) = 0) → t = 0
  prime : Prime (MvPolynomial.map σ q)
  on : bind₁ ι q = 0
def w478944.v749107 {σ : K →+* w687479} {m : ℕ} (C : w478944 σ m) (t : v954643 w687479 1) : v954643 w687479 2 := fun i => eval₂ σ t (C.ι i)
structure w572913 (f : w201436 K δ) (σ : K →+* w687479) (b D n J : ℕ) where
  (m e : ℕ → ℕ)
  C : ∀ j, w478944 σ (m j)
  φ : ∀ j, v838904 K 1 (e j)
  X : ℕ → Set (v954643 K 1)
  le : ∀ j ≤ J, m j ≤ D
  step : ∀ j < J, e j * m (j + 1) = δ * m j ∧ e j ≤ δ ^ 2 ∧ (φ j).v006515 (X j) (X (j + 1)) ∧
    ∃ c : K, ∀ i, bind₁ (φ j).F ((C (j + 1)).ι i) = MvPolynomial.C c * bind₁ (C j).ι (f.F i)
  ne : ∀ i ≤ J, ∀ j ≤ J, (C i).q ∣ (C j).q → i = j
  gen : ∀ j ≤ J, v893965 n (X j) ∧ ∀ t ∈ X j, t ≠ 0 ∧ f.v930451 fun i => eval t ((C j).ι i)
  one : ∀ j ≤ J, ∀ t t', t ≠ 0 → t' ≠ 0 → w767836 f σ b ((C j).v749107 t) → w767836 f σ b ((C j).v749107 t') → ∃ c : w687479, t' = c • t

def w063013 : Prop := ∀ δ b, 2 ≤ δ → ∃ q c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : w201436 K δ) (σ : K →+* w687479) (D n J : ℕ)
  (S : Finset (Projectivization K (Fin 3 → K))), ¬ v893965 D {x : v954643 K 2 | x ≠ 0 ∧ f.v930451 x} → (∀ P ∈ S, f.v930451 P.rep) →
  c * ((finrank ℚ K + D + n) * δ ^ J) ^ c < S.card →
    (∃ H₀ : ℝ, ∀ T, ∃ C : v887503 K q n T, ∀ ν ≤ T, w135607 H₀ (C.Y ν)) ∨ Nonempty (w572913 f σ b D n J)
def w785375 : Prop := w616241.w878797 → w063013
def w643685 : Prop := ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* w687479) (m : ℕ) (C : w478944 σ m) (X : Set (v954643 K 1))
  (g : GL (Fin 3) w687479) (U : ℝ), 1 ≤ U → v893965 (c * m ^ c) X → (∀ t ∈ X, w955610.v818239 (g.1 *ᵥ C.v749107 (σ ∘ t)) ≤ U) →
    ∃ u : GL (Fin 2) K, ∀ t ∈ X, ht (u.1 *ᵥ t) ≤ c * ((finrank ℚ K : ℝ) * m) ^ c * U
def w898467 : Prop := w262917 → w643685
def w813414 : Prop := ∀ δ, 2 ≤ δ → ∃ b c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : w201436 K δ) (σ : K →+* w687479) (D J : ℕ)
  (C : w572913 f σ b D (c * (finrank ℚ K * D) ^ c) (3 * J)) (g : GL (Fin 3) w687479) (U τ : ℝ), c * D ^ c ≤ δ ^ J → 1 ≤ τ → 1 ≤ U →
    Flat f σ g U → (∀ j ≤ 3 * J, w135607 τ (C.X j)) → ∃ g', Flat f σ g' (c * (D : ℝ) ^ c * (τ + U / (δ : ℝ) ^ J))
def w326958 : Prop := w262917 → w616241.w878797 → w813414
def w425258 : Prop := w721538 → w063013 → w643685 → w131804 → w813414 → w759970

end
end w901613
