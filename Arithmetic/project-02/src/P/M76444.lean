import P.M61483
import P.M26794
import P.M21158
import P.M49248

noncomputable section

namespace w439130.w893729.v425721

open Filter Module w902588 IntermediateField w848704
open scoped NNReal Classical Pointwise

set_option linter.unusedVariables false

def w027071 (p : ∀ (k J : Type) [Field k] [Fintype J] (r : ℕ) (_ : k → ℝ) (_ : Matrix (Fin r) J k), (J → ℝ) → Prop) :
    Prop := ∀ (k J : Type) [Field k] [Fintype J] (r : ℕ) (v : AbsoluteValue k ℝ) (A : Matrix (Fin r) J k) (ω : J → ℝ),
  IsNonarchimedean v → (∀ j, ∃ c, ω j = v c) → p k J r v A ω

def w775258 : Prop := ∀ (k J : Type) [Field k] [Fintype J] (r : ℕ) (A : Matrix (Fin r) J k),
  (LinearIndependent k A ↔ ∃ σ : Fin r → J, (A.submatrix id σ).det ≠ 0) ∧
  ∀ (v : AbsoluteValue k ℝ) (ω : J → ℝ), (∀ j, 0 ≤ ω j) →
    (∀ g : Matrix (Fin r) (Fin r) k, w085440 v (g * A) ω = v g.det * w085440 v A ω) ∧
    (∀ σ : Fin r → J, v (A.submatrix id σ).det * ∏ j, ω (σ j) ≤ w085440 v A ω) ∧ 1 ≤ v887172 v A ω ∧
    ((∃ σ : Fin r → J, w085440 v A ω = v (A.submatrix id σ).det * ∏ j, ω (σ j)) ∨ w085440 v A ω = 0) ∧
    (LinearIndependent k A → (∀ j, 0 < ω j) → 0 < w085440 v A ω)

def w216952 : Prop := w027071 fun k J _ _ r v A ω => (0 < w085440 v A ω → ∀ a,
  (⨆ i, v (a i)) ≤ v887172 v A ω * w225675 v A ω a ∧ w225675 v A ω a ≤ v887172 v A ω * ⨆ i, v (a i)) ∧
  ((∀ a, w225675 v A ω a = ⨆ i, v (a i)) → w085440 v A ω = 1 ∧ v887172 v A ω = 1)

def w260105 : Prop := w027071 fun k J _ _ r v A ω => (∃ c, w085440 v A ω = v c) ∧ (0 < w085440 v A ω → ∀ p (t : ℝ), 0 ≤ t →
  ((∀ a, w225675 v A ω a ≤ 1 → v (∑ i, a i * p i) ≤ t) ↔ w955998 v A ω p ≤ t))

def Span : Prop := w027071 fun k J _ _ r v A _ => 0 < w085440 v A 1 → ∀ y, (∃ c : J → k, (∀ j, v (c j) ≤ 1) ∧
  y = A.mulVec c) ↔ ∀ (σ : Fin r → J) i, v ((A.submatrix id σ).updateCol i y).det ≤ w085440 v A 1

section

variable {K : Type} [Field K] (A : Subfield K)

structure w148383 : Prop where
  congr : ∀ f g, w851393 A f → (∀ᶠ τ in gen K, f τ = g τ) → w851393 A g
  atom : ∀ a ∈ A, w851393 A fun τ => τ.φ a
  nat : ∀ n : ℕ, w851393 A fun _ => n
  add : ∀ f g, w851393 A f → w851393 A g → w851393 A fun τ => f τ + g τ
  sub : ∀ f g, w851393 A f → w851393 A g → w851393 A fun τ => f τ - g τ
  mul : ∀ f g, w851393 A f → w851393 A g → w851393 A fun τ => f τ * g τ
  div : ∀ f g, w851393 A f → w851393 A g → w851393 A fun τ => f τ / g τ
  det : ∀ (r : ℕ) (M : ∀ τ : v359570 K, Matrix (Fin r) (Fin r) τ.k), (∀ i j, w851393 A fun τ => M τ i j) →
    w851393 A fun τ => (M τ).det

structure w264690 : Prop where
  congr : ∀ f g, v174850 A f → (∀ᶠ τ in gen K, f τ = g τ) → v174850 A g
  atom : ∀ f, w851393 A f → v174850 A fun τ => τ.v (f τ)
  zero : v174850 A fun _ => 0
  one : v174850 A fun _ => 1
  mul : ∀ f g, v174850 A f → v174850 A g → v174850 A fun τ => f τ * g τ
  inv : ∀ f, v174850 A f → v174850 A fun τ => (f τ)⁻¹
  pow : ∀ f (n : ℕ), v174850 A f → v174850 A fun τ => f τ ^ n
  max : ∀ f g, v174850 A f → v174850 A g → v174850 A fun τ => max (f τ) (g τ)
  min : ∀ f g, v174850 A f → v174850 A g → v174850 A fun τ => min (f τ) (g τ)
  prod : ∀ (ι : Type) (s : Finset ι) (f : ι → v359570 K → ℝ), (∀ i ∈ s, v174850 A (f i)) → v174850 A fun τ => ∏ i ∈ s, f i τ
  sup : ∀ (ι : Type) [Finite ι] (f : ι → v359570 K → ℝ), (∀ i, v174850 A (f i)) → v174850 A fun τ => ⨆ i, f i τ
  inf : ∀ (ι : Type) [Finite ι] (f : ι → v359570 K → ℝ), (∀ i, v174850 A (f i)) → v174850 A fun τ => ⨅ i, f i τ

structure w679624 : Prop where
  congr : ∀ f g, w540363 A f → (∀ᶠ τ in gen K, f τ = g τ) → w540363 A g
  log : ∀ f, v174850 A f → w540363 A fun τ => Real.log (f τ)
  zero : w540363 A fun _ => 0
  add : ∀ f g, w540363 A f → w540363 A g → w540363 A fun τ => f τ + g τ
  neg : ∀ f, w540363 A f → w540363 A fun τ => -f τ
  int : ∀ f (n : ℤ), w540363 A f → w540363 A fun τ => n * f τ
  max : ∀ f g, w540363 A f → w540363 A g → w540363 A fun τ => max (f τ) (g τ)
  min : ∀ f g, w540363 A f → w540363 A g → w540363 A fun τ => min (f τ) (g τ)
  inf : ∀ (ι : Type) [Finite ι] (f : ι → v359570 K → ℝ), (∀ i, w540363 A (f i)) → w540363 A fun τ => ⨅ i, f i τ

end

def w983855 : Prop := ∀ (K : Type) [Field K] (A : Subfield K), w148383 A

def w628161 : Prop := ∀ (K : Type) [Field K] (S T : Finset K), (∀ τ : v359570 K, 0 ≤ τ.v479243 S ∧
  τ.v479243 (S ∪ T) = max (τ.v479243 S) (τ.v479243 T) ∧ (∀ a ∈ S, τ.v (τ.φ a) ≤ τ.v479243 S) ∧ (∀ a, τ.v479243 {a} = τ.v (τ.φ a)) ∧
    (S.Nonempty → ∃ a ∈ S, τ.v479243 S = τ.v (τ.φ a))) ∧
  ∀ᶠ τ in gen K, τ.v479243 (S * T) = τ.v479243 S * τ.v479243 T ∧ (0 < τ.v479243 S ↔ ∃ a ∈ S, a ≠ 0)

def w080159 : Prop := ∀ (K : Type) [Field K] (A : Subfield K), w264690 A
def w690320 : Prop := ∀ (K : Type) [Field K] (A : Subfield K), w679624 A

def w450891 : Prop := ∀ (K J : Type) [Field K] [Fintype J] (A : Subfield K) (r : ℕ)
  (M : ∀ τ : v359570 K, Matrix (Fin r) J τ.k) (ω : v359570 K → J → ℝ), (∀ i j, w851393 A fun τ => M τ i j) →
  (∀ j, v174850 A fun τ => ω τ j) → v174850 A (fun τ => w085440 τ.v (M τ) (ω τ)) ∧ v174850 A (fun τ => v887172 τ.v (M τ) (ω τ)) ∧
    ∀ p : ∀ τ : v359570 K, Fin r → τ.k, (∀ i, w851393 A fun τ => p τ i) → v174850 A fun τ => w955998 τ.v (M τ) (ω τ) (p τ)

def w072862 {K : Type} [Field K] (β : Valuation K ℝ≥0) : Prop := ∀ n : ℕ, n ≠ 0 → β n = 1

def v441415 {K : Type} [Field K] (S T : Finset K) : Prop := ∀ β : Valuation K ℝ≥0, w072862 β → ∀ s ∈ S, ∃ t ∈ T, β s ≤ β t

def w341328 : Prop := ∀ (K E : Type) [Field K] [Field E] [Algebra K E] (v : Valuation K ℝ≥0),
  ∃ w : Valuation E ℝ≥0, ∀ a, w (algebraMap K E a) = v a

def w484357 : Prop := ∀ (R M : Type) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Field M] [Algebra R M]
  [IsFractionRing R M] (c : M), c ∉ (algebraMap R M).range →
    ∃ β : Valuation M ℝ≥0, (∀ a, β (algebraMap R M a) ≤ 1) ∧ 1 < β c

def Integral : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (s : Finset K) (y : K),
  (∀ β : Valuation K ℝ≥0, w072862 β → (∀ a ∈ s, β a ≤ 1) → β y ≤ 1) → IsIntegral (Algebra.adjoin ℚ (s : Set K)) y

def v475981 : Prop := ∀ (K : Type) [Field K] [CharZero K] (s : Finset K) (y : K),
  IsIntegral (Algebra.adjoin ℚ (s : Set K)) y → ∃ M L : ℕ, M ≠ 0 ∧ ∀ᶠ τ : v359570 K in gen K,
    (∀ a ∈ s, τ.v (τ.φ a) ≤ 1) →
    τ.v M * τ.v (τ.φ y) ≤ L ∧ (IsNonarchimedean τ.v → τ.v M * τ.v (τ.φ y) ≤ 1)

def v687229 : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (S T : Finset K), v441415 S T →
  ∃ M L : ℕ, M ≠ 0 ∧ L ≠ 0 ∧ ∀ᶠ τ : v359570 K in gen K, τ.v M * τ.v479243 S ≤ L * τ.v479243 T ∧
    (IsNonarchimedean τ.v → τ.v M * τ.v479243 S ≤ τ.v479243 T)

def v864631 : Prop := ∀ (K : Type) [Field K] [CharZero K] (H S : Finset K), 1 ∈ H →
  Algebra.IsAlgebraic (adjoin ℚ (H : Set K)) K → ∃ (f : K) (n : ℕ), f ≠ 0 ∧ v441415 ({f} * S) (H ^ n)

def v840495 {K : Type} (φ : K → w687479) (S : Finset K) : ℝ := v319926 fun a : S => φ a

def w769940 (p : ∀ (I : Type) (_ : Filter I) (K : Type) [Field K] (_ : I → K → w687479) (κ : Type) [Finite κ],
    (κ → K) → Prop) : Prop := ∀ (I : Type) (U : Filter I) (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
  (φ : I → K → w687479) (κ : Type) [Finite κ] (a : κ → K), w722995 U (B := fun _ => w687479) φ →
    Algebra.IsAlgebraic (adjoin ℚ (Set.range a)) K → p I U K φ κ a

def w075803 : Prop := w769940 fun I U K _ φ κ _ a => (∀ S T : Finset K, (∃ s ∈ S, s ≠ 0) → (∃ s ∈ T, s ≠ 0) →
  (∀ᶠ i in U, 0 ≤ v840495 (φ i) S ∧ v840495 (φ i) (S * T) = v840495 (φ i) S + v840495 (φ i) T) ∧
    (v441415 S T → ∃ C, ∀ᶠ i in U, v840495 (φ i) S ≤ v840495 (φ i) T + C)) ∧ (∀ f i, v840495 (φ i) {f} = 0) ∧
  ∀ (ι : Type) [Fintype ι] (c : ι → K), ∀ᶠ i in U, v840495 (φ i) (insert 1 (Finset.univ.image c)) = ht fun j => φ i (c j)

def w573153 : Prop := w769940 fun I U K _ φ κ _ a => ∀ (ι : Type) [Finite ι] (c : ι → K),
  ∃ C, ∀ᶠ i in U, ht (fun j => φ i (c j)) ≤ C * (ht (fun t => φ i (a t)) + 1)

def w338152 : Prop := ∀ (K L Ω : Type) [Field K] [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t →
  ∀ i : K →+* Ω, (∀ A f, w540363 A f → v114827 fun b : w267866 L t => f ⟨Ω, i, w691979 b.1⟩) ∧ ∀ (S : Finset K), ∀ s ∈ S, s ≠ 0 →
    v114827 (fun b : w267866 L t => Real.log (v359570.v479243 ⟨Ω, i, w691979 b.1⟩ S)) ∧
      v463997 (fun b : w267866 L t => Real.log (v359570.v479243 ⟨Ω, i, w691979 b.1⟩ S)) = w034418.ht L t i ({s⁻¹} * S)

def v768034 : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (S T H : Finset K) (m : ℕ), 1 ∈ H →
  (∃ s ∈ S, s ≠ 0) → (∃ s ∈ T, s ≠ 0) → Algebra.IsAlgebraic (adjoin ℚ (H : Set K)) K →
  (∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t → ∀ i : K →+* Ω,
    v463997 (fun b : w267866 L t => Real.log (v359570.v479243 ⟨Ω, i, w691979 b.1⟩ T)) ≤
      v463997 fun b : w267866 L t => Real.log (v359570.v479243 ⟨Ω, i, w691979 b.1⟩ S)) →
  ∃ (f : K) (n : ℕ), f ≠ 0 ∧ v441415 ({f} * T ^ (m * n + 1)) (S ^ (m * n) * H ^ n)

def w371620 : Prop := w769940 fun I U K _ φ κ _ a => ∀ S T : Finset K, (∃ s ∈ S, s ≠ 0) → (∃ s ∈ T, s ≠ 0) →
  ∀ f : v359570 K → ℝ, (∀ᶠ τ in gen K, f τ = Real.log (τ.v479243 S) - Real.log (τ.v479243 T)) → ∀ᶠ i in U,
    v010040.w066914 fun E _ _ _ => ∀ T' : Ext E, (∀ c ∈ S ∪ T, w231743 E (φ i c)) →
      (Function.support fun v => f ⟨w687479, φ i, T'.fin v⟩).Finite ∧
        T'.v333875 (fun v => f ⟨w687479, φ i, v⟩) = finrank ℚ E * (v840495 (φ i) S - v840495 (φ i) T)

def v518328 : Prop := w769940 fun I U K _ φ κ _ a => ∀ A f, w540363 A f →
  (∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t → ∀ i : K →+* Ω,
    0 ≤ v463997 fun b : w267866 L t => f ⟨Ω, i, w691979 b.1⟩) → ∀ ε > (0 : ℝ), ∃ (C : ℝ) (Z : Finset K), (Z : Set K) ⊆ A ∧
  ∀ᶠ i in U, v010040.w066914 fun E _ _ _ => ∀ T : Ext E, (∀ c ∈ Z, w231743 E (φ i c)) →
    (Function.support fun v => f ⟨w687479, φ i, T.fin v⟩).Finite ∧
      -(finrank ℚ E * (ε * ht (fun t => φ i (a t)) + C)) ≤ T.v333875 fun v => f ⟨w687479, φ i, v⟩

def w338622 : Prop := v010040.w066914 fun F _ _ _ => ∀ (c : w687479) (p : Polynomial F), p ≠ 0 → Polynomial.aeval c p = 0 →
  ∃ M : ℕ, M ≠ 0 ∧ Real.log M ≤ p.natDegree * finrank ℚ F * ht ![c] ∧
    ∀ v : AbsoluteValue w687479 ℝ, IsNonarchimedean v → v M * v c ≤ 1

def v462320 : Prop := w769940 fun I U K _ φ κ _ a => ∀ A f, v174850 A f → ∃ C : ℝ, ∀ᶠ i in U,
  v010040.w066914 fun F _ _ _ => (∀ t, w231743 F (φ i (a t))) → ∃ M : ℕ, M ≠ 0 ∧
    Real.log M ≤ finrank ℚ F * (C * (ht (fun t => φ i (a t)) + 1)) ∧
      ∀ v : AbsoluteValue w687479 ℝ, IsNonarchimedean v → v M * f ⟨w687479, φ i, v⟩ ≤ 1

def w278869 : Prop := w775258
def w101302 : Prop := w775258 → w216952
def w113184 : Prop := w775258 → w260105
def w556550 : Prop := w775258 → Span
def w850319 : Prop := w983855
def w515864 : Prop := w628161
def w380478 : Prop := w628161 → w080159
def w495903 : Prop := w628161 → w080159 → w690320
def w670420 : Prop := w983855 → w080159 → w450891
def w624382 : Prop := w984841.w682758 → Val.w801910 → Val.w787180 → w341328
def w983802 : Prop := w484357
def w985652 : Prop := w341328 → w484357 → Integral
def w904209 : Prop := v475981
def w748449 : Prop := w628161 → Integral → v475981 → v687229
def w118639 : Prop := v864631
def w934907 : Prop := v010040.w110534 → w628161 → v687229 → w075803
def w063110 : Prop := v010040.w110534 → v864631 → w075803 → w573153
def w437757 : Prop := w900823 → w628161 → w338152
def w184368 : Prop := w900823 → w034418.Dual → w628161 → w338152 → v768034
def w348969 : Prop := v010040.w110534 → w371620
def w276543 : Prop := w900823 → w075803 → w338152 → v768034 → w371620 → v518328
def w399335 : Prop := v010040.w110534 → w338622
def w317058 : Prop := v010040.w110534 → w628161 → w573153 → w338622 → v462320

structure v602443 : Prop where
  w581994 : w775258
  w316019 : w216952
  w750514 : w260105
  span : Span
  alg : w983855
  mon : w080159
  trop : w690320
  mat : w450891
  w636613 : w573153
  w453110 : w338152
  totals : w371620
  transfer : v518328
  clear : v462320

end w439130.w893729.v425721
