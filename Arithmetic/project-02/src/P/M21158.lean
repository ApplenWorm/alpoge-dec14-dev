import P.M66492

noncomputable section

namespace w439130.w893729.Val

open Module w902588 IntermediateField Polynomial
open scoped NNReal Classical

abbrev v115716 {k : Type} [Field k] (β : Valuation k ℝ≥0) : k → ℝ := fun a => β a

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def v930162 (β : Valuation k ℝ≥0) (x : K) (c : k) (ρ : ℝ) (w : Valuation K ℝ≥0) : Prop :=
  ∀ p, (w (aeval x p) : ℝ) = w290733 (v115716 β) p c ρ

def w101466 (X : Frame k K) (φ : K) : Prop := aeval (AdjoinSimple.gen k X.x) (v159054 X φ) = Algebra.trace k⟮X.x⟯ K φ

def w398963 (X : Frame k K) (c : k) (η : K) : k := ∑ᶠ (y : w877358 k K) (_ : y.v494659 1 (X.x - algebraMap k K c)), X.v163401 y η

def w348245 {s : ℕ} (b r : Fin s → k) : k[X] := ∑ i, C (r i) * ∏ j ∈ Finset.univ.erase i, (Polynomial.X - C (b j))

structure w849874 (β : Valuation k ℝ≥0) (c : k) (ρ : ℝ) : Prop where
  coeff : ∀ p j, β ((taylor c p).coeff j) * ρ ^ j ≤ w290733 (v115716 β) p c ρ
  w571671 : ∀ p, ∃ j, w290733 (v115716 β) p c ρ = β ((taylor c p).coeff j) * ρ ^ j
  zero : ∀ p, w290733 (v115716 β) p c ρ = 0 ↔ p = 0
  add : ∀ p q, w290733 (v115716 β) (p + q) c ρ ≤ max (w290733 (v115716 β) p c ρ) (w290733 (v115716 β) q c ρ)
  mul : ∀ p q, w290733 (v115716 β) (p * q) c ρ = w290733 (v115716 β) p c ρ * w290733 (v115716 β) q c ρ
  const : ∀ a, w290733 (v115716 β) (C a) c ρ = β a
  lin : ∀ a, w290733 (v115716 β) (Polynomial.X - C a) c ρ = max ρ (β (c - a))
  w107538 : ∀ p, w290733 (v115716 β) (derivative p) c ρ * ρ ≤ w290733 (v115716 β) p c ρ

def w501129 (p : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (_ : Frame k K) (s : ℕ), (Fin s → k) → Prop) :
    Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [w030724 k K] (X : Frame k K) (s : ℕ) (b : Fin s → k),
  v782116 X b → p k K X s b

def w262639 : Prop := ∀ (k : Type) [Field k] (v : AbsoluteValue k ℝ), (∀ n : ℕ, v n ≤ 1) →
  ∃ β : Valuation k ℝ≥0, ⇑v = v115716 β

def w787180 : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (c : k) (ρ : ℝ), 0 < ρ → w849874 β c ρ

def w801910 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (β : Valuation k ℝ≥0) (x : K) (c : k),
  (∀ ρ > 0, Transcendental k x → Algebra.IsAlgebraic k⟮x⟯ K → ∃ w, v930162 β x c ρ w) ∧
  (IsAlgClosed k → ∀ e ≠ 0, ∀ w, v930162 β x c (β e) w ↔ w549286 β w ((x - algebraMap k K c) / algebraMap k K e))

def w580283 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [CharZero k]
  (w₀ : Valuation K ℝ≥0) (φ : K), ∃ w : Valuation K ℝ≥0, (∀ a, w (algebraMap k K a) = w₀ (algebraMap k K a)) ∧
    ∀ i : ℕ, w₀ (algebraMap k K (Algebra.trace k K (φ ^ i))) ≤ w φ ^ i

def v184042 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [CharZero k] (φ : K),
  ∃ e : ℕ → k, e 0 = 1 ∧ (∀ j : ℕ, j * e j = -∑ i ∈ Finset.range j, e i * Algebra.trace k K (φ ^ (j - i))) ∧
    ∑ j ∈ Finset.range (finrank k K + 1), e j • φ ^ (finrank k K - j) = 0

def w986403 : Prop := ∀ (k K Γ : Type) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [CharZero k]
  [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ) (φ : K) (γ : Γ) (N : ℕ), finrank k K ≤ N → w (N.factorial : K) = 1 →
    (∀ i < finrank k K, w (algebraMap k K (Algebra.trace k K (φ ^ (i + 1)))) ≤ γ ^ (i + 1)) → w φ ≤ γ

def w874252 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [w030724 k K] (X : Frame k K) (φ : K),
  (∀ y : w877358 k K, y.v494659 0 X.x → y.v494659 0 φ) → w101466 X φ ∧
    ∀ m : ℕ, (∀ y : w877358 k K, ¬y.v494659 0 X.x → y.v494659 (m * y.v121985 X.x) φ) → (v159054 X φ).natDegree ≤ m

def w771053 : Prop := w501129 fun k K _ _ _ X _ b => ∀ φ, (∀ y : w877358 k K, y.v494659 0 X.x → y.v494659 0 φ) →
  ∀ c ∉ Set.range b, (v159054 X φ).eval c = ∑ᶠ (y : w877358 k K) (_ : y.v494659 1 (X.x - algebraMap k K c)), y.val φ

def w930170 : Prop := w501129 fun k K _ _ _ X _ b => Transcendental k X.x ∧ FiniteDimensional k⟮X.x⟯ K ∧ 0 < v957260 X ∧
  (∀ c, {y : w877358 k K | y.v494659 1 (X.x - algebraMap k K c)}.Finite) ∧ ∀ y : w877358 k K,
    (¬y.v494659 0 X.x → X.K y = -2 ∧ ∀ c, y.v121985 (X.x - algebraMap k K c) = -1) ∧
    ∀ c, y.v494659 1 (X.x - algebraMap k K c) → y.v494659 0 X.x ∧ y.val X.x = c ∧ X.K y = y.v121985 (X.x - algebraMap k K c) - 1 ∧
      (c ∉ Set.range b → X.K y = 0) ∧ ∀ c' ≠ c, y.v121985 (X.x - algebraMap k K c') = 0

def w863494 : Prop := w501129 fun _ _ _ _ _ X s b => ∀ w : ℕ, ∀ φ ∈ X.R w 0, ∀ i : ℕ,
  w101466 X ((φ * v809484 X b ^ w) ^ i) ∧ (v159054 X ((φ * v809484 X b ^ w) ^ i)).natDegree ≤ (s - 2) * w * i

def w269124 : Prop := w501129 fun k K _ _ _ X _ b => ∀ η ∈ X.R 2 0, ∑ i, w398963 X (b i) η = 0 ∧ ∀ c ∉ Set.range b,
  ∑ᶠ (y : w877358 k K) (_ : y.v494659 1 (X.x - algebraMap k K c)), y.val η = ∑ i, w398963 X (b i) η / (c - b i)

def v415492 : Prop := w501129 fun _ _ _ _ _ X _ b => ∀ η ∈ X.R 2 0, w101466 X (η * v809484 X b) ∧
  v159054 X (η * v809484 X b) = w348245 b (fun i => w398963 X (b i) η) ∧
  v159054 X (η * v809484 X b ^ 2) = w348245 b (fun i => w398963 X (b i) η) * ∏ j, (Polynomial.X - C (b j)) ∧
  ∀ u, v908891 X b u η = ∑ i, u i * w398963 X (b i) η

def w136960 : Prop := w501129 fun k K _ _ _ X _ b => ∀ (d : Derivation ℤ k k) (a : Derivation ℤ K K), w076961 d a →
  a X.x = 0 → ∀ η ∈ X.R 2 0, w076561 X a η = -∑ i, d (b i) * w398963 X (b i) η

def w735106 : Prop := w501129 fun k _ _ _ _ X _ b => ∀ v : k → ℝ, (∀ a, 0 ≤ v a) → v 0 = 0 →
  (∀ a a', v (a * a') = v a * v a') → ∀ w : ℕ, ∀ φ ∈ X.R w 0, ∀ a : k,
    (∀ c ρ, 0 ≤ ρ → 0 ≤ w648733 v X b w φ c ρ ∧ w648733 v X b w (a • φ) c ρ = v a * w648733 v X b w φ c ρ) ∧
      0 ≤ w482155 v X b w φ ∧ w482155 v X b w (a • φ) = v a * w482155 v X b w φ

def w911027 : Prop := w501129 fun k _ _ _ _ X _ b => ∀ (β : Valuation k ℝ≥0) (w : ℕ), ∀ φ ∈ X.R w 0, ∀ c, ∀ ρ > 0,
  ∃ ν, v930162 β X.x c ρ ν ∧ w648733 (v115716 β) X b w φ c ρ ≤ ν φ * ρ ^ w

def w098372 : Prop := w501129 fun k _ _ _ _ X _ b => ∀ (β : Valuation k ℝ≥0) (N w : ℕ), v957260 X ≤ N → β (N.factorial : k) = 1 →
  ∀ φ ∈ X.R w 0, ∀ c, ∀ ρ > 0, ∀ ν, v930162 β X.x c ρ ν → ν φ * ρ ^ w ≤ w648733 (v115716 β) X b w φ c ρ

def w703609 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (β : Valuation k ℝ≥0) (V : ValuationSubring K)
  (x : K) (s m : ℕ) (b : Fin s → k) (i : Fin s) (p : k[X]), (∀ a, algebraMap k K a ∈ V ↔ β a ≤ 1) →
  Function.Injective b → 2 ≤ s → (∀ c, x ≠ algebraMap k K c) → p.natDegree ≤ (s - 1) * m →
  (∀ j, V.valuation (x - algebraMap k K (b i)) ≤ V.valuation (x - algebraMap k K (b j))) →
  (∀ j ≠ i, w290733 (v115716 β) p (b i) (β (b i - b j)) ≤
    (∏ l ∈ Finset.univ.erase i, max (β (b i - b j)) (β (b i - b l)) : ℝ≥0) ^ m) →
      aeval x p / (∏ l ∈ Finset.univ.erase i, (x - algebraMap k K (b l))) ^ m ∈ V

def w229118 : Prop := w501129 fun k K _ _ _ X _ b => ∀ (β : Valuation k ℝ≥0) (N w : ℕ) (V : ValuationSubring K),
  v957260 X ≤ N → β (N.factorial : k) = 1 → (∀ a, algebraMap k K a ∈ V ↔ β a ≤ 1) → ∀ φ ∈ X.R w 0, w482155 (v115716 β) X b w φ ≤ 1 →
    ∃ i, φ * (X.x - algebraMap k K (b i)) ^ w ∈ V

def v716786 : Prop := ∀ (E : Type) [Field E] [IsAlgClosed E] [CharZero E] (w : Valuation E ℝ≥0) (f : E[X]) (N : ℕ)
  (α α' : E), f ≠ 0 → f.natDegree ≤ N → f.IsRoot α → f.IsRoot α' → α ≠ α' →
    ∃ a, (derivative f).IsRoot a ∧ w (N.factorial : E) * w (α - a) ≤ w (α - α')

def w428741 : Prop := ∀ (E : Type) [Field E] (w : Valuation E ℝ≥0) (D : Derivation ℤ E E) (α : E) (R : Multiset E)
  (κ γ : ℝ≥0), (∀ a ∈ R, κ * max (w α) (w a) ≤ w (α - a)) → α ≠ 0 →
  (∀ j, γ * w (D (((α ::ₘ R).map fun a => Polynomial.X - C a).prod.coeff j)) ≤
    w (((α ::ₘ R).map fun a => Polynomial.X - C a).prod.coeff j)) → γ * κ ^ R.card * w (D α) ≤ w α

def w442651 : Prop := ∀ (E : Type) [Field E] [IsAlgClosed E] [CharZero E] (w : Valuation E ℝ≥0) (D : Derivation ℤ E E)
  (k : Subfield E) (γ : ℝ≥0) (N : ℕ), (∀ a ∈ k, γ * w (D a) ≤ w a) → ∀ α : E, IsIntegral k α →
    (minpoly k α).natDegree ≤ N → γ * w (N.factorial : E) ^ N ^ 2 * w (D α) ≤ w α

def w733139 : Prop := w501129 fun k _ _ _ _ X _ _ => ∀ (β : Valuation k ℝ≥0) (N : ℕ), v957260 X ≤ N → ∀ c, ∀ ρ > 0, ∀ ν,
  v930162 β X.x c ρ ν → ∀ u, (β (N.factorial : k) : ℝ) ^ N ^ 2 * ν (X.D u) * ρ ≤ ν u

def w909014 : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (s : ℕ) (b r : Fin s → k) (c : k), ∀ ρ > (0 : ℝ),
  β (∑ i with β (b i - c) < ρ, r i) * ∏ j, max ρ (β (c - b j)) ≤ ρ * w290733 (v115716 β) (w348245 b r) c ρ

def w078970 : Prop := w501129 fun k _ _ _ _ X _ b => ∀ β : Valuation k ℝ≥0, ∀ η ∈ X.R 2 0, ∀ c, ∀ ρ > (0 : ℝ),
  β (∑ i with β (b i - c) < ρ, w398963 X (b i) η) * ρ ≤ w648733 (v115716 β) X b 2 η c ρ ∧
    β (∑ i with β (b i - c) < ρ, w398963 X (b i) η * (b i - c)) ≤ w648733 (v115716 β) X b 2 η c ρ

def w703013 : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (s : ℕ) (b : Fin s → k), Function.Injective b →
  ∃ p : Fin s → Fin s, (∀ u r : Fin s → k, ∑ i, r i = 0 →
    ∑ i, u i * r i = ∑ i, (u i - u (p i)) * ∑ l with β (b l - b i) < β (b i - b (p i)), r l) ∧
  ∀ i, p i ≠ i → ∀ l, β (b l - b (p i)) = β (b i - b (p i)) →
    ∃ j, p j = p i ∧ β (b j - b (p i)) = β (b i - b (p i)) ∧ β (b l - b j) < β (b i - b (p i)) ∧
      ∀ j', p j' = p i → β (b l - b j') < β (b i - b (p i)) → j' = j

def v883623 : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (s : ℕ) (b r u : Fin s → k), Function.Injective b →
  ∑ i, r i = 0 → (∀ i j, β (∑ l with β (b l - b i) < β (b i - b j), r l) * β (b i - b j) ≤ 1) →
  (∀ i (ρ : ℝ), β (∑ l with β (b l - b i) < ρ, r l * (b l - b i)) < 1) → (∀ π, β (v836415 b u π) ≤ 1) →
  (∀ i j l, β (b i - b j) = β (b i - b l) → β (v836415 b u (i, j) - v836415 b u (i, l)) < 1) → β (∑ i, u i * r i) < 1

def w482183 : Prop := w501129 fun k _ _ _ _ X s b => ∀ β : Valuation k ℝ≥0, ∀ η ∈ X.R 2 0,
  ∃ Λ : Fin s × Fin s → k, (∀ π, β (Λ π) ≤ w482155 (v115716 β) X b 2 η) ∧ ∀ u, v908891 X b u η = ∑ π, v836415 b u π * Λ π

def w649186 : Prop := w501129 fun k _ _ _ _ X s b => ∀ β : Valuation k ℝ≥0, ∀ η ∈ X.R 2 0, ∀ u : Fin s → k,
  (∀ i, {ρ | 0 < ρ ∧ 1 ≤ w648733 (v115716 β) X b 2 η (b i) ρ}.Finite) → (∀ π, β (v836415 b u π) ≤ 1) →
  (∀ i j l, β (b i - b j) = β (b i - b l) → β (v836415 b u (i, j) - v836415 b u (i, l)) < 1) → β (v908891 X b u η) < 1

def w099325 : Prop := ∀ (k : Type) [Field k] (v : k → ℝ) (s r : ℕ) (b : Fin s → k) (u : Fin r → Fin s → k) (n : ℕ),
  (∀ a, 0 ≤ v a) → v 1 = 1 → 0 ≤ v798554 v b u n ∧ ∀ y : ℝ, v798554 v b u n ≤ y ↔ ∀ q ≤ n,
    ∀ (σ : Fin q → Fin r) (τ : Fin q → Fin s × Fin s), v (Matrix.of fun i j => v836415 b (u (σ i)) (τ j)).det ≤ Real.exp y

def w732233 : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (s r : ℕ) (b : Fin s → k) (u : Fin r → Fin s → k)
  (c : Fin s × Fin s → k) (ρ : Fin r → k), (∀ a π, β (v836415 b (u a) π - c π * ρ a) ≤ 1) →
    ∀ n, v798554 (v115716 β) b u n ≤ v798554 (v115716 β) b u 1

def w458715 : Prop := w262639
def w069303 : Prop := w787180
def w797213 : Prop := w984841.w682758 → w787180 → w801910
def w699803 : Prop := w984841.w682758 → w580283
def w603379 : Prop := v184042
def w996182 : Prop := v184042 → w986403
def w515625 : Prop := w325526 → w874252
def w911022 : Prop := w325526 → w984841.w387482 → w930170
def w322471 : Prop := w325526 → w930170 → w874252 → w771053
def w159355 : Prop := w325526 → w930170 → w874252 → w863494
def w526469 : Prop := w325526 → w930170 → w269124
def w267156 : Prop := w325526 → w930170 → w874252 → w771053 → w269124 → v415492
def w574475 : Prop := w325526 → w930170 → w136960
def w693932 : Prop := w325526 → v436139 → w930170 → v415492 → w136960 → w073076
def w192611 : Prop := w930170 → w863494 → w735106
def w954408 : Prop := w787180 → w801910 → w580283 → w930170 → w863494 → w911027
def w910409 : Prop := w787180 → w986403 → w930170 → w863494 → w098372
def w643904 : Prop := w787180 → w703609
def w549891 : Prop := w787180 → w986403 → w930170 → w863494 → w703609 → w229118
def w904872 : Prop := w787180 → v716786
def w422988 : Prop := w787180 → w428741
def w212107 : Prop := v716786 → w428741 → w442651
def w001925 : Prop := w325526 → w984841.w682758 → w787180 → w930170 → w442651 → w733139
def w052348 : Prop := w787180 → w909014
def w975414 : Prop := w787180 → w930170 → w269124 → v415492 → w909014 → w078970
def w466282 : Prop := w703013
def w359298 : Prop := w703013 → v883623
def w723317 : Prop := w269124 → v415492 → w735106 → w078970 → w703013 → w482183
def w696285 : Prop := w269124 → v415492 → w078970 → v883623 → w649186
def w880343 : Prop := w099325
def w928903 : Prop := w099325 → w732233

structure v602443 : Prop where
  w762185 : w262639
  poly : w787180
  w739387 : w801910
  w053241 : v184042
  w811708 : w580283
  w006355 : w986403
  w795041 : w874252
  w801561 : w771053
  w308158 : w930170
  w110439 : w863494
  w604689 : w269124
  traceForm : v415492
  w478790 : w073076
  w475112 : w735106
  w141777 : w911027
  below : w098372
  w868626 : w229118
  w050328 : w733139
  w238191 : w482183
  w136120 : w649186
  pole : w099325
  w540597 : w732233

end w439130.w893729.Val
