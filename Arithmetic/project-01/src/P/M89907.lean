import P.M12807
import P.M01324
import P.M57542
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w901613.K
open MvPolynomial Module
open E291425 (w687479)
open w955610 (w001567 Over w874281)

variable {N : ℕ}
instance w086941 {ι : Type} [Fintype ι] (x : ι → w687479) : NumberField (IntermediateField.adjoin ℚ (Set.range x)) :=
  { to_finiteDimensional :=
      IntermediateField.finiteDimensional_adjoin fun a _ => (Algebra.IsAlgebraic.isAlgebraic a).isIntegral }
def v156560 {ι : Type} [Fintype ι] (x : ι → w687479) : ℝ :=
  Height.logHeight (fun i => (⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ :
    IntermediateField.adjoin ℚ (Set.range x))) / finrank ℚ (IntermediateField.adjoin ℚ (Set.range x))
def v154339 (u : w687479) : ℝ := v156560 ![u, 1]
def v679732 (a : Fin N → w687479) : ℝ := v156560 (v080706 a)
structure w693077 (E : IntermediateField ℚ w687479) (p₀ D : ℕ) (θ : ℝ) where
  X : Type
  v : X → AbsoluteValue w687479 ℝ
  τ : X → w687479 ≃+* w687479
  M : (X → ℝ) →ₗ[ℝ] ℝ
  w173738 : ∀ x, IsNonarchimedean (v x)
  int : ∀ x (n : ℕ), 1 ≤ n → n ≤ p₀ → v x n = 1
  law : ∀ x a, τ x a ∈ E → v x a ≤ 1 → v x (τ x a - a) < 1
  w938749 : ∀ x a, (minpoly ℚ a).natDegree ≤ D → v x a < 1 → v x a ≤ Real.exp (-1)
  w405995 : ∀ x, ∃ ϖ, v x ϖ = Real.exp (-1)
  one : M 1 = 1
  pos : ∀ f : X → ℝ, (∀ x, 0 ≤ f x) → (∃ C, ∀ x, f x ≤ C) → 0 ≤ M f
  w672876 : ∀ (r : ℕ) (A : Matrix (Fin r) (Fin r) w687479) (f : X → ℝ), A.det ≠ 0 → (∃ C, ∀ x, |f x| ≤ C) →
    (∀ x, f x ≤ w018216.w316019 (v x) A) → θ * M f ≤ ∑ i, v156560 (A i) + r * Real.log r
def w128421 (v : AbsoluteValue w687479 ℝ) (u u' : w687479) : ℝ :=
  Real.log (max 1 (Real.exp 1 * (v (u - u') / (max (v u) 1 * max (v u') 1))))
variable {E : IntermediateField ℚ w687479} {p₀ D : ℕ} {θ : ℝ}
def w693077.v851367 (μ : w693077 E p₀ D θ) (a b : μ.X → w687479) : ℝ := μ.M fun x => w128421 (μ.v x) (a x) (b x)
def w693077.v641011 (μ : w693077 E p₀ D θ) (c : μ.X → w687479) (ψ : (Fin N → w687479) → w687479) (a b : Fin N → w687479) : ℝ :=
  μ.v851367 (fun x => (μ.τ x).symm (c x * ψ (μ.τ x ∘ a))) fun x => c x * ψ b
def w043594 (E : IntermediateField ℚ w687479) (T : ℕ) (ψ : (Fin N → w687479) → w687479) (B : w047994 N) : Prop := ∃ A : w047994 N, w878349 E A ∧ w878349 E B ∧
  A.totalDegree ≤ T ∧ B.totalDegree ≤ T ∧ ∀ y, eval y B ≠ 0 → ψ y = eval y A / eval y B
def w582796 {Ω : Type} [Field Ω] [Algebra w687479 Ω] (ξ η : Fin N → Ω) (k : ℕ) (P : (Fin N → w687479) → (Fin N → w687479) → Prop) : Prop :=
  ∀ q : w260135 N, q.totalDegree ≤ k → aeval (Sum.elim ξ η) q ≠ 0 → ∃ a b, P a b ∧
    w001567 w687479 (Sum.elim ξ η) ≤ w001567 w687479 (Sum.elim a b) ∧ eval (Sum.elim a b) q ≠ 0
def w943200 (Φ : E291425.v838904 w687479 N) (H : ℝ) (a : Fin N → w687479) : Prop := den Φ a ≠ 0 ∧ v679732 a ≤ H ∧ v679732 (v089970 Φ a) ≤ H
def w193074 (Φ : E291425.v838904 w687479 N) (U : ℝ) (a : Fin N → w687479) : Prop := den Φ a ≠ 0 ∧ v679732 a ≤ v679732 (v089970 Φ a) + U
def w514042 (f : E291425.v838904 w687479 N) (A : w047994 N) (m : ℕ) (y : Fin N → w687479) : w687479 := eval y A / den f y ^ m
def v405171 (f : E291425.v838904 w687479 N) (n₀ : ℕ) {n : ℕ} (A : Fin n → w047994 N) (m : ℕ) : Prop := ∀ v : AbsoluteValue w687479 ℝ,
  IsNonarchimedean v → (∀ j : ℕ, 1 ≤ j → j ≤ n₀ → v j = 1) → ∀ y y', den f y ≠ 0 → den f y' ≠ 0 → v089970 f y = v089970 f y' →
    (∀ i, ∃ u, v (w514042 f (A i) m y - u) < v u ∧ v (w514042 f (A i) m y' - u) < v u) → y = y'
def Lift {K : Type} [Field K] {e : ℕ} (σ : K →+* w687479) (f : v838904 K N e) (g : E291425.v838904 w687479 N) : Prop :=
  g.d = e ∧ ∀ i, g.F i = map σ (f.F i)

structure w528174 (L : Type) [Field L] [NumberField L] (p₀ : ℕ) where
  S : Finset (NumberField.FinitePlace L)
  p : NumberField.FinitePlace L → ℕ
  τ : NumberField.FinitePlace L → L ≃+* L
  prime : ∀ w ∈ S, (p w).Prime ∧ p₀ < p w ∧ w (p w : L) < 1
  law : ∀ w ∈ S, ∀ a, w (τ w a) = w a ∧ (w a ≤ 1 → w (τ w a - a) < 1)
def w739545 {K : Type} [Field K] (σ σ' : K →+* w687479) (p₀ : ℕ) (θ : ℝ) : Prop := ∀ Y : Finset w687479,
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (j : L →+* w687479) (s s' : K →+* L), j.comp s = σ ∧ j.comp s' = σ' ∧
    (∀ y ∈ Y, y ∈ j.range) ∧ ∃ Λ : w528174 L p₀, (∀ w ∈ Λ.S, ∀ a, Λ.τ w (s a) = s' a) ∧
      θ * finrank ℚ L ≤ ∑ w ∈ Λ.S, -Real.log (w (Λ.p w : L))

def w686478 : Prop := (∀ (L ι : Type) [Field L] [NumberField L] [Fintype ι] (j : L →+* w687479) (x : ι → L),
    v156560 (j ∘ x) = Height.logHeight x / finrank ℚ L) ∧
  (∀ N (a : Fin N → w687479), 0 ≤ v679732 a ∧ (∀ l, v154339 (a l) ≤ v679732 a) ∧ ∀ H : ℝ, (∀ l, v154339 (a l) ≤ H) → v679732 a ≤ N * H) ∧
  ∀ (ι : Type) (s : Finset ι) (u : w687479) (t : ι → w687479) (H : ℝ), v154339 u ≤ H → (∀ i ∈ s, v154339 (t i) ≤ H) →
    v154339 (∑ i ∈ s, (u - t i)) ≤ s.card * (2 * H + 2)
def w593234 : Prop := ∀ (K : Type) [Field K] [NumberField K] (σ σ' : K →+* w687479) (p₀ D : ℕ) (θ : ℝ)
  (E : IntermediateField ℚ w687479) [FiniteDimensional ℚ E], 0 < θ → 1 ≤ D → w739545 σ σ' p₀ θ → ∃ μ : w693077 E p₀ D (θ / D), ∀ x a, μ.τ x (σ a) = σ' a
def w190434 : Prop := ∀ (K : Type) [Field K] (p₀ : ℕ) (θ : ℝ) (σ σ' : K →+* w687479), w739545 σ σ' p₀ θ → w739545 σ' σ p₀ θ
def w771909 : Prop := ∀ (K : Type) [Field K] [NumberField K] (p₀ : ℕ) (θ : ℝ) (K₁ : IntermediateField ℚ K), 0 ≤ θ →
  (∀ σ σ' : K →+* w687479, w739545 σ σ' p₀ θ → ∀ a ∈ K₁, σ a = σ' a) →
    w360195 K₁ ≤ (finrank ℚ K : ℝ) ^ 2 * ((finrank ℚ K : ℝ) ^ 2 * θ + 2 * p₀)
def w473181 : Prop := ∀ E p₀ D θ (μ : w693077 E p₀ D θ), (∀ a b, μ.v851367 a b = μ.v851367 b a) ∧
  (∀ a b c, μ.v851367 a c ≤ μ.v851367 a b + μ.v851367 b c) ∧ ∀ [FiniteDimensional ℚ E],
    finrank ℚ E ^ 2 ≤ D → ∀ u : μ.X → w687479, (∀ x, u x ∈ E) → μ.v851367 (fun x => (μ.τ x).symm (u x)) u = 0
def w526387 : Prop := ∀ E p₀ D θ (μ : w693077 E p₀ D θ) [FiniteDimensional ℚ E] (M : ℕ), 0 < θ → 1 ≤ M →
  finrank ℚ E ≤ D → ∃ c : Fin (2 * M + 1) → μ.X → w687479, (∀ i x, c i x ∈ E) ∧ ∀ (J : Type) (s : Finset J) (u t : J → w687479)
    (H ε : ℝ), (∀ j ∈ s, u j ∈ E ∧ u j ≠ 0 ∧ v154339 (u j) ≤ H ∧ ∀ i, μ.v851367 (fun x => c i x * u j) (fun x => c i x * t j) ≤ ε) →
    s.card * ((2 * M + 1) * ε + (2 * H + 4) / (θ * M)) < 1 → ∃ x, ∀ j ∈ s, μ.v x (t j - u j) < μ.v x (u j)
def w818606 : Prop := ∀ N, ∃ c : ℕ, ∀ E p₀ D θ (μ : w693077 E p₀ D θ) [FiniteDimensional ℚ E]
  (Φ Φ' : E291425.v838904 w687479 N) (Ω : Type) [Field Ω] [Algebra w687479 Ω] (ξ η : Fin N → Ω) (R : ℕ) (H β₀ : ℝ) (cc : μ.X → w687479) ψ B,
  2 ≤ R → R ^ c ≤ Φ.d → Φ'.d = Φ.d → finrank ℚ E ≤ R → 1 ≤ H → H ≤ θ * R → v658437 ξ → w043594 E R ψ B → aeval η B ≠ 0 →
  w582796 ξ η (Φ.d ^ c) (fun a b => w943200 Φ H a ∧ w943200 Φ' H b ∧ μ.v641011 cc ψ a b ≤ β₀) → ∃ q : w260135 N, q.totalDegree ≤ Φ.d ^ c ∧
    aeval (Sum.elim ξ η) q ≠ 0 ∧ ∀ a b, w001567 w687479 (Sum.elim ξ η) ≤ w001567 w687479 (Sum.elim a b) → eval (Sum.elim a b) q ≠ 0 →
      w943200 Φ H a → w943200 Φ' H b → μ.v641011 cc ψ a b ≤ β₀ + 1 / R
def w933428 : Prop := ∀ N, ∃ c : ℕ, ∀ (S : Set (w260135 N)) (Φ Φ' : E291425.v838904 w687479 N) (Ω : Type) [Field Ω] [Algebra w687479 Ω]
  (ξ η : Fin N → Ω) (R : ℕ) (U h₀ : ℝ), 2 ≤ R → R ^ c ≤ Φ.d → Φ'.d = Φ.d → 1 ≤ U → 0 ≤ h₀ → w943908 S R → Top S (Sum.elim ξ η) →
  v658437 ξ → (∀ l, w851393 w687479 ξ (η l)) →
  w582796 ξ η (Φ.d ^ c) (fun a b => w193074 Φ U a ∧ w193074 Φ' U b ∧ v679732 (v089970 Φ a) ≤ U ∧ ∀ l, v154339 (v089970 Φ' b l) ≤ h₀) →
  ∃ q : w260135 N, q.totalDegree ≤ Φ.d ^ c ∧ aeval (Sum.elim ξ η) q ≠ 0 ∧ ∀ a b,
    w001567 w687479 (Sum.elim ξ η) ≤ w001567 w687479 (Sum.elim a b) → eval (Sum.elim a b) q ≠ 0 → w193074 Φ U a → w193074 Φ' U b →
      ∀ l, v154339 (v089970 Φ' b l) ≤ (1 + 1 / R) * h₀ + R ^ c * (U + v679732 (v089970 Φ a))
def w056619 : Prop := ∀ N, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (e : ℕ) (f : v838904 K N e) (X Y : Set (v954643 K N)) (U : ℝ),
  2 ≤ e → 1 ≤ U → f.v006515 X Y → w135607 U X → w135607 U Y → v893965 (e ^ c) X → ∀ σ g, Lift σ f g → ∀ a, den g a ≠ 0 →
    e * v679732 a ≤ v679732 (v089970 g a) + e ^ c * U
def w973852 : Prop := ∀ N, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (e : ℕ) (f : v838904 K N e) (X Y : Set (v954643 K N)) (U : ℝ),
  2 ≤ e → 1 ≤ U → f.v006515 X Y → w135607 U X → w135607 U Y → v893965 (e ^ c) X → ∃ (n m : ℕ) (A : Fin n → MvPolynomial (Fin N) K),
    n ≤ e ^ c ∧ m ≤ e ^ c ∧ (∀ i, A i ≠ 0 ∧ (A i).totalDegree ≤ e ^ c) ∧ ∀ σ g, Lift σ f g →
      v405171 g (e ^ c) (fun i => map σ (A i)) m ∧ ∀ (a : Fin N → K) (t : K), t • v080706 a ∈ X → ∀ i,
        v154339 (w514042 g (map σ (A i)) m (σ ∘ a)) ≤ e ^ c * U

def w059429 {Ω : Type} [Field Ω] [Algebra w687479 Ω] (f : ℕ → E291425.v838904 w687479 N) (j : ℕ) (a : Fin N → Ω) (n : ℕ) : Fin N → Ω :=
  Nat.rec a (fun n b => v089970 (f (j + n)) b) n
def v364617 {Ω : Type} [Field Ω] [Algebra w687479 Ω] (f : ℕ → E291425.v838904 w687479 N) (j n : ℕ) (a : Fin N → Ω) : Prop :=
  ∀ i < n, den (f (j + i)) (w059429 f j a i) ≠ 0
structure w875043 (N L W c₀ p₀ : ℕ) where
  (D : ℕ) (θ U : ℝ)
  E : IntermediateField ℚ w687479
  μ : w693077 E p₀ D θ
  fin : FiniteDimensional ℚ E
  (f f' : ℕ → E291425.v838904 w687479 N)
  Dg : (Fin N → w687479) → (Fin N → w687479) → Prop
  (n m : ℕ → ℕ)
  A : ∀ j, Fin (n j) → w047994 N
  w799940 : finrank ℚ E ≤ W ∧ finrank ℚ E ^ 2 ≤ D
  hU : 1 ≤ U ∧ U ≤ θ * W ^ c₀
  deg : ∀ j < L, W ≤ (f j).d ∧ (f j).d ≤ W ^ 2 ∧ (f' j).d = (f j).d ∧ ∀ i, w878349 E ((f' j).F i)
  cr : ∀ j < L, ∀ a, (den (f j) a ≠ 0 → W * v679732 a ≤ v679732 (v089970 (f j) a) + U) ∧
    (den (f' j) a ≠ 0 → W * v679732 a ≤ v679732 (v089970 (f' j) a) + U)
  w318654 : ∀ j < L, n j ≤ W ^ c₀ ∧ m j ≤ W ^ c₀ ∧ v405171 (f' j) (W ^ c₀) (A j) (m j) ∧
    ∀ i, w878349 E (A j i) ∧ (A j i).totalDegree ≤ W ^ c₀
  dg : ∀ a b, Dg a b → v364617 f 0 L a ∧ v364617 f' 0 L b ∧ ∀ j ≤ L, v679732 (w059429 f 0 a j) ≤ U ∧ v679732 (w059429 f' 0 b j) ≤ U ∧
    (∀ l, w059429 f 0 a j l ∈ E ∧ w059429 f' 0 b j l ∈ E) ∧ (∀ x, μ.τ x ∘ w059429 f 0 a j = w059429 f' 0 b j) ∧
    (j < L → ∀ i, eval (w059429 f' 0 b j) (A j i) ≠ 0 ∧ v154339 (w514042 (f' j) (A j i) (m j) (w059429 f' 0 b j)) ≤ U)
def w811879 : Prop := ∀ N c₀, ∃ L k : ℕ, ∀ W, k ≤ W → ∀ w : w875043 N L W c₀ (W ^ k), ∃ (q q' : w047994 N) (G : Fin N → w047994 N), q ≠ 0 ∧
  q' ≠ 0 ∧ q.totalDegree ≤ W ^ k ∧ q'.totalDegree ≤ W ^ k ∧ (∀ l, (G l).totalDegree ≤ W ^ k) ∧
    ∀ a b, w.Dg a b → eval a q ≠ 0 → eval b q' ≠ 0 → ∀ l, eval a q * b l = eval a (G l)
def w170018 : Prop := w979360 → w299484 → w008321 → w245507 → w390190 → w969794 → w719271 → w164138 → w303248 → w686478 → w473181 → w526387 → w818606 → w933428 → w811879
def w801354 : Prop := w686478 → w593234 → w190434 → w771909 → w056619 → w973852 → w811879 → ∀ N, w370804 N

end w901613.K
