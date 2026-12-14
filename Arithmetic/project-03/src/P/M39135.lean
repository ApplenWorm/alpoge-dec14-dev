module
public import P.M59558

@[expose] public section

noncomputable section
namespace w387988.w610544
open Finset NumberField IsDedekindDomain

section w480386
variable {K ι : Type} [Fintype ι]

def v296260 (b : K → ℝ) (Y : Finset K) : ℝ := ∑ u ∈ Y, b u ^ 2

def v333875 (b : ι → K → ℝ) (Y : Finset K) : ℝ := ∑ i, v296260 (b i) Y

def v668546 (b : ι → K → ℝ) (Z : Finset (ι → K)) : ℝ := ∑ z ∈ Z, ∏ i, b i (z i)

def v056680 (A : Finset K) (b : ι → K → ℝ) : Prop := ∀ i, (∀ u, 0 ≤ b i u) ∧ v296260 (b i) A ≤ 1

def w557413 (A : Finset K) (Z : Finset (ι → K)) (L : ℝ) : Prop :=
  ∀ b : ι → K → ℝ, (∀ i u, 0 ≤ b i u) → v668546 b Z ≤ L * ∏ i, √(v296260 (b i) A)

variable [AddCommGroup K]

def w445153 (A : Finset K) (Z : Finset (ι → K)) : Prop := ∀ z ∈ Z, (∀ i, z i ∈ A) ∧ ∑ i, z i = 0

def v475981 (n : ℕ) (A : Finset K) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ Z : Finset (ι → K), w445153 A Z → w557413 A Z M

open Classical in
def v701863 (A : Finset K) (b : ι → K → ℝ) (s : K) : ℝ :=
  v668546 b {x ∈ Fintype.piFinset fun _ => A | ∑ i, x i = s}

def w482626 (l : ℕ) (z : ι → K) : Prop := ∀ τ : Finset ι, #τ = l → ∑ i ∈ τ, z i ≠ 0

end w480386

def w194821 {α C : Type} [Fintype C] (ω : C → ℝ) (χ : C → α → Bool) (u u' : α) : ℝ := ∑ c with χ c u ≠ χ c u', ω c

def w114677 (f : ℝ → ℝ → ℂ) (ξ : ℤ × ℤ) : ℂ := ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
  f x y * Complex.exp (-(2 * Real.pi * Complex.I * (ξ.1 * x + ξ.2 * y)))

variable {K : Type} [Field K]

def v121985 (v : Valuation K (WithZero (Multiplicative ℤ))) (x : K) : ℤ := -WithZero.log (v x)

def w161648 (v : Valuation K (WithZero (Multiplicative ℤ))) (t t' : K) : ℤ :=
  max 0 (max (v121985 v (t - 1)) (v121985 v (t' - 1)))

structure v421866 (K : Type) [Field K] : Type 1 where
  P : Type
  [fintype : Fintype P]
  val : P → Valuation K (WithZero (Multiplicative ℤ))
  w : P → ℝ
  w_nonneg : ∀ p, 0 ≤ w p
  w199037 : K →+* K
  Γ : Set K
  w778560 : ∀ u ∈ Γ, u * w199037 u = 1
  div_mem : ∀ u ∈ Γ, ∀ u' ∈ Γ, u / u' ∈ Γ

attribute [instance] v421866.fintype

namespace v421866
variable (X : v421866 K)

def size (u : K) : ℝ := ∑ p, (|v121985 (X.val p) u| : ℤ) * X.w p

def v563674 {ι : Type} [Fintype ι] (z : ι → K) : ℝ := ∑ i, X.size (z i)

def w946033 {ι : Type} [Fintype ι] (o : K) (z : ι → K) : ℝ := ∑ i, X.size (z i / o)

open Classical in
def w464261 (S : Finset X.P) (σ u : K) (p : X.P) : ℤ :=
  w161648 (X.val p) (u / σ) (u * X.w199037 σ) -
    if p ∉ S ∧ v121985 (X.val p) σ = 0 ∧ v121985 (X.val p) (X.w199037 σ) = 0 ∧
      (v121985 (X.val p) u ≠ 0 ∨ w161648 (X.val p) (u / σ) (u * X.w199037 σ) ≠ 0) then 1 else 0

def w917848 (S : Finset X.P) (σ u : K) : ℝ := ∑ p, X.w464261 S σ u p * X.w p

open Classical in
def w889337 {ι : Type} (S : Finset X.P) (I : Finset ι) (z : ι → K) : ℝ :=
  ∑ p with p ∉ S ∧ ∀ i ∈ I, v121985 (X.val p) (z i) ≠ 0, X.w p

def w173384 (A : Finset K) (r : ℕ) (V : ℝ) : Finset K := {u ∈ A | V ≤ r * X.size u ∧ X.size u < 2 * V}

def w133511 (q B : ℕ) : Prop := (∀ U : Finset K, (∀ u ∈ U, u ∈ X.Γ ∧ X.size u ≤ q) → #U ≤ B) ∧
  ∀ (V : ℝ) (S : Finset X.P) (ι : Type) (τ : Finset ι) (z : ι → K) (U : Finset K), 1 ≤ V → ∑ p ∈ S, X.w p ≤ q * V →
    #τ ≤ q → (∀ i ∈ τ, z i ∈ X.Γ ∧ X.size (z i) ≤ 2 * V) → ∑ i ∈ τ, z i ≠ 0 →
    (∀ u ∈ U, u ∈ X.Γ ∧ X.size u ≤ 2 * V ∧ (u = ∑ i ∈ τ, z i ∨ V ≤ q * X.w917848 S (∑ i ∈ τ, z i) u)) → #U ≤ B

structure w192698 (A : Finset K) (l q B : ℕ) (M M₀ : ℝ) : Prop where
  mem : ∀ u ∈ A, u ∈ X.Γ
  neg : ∀ u ∈ A, -u ∈ A
  two_le : 2 ≤ l
  bound : v475981 (2 * l) A M
  lower : v475981 (2 * l - 2) A M₀
  w312980 : X.w133511 q B

end v421866

def w925924 (n ρ r t q : ℕ) : Prop := 0 < ρ ∧ 4 * ρ * n ^ 5 * 2 ^ n ≤ r ∧ 0 < t ∧ 2 * n * t ^ 2 ≤ q ∧ r ≤ q

def w989985 (n r t B : ℕ) (M M₀ : ℝ) : ℝ := 2 * n ^ 3 * r / t * M + n ^ 3 * 2 ^ n * √(B * M₀ * M)

def w370835 [NumberField K] (p : HeightOneSpectrum (𝓞 K)) : ℝ := Real.log (Ideal.absNorm p.asIdeal)

def w313974 [NumberField K] (w199037 : K →+* K) (Q : Finset (HeightOneSpectrum (𝓞 K))) : v421866 K where
  P := Q
  val p := p.1.valuation K
  w p := w370835 p.1
  w_nonneg _ := Real.log_natCast_nonneg _
  w199037 := w199037
  Γ := {u | u * w199037 u = 1 ∧ (∀ v : InfinitePlace K, v u = 1) ∧ ∀ p ∉ Q, p.valuation K u = 1}
  w778560 _ h := h.1
  div_mem u h u' h' := ⟨by rw [map_div₀, div_mul_div_comm, h.1, h'.1, div_one],
    fun v => by rw [map_div₀, h.2.1, h'.2.1, div_one], fun p hp => by rw [map_div₀, h.2.2 p hp, h'.2.2 p hp, div_one]⟩

open Classical in
def w472291 [NumberField K] {k : ℕ} (s a : K) (t : Fin k → K) (E : ℝ) : Prop :=
  ∀ Q : Finset (HeightOneSpectrum (𝓞 K)), (∀ p ∉ Q, p.valuation K s = 1 ∧ ∀ j, p.valuation K (t j) = 1) →
    ∑ p ∈ Q, ((∑ j, w161648 (p.valuation K) (t j) (a * t j)) - if p.valuation K s ≠ 1 ∨ ∃ j,
      p.valuation K (t j) ≠ 1 ∨ w161648 (p.valuation K) (t j) (a * t j) ≠ 0 then 1 else 0 : ℤ) * w370835 p ≤ E

def w006382 [NumberField K] {k : ℕ} (s a : K) (t : Fin k → K) : ℝ := Height.logHeight₁ s + Height.logHeight₁ a +
  ∑ j, (Height.logHeight₁ (t j) + Height.logHeight₁ (t j - 1) + Height.logHeight₁ (a * t j - 1))

end w387988.w610544
