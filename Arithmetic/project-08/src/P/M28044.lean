module
public import P.M68388
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Order
public import Mathlib.RingTheory.MvPowerSeries.Inverse

@[expose] public section

noncomputable section
namespace w387988.w875162
open MvPowerSeries IsLocalRing Module

abbrev w599573 (R : Type) : Type := MvPowerSeries (Fin 2) R

def w578634 (v : Fin 2 → ℂ) (F : w599573 ℂ) : w599573 ℂ := ∑ i, v i • pderiv i F

def w721960 (μ : Fin 2 →₀ ℕ) (F : w599573 ℂ) : w599573 ℂ := (pderiv 0)^[μ 0] ((pderiv 1)^[μ 1] F)

def shift (F : w599573 ℂ) : w599573 (w599573 ℂ) := fun μ => (((μ 0).factorial * (μ 1).factorial : ℕ) : ℂ)⁻¹ • w721960 μ F

def w944816 : Prop := ∀ (F : w599573 ℂ) (T : ℕ), ((T : ℕ∞) ≤ F.order ↔ ∀ v, ∀ k < T, constantCoeff ((w578634 v)^[k] F) = 0) ∧
  ((T : ℕ∞) ≤ F.order ↔ F ∈ maximalIdeal (w599573 ℂ) ^ T)

def w536990 : Prop := ∀ (Γ κ : Type) [Fintype κ] (F : w599573 ℂ) (T : ℕ) (U : Γ → w599573 (w599573 ℂ)) (g : κ → w599573 ℂ)
  (f : Γ → κ → w599573 ℂ), F ≠ 0 → ((2 * T + 1 : ℕ) : ℕ∞) ≤ F.order → (∀ γ, IsUnit (U γ)) →
  (∀ γ, shift F * U γ = ∑ i, C (g i) * map C (f γ i)) →
    (∃ v ≠ 0, ∀ (μ : Fin 2 →₀ ℕ) (k : ℕ), μ 0 + μ 1 ≤ T → constantCoeff ((w578634 v)^[k] (w721960 μ F)) = 0) ∨
    ∀ γ, ∃ M : ℕ, maximalIdeal (w599573 ℂ) ^ M ≤
      Ideal.span {y | ∃ c : κ → ℂ, (∀ γ', (T : ℕ∞) ≤ (∑ i, c i • f γ' i).order) ∧ y = ∑ i, c i • f γ i}

def w234647 : Prop := ∀ (B Γ : Type) [CommRing B] [Algebra ℂ B] [Fintype Γ] (ι : Γ → B →ₐ[ℂ] w599573 ℂ) (R : ℕ → Submodule ℂ B)
  (m T : ℕ), (∀ a b, R a * R b ≤ R (a + b)) → (∀ n, Module.rank ℂ (R n) ≤ ((2 * n + 1) ^ 2 : ℕ)) →
  (∃ u ∈ R m, ∀ γ, IsUnit (ι γ u)) → (∀ M : ℕ, ∃ n, ∀ y : Γ → w599573 ℂ, ∃ h ∈ R n, ∀ γ, (M : ℕ∞) ≤ (ι γ h - y γ).order) →
  (∀ γ, ∃ M : ℕ, maximalIdeal (w599573 ℂ) ^ M ≤ Ideal.span (ι γ '' {h | h ∈ R m ∧ ∀ γ', (T : ℕ∞) ≤ (ι γ' h).order})) →
    Fintype.card Γ * T ^ 2 ≤ 16 * m ^ 2

def w112260 : Subalgebra ℂ ((Fin 2 → ℂ) → ℂ) where
  carrier := {f | AnalyticOnNhd ℂ f Set.univ}
  mul_mem' := AnalyticOnNhd.mul
  add_mem' := AnalyticOnNhd.add
  algebraMap_mem' _ := analyticOnNhd_const

def w693501 (i : Fin 2) (f : (Fin 2 → ℂ) → ℂ) (z : Fin 2 → ℂ) : ℂ := fderiv ℂ f z (Pi.single i 1)

def w324956 (x : Fin 2 → ℂ) (f : (Fin 2 → ℂ) → ℂ) : w599573 ℂ := fun μ =>
  (((μ 0).factorial * (μ 1).factorial : ℕ) : ℂ)⁻¹ * (w693501 0)^[μ 0] ((w693501 1)^[μ 1] f) x

def w914200 : Prop := ∀ x : Fin 2 → ℂ, (∃ ι : w112260 →ₐ[ℂ] w599573 ℂ, Function.Injective ι ∧ ∀ f, ι f = w324956 x f) ∧
  ∀ f ∈ w112260, (∀ i, w693501 i f ∈ w112260 ∧ w324956 x (w693501 i f) = pderiv i (w324956 x f)) ∧
    (∀ y, w324956 x (fun z => f (z + y)) = w324956 (x + y) f) ∧
    ∀ v k, iteratedDeriv k (fun t : ℂ => f (x + t • v)) 0 = constantCoeff ((w578634 v)^[k] (w324956 x f))

def w498489 : Prop := ∀ (κ : Type) [Fintype κ] (f : (Fin 2 → ℂ) → ℂ) (U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ)
  (g h : κ → (Fin 2 → ℂ) → ℂ) (x₀ x : Fin 2 → ℂ), f ∈ w112260 → AnalyticOnNhd ℂ U Set.univ → U 0 ≠ 0 →
  (∀ i, g i ∈ w112260 ∧ h i ∈ w112260) → (∀ a ε, f (x₀ + a + ε) * U (a, ε) = ∑ i, g i a * h i (x + ε)) →
    ∃ U' : w599573 (w599573 ℂ), IsUnit U' ∧ shift (w324956 x₀ f) * U' = ∑ i, C (w324956 0 (g i)) * map C (w324956 x (h i))

structure v907411 (Λ : PeriodPair) (η : ℂ →ₗ[ℝ] ℂ) (θ : ℂ → ℂ) : Prop where
  differentiable : Differentiable ℂ θ
  zero_iff : ∀ z, θ z = 0 ↔ z ∈ Λ.lattice
  simple : ∀ z ∈ Λ.lattice, deriv θ z ≠ 0
  period : ∀ ω ∈ Λ.lattice, ∃ s : ℤˣ, ∀ z, θ (z + ω) = (s : ℤ) * Complex.exp (η ω * (z + ω / 2)) * θ z

def w884518 (Λ : PeriodPair) (η : ℂ →ₗ[ℝ] ℂ) (N : ℕ) (u : ℂ → ℂ) : Prop :=
  Differentiable ℂ u ∧ ∀ ω ∈ Λ.lattice, ∀ z, u (z + ω) = Complex.exp (N * η ω * (2 * z + ω)) * u z

def v124024 (Λ : PeriodPair) (η : ℂ →ₗ[ℝ] ℂ) (N : ℕ) : Submodule ℂ ((Fin 2 → ℂ) → ℂ) :=
  Submodule.span ℂ {f | ∃ u v, w884518 Λ η N u ∧ w884518 Λ η N v ∧ f = fun z => u (z 0) * v (z 1)}

def w831864 : Prop := ∀ Λ : PeriodPair, ∃ η θ, v907411 Λ η θ

def w142919 : Prop := ∀ (Λ : PeriodPair) η θ, v907411 Λ η θ → ∀ (N T : ℕ) (u : ℂ → ℂ) (Γ : Type) [Fintype Γ] (x : Γ → ℂ),
  w884518 Λ η N u → (∀ γ γ', x γ - x γ' ∈ Λ.lattice → γ = γ') → (∀ γ, ∀ k < T, iteratedDeriv k u (x γ) = 0) →
    u = 0 ∨ Fintype.card Γ * T ≤ 2 * N

def w795906 : Prop := ∀ (Λ : PeriodPair) η θ, v907411 Λ η θ → ∀ N : ℕ, (∀ f ∈ v124024 Λ η N, f ∈ w112260 ∧
    ∀ z i, w884518 Λ η N fun t => f (Function.update z i t)) ∧
  (∀ N', v124024 Λ η N * v124024 Λ η N' ≤ v124024 Λ η (N + N')) ∧ Module.rank ℂ (v124024 Λ η N) ≤ ((2 * N + 1) ^ 2 : ℕ)

def w978262 : Prop := ∀ (Λ : PeriodPair) η θ, v907411 Λ η θ → ∀ (N : ℕ) (Γ : Type) [Fintype Γ] (x : Γ → Fin 2 → ℂ),
  ∀ f ∈ v124024 Λ η N, ∃ (n : ℕ) (U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ) (g h : Fin n → (Fin 2 → ℂ) → ℂ),
    AnalyticOnNhd ℂ U Set.univ ∧ (∀ γ, U (0, x γ) ≠ 0) ∧ (∀ i, g i ∈ w112260 ∧ h i ∈ v124024 Λ η (N + 1)) ∧
      ∀ a z, f (z + a) * U (a, z) = ∑ i, g i a * h i z

def w293232 : Prop := ∀ (Λ : PeriodPair) η θ, v907411 Λ η θ → ∀ (Γ : Type) [Fintype Γ] (x : Γ → Fin 2 → ℂ),
  (∀ γ γ', (∀ i, x γ i - x γ' i ∈ Λ.lattice) → γ = γ') → (∀ N, ∃ u ∈ v124024 Λ η N, ∀ γ, u (x γ) ≠ 0) ∧
    ∀ M : ℕ, ∃ n, ∀ y : Γ → w599573 ℂ, ∃ h ∈ v124024 Λ η n, ∀ γ, (M : ℕ∞) ≤ (w324956 (x γ) h - y γ).order

def w111129 (P : Set (Fin 2 → ℂ)) (f : (Fin 2 → ℂ) → ℂ) : Prop :=
  ∀ γ ∈ P, ∃ e ∈ w112260, ∀ z, e z ≠ 0 ∧ f (z + γ) = e z * f z

def w513121 (Λ : PeriodPair) (P : Set (Fin 2 → ℂ)) (T n : ℕ) : Prop := ∃ ℓ : Fin 2 → ℂ, ℓ ≠ 0 ∧ ∀ i, ℓ i ≠ 0 →
  ∀ (Γ : Type) [Fintype Γ] (x : Γ → Fin 2 → ℂ), (∀ γ, x γ ∈ P) →
    (∀ γ γ', ℓ ⬝ᵥ (x γ - x γ') / ℓ i ∈ Λ.lattice → γ = γ') → Fintype.card Γ * T ≤ n

def w970079 : Prop := ∀ (Λ : PeriodPair) η θ, v907411 Λ η θ → ∀ (N T : ℕ) (P : Set (Fin 2 → ℂ)) (x₀ : Fin 2 → ℂ)
  (Γ : Type) [Fintype Γ] (x : Γ → Fin 2 → ℂ), ∀ f ∈ v124024 Λ η N, f ≠ 0 → w111129 P f →
  ((2 * T + 1 : ℕ) : ℕ∞) ≤ (w324956 x₀ f).order → (∀ γ, x γ ∈ P) → (∀ γ γ', (∀ i, x γ i - x γ' i ∈ Λ.lattice) → γ = γ') →
    Fintype.card Γ * T ^ 2 ≤ 16 * (N + 1) ^ 2 ∨ w513121 Λ P T (2 * N)

def v610481 {p : ℕ} (Λ : PeriodPair) (A : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod p))) : Set (Fin 2 → ℂ) :=
  {γ | ∃ a ∈ A, ∀ i, γ i - w030968 Λ (a i) ∈ Λ.lattice}

def w395737 : Prop := ∀ (Λ : PeriodPair) η θ, v907411 Λ η θ → ∀ (p : ℕ) [Fact p.Prime]
  (A : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod p))) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (T : ℕ), 3 ≤ p → c ≠ 0 →
  (∀ a ∈ A, ∀ m, c (m + a) = c m) → (∀ v, ∀ k < T, w919860 Λ c v k = 0) →
    ∃ f ∈ v124024 Λ η (p ^ 2), f ≠ 0 ∧ w111129 (v610481 Λ A) f ∧
      ∀ (v : Fin 2 → ℂ), ∀ k < T, iteratedDeriv k (fun t : ℂ => f (![Λ.ω₁ / 2, Λ.ω₂ / 2] + t • v)) 0 = 0

def w415455 : Prop := ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (A : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod p))) (T n : ℕ),
  w823716 Λ → 1 ≤ T → w513121 Λ (v610481 Λ A) T n → ∃ ν : Fin 2 → ℤ, IsCoprime (ν 0) (ν 1) ∧
    max (ν 0).natAbs (ν 1).natAbs ^ 2 * {v | ∃ a ∈ A, v = Matrix.vecMul (fun i => (ν i : ZMod p)) a}.ncard * T ≤ n

def w231509 : Prop := ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (a b : Fin 2 → ZMod p),
  w030968 Λ a - w030968 Λ b ∈ Λ.lattice → a = b

def w069700 : Prop := w944816 → w536990
def w348619 : Prop := w944816 → w234647
def w974887 : Prop := w914200 → w498489
def w009347 : Prop := w142919 → w795906
def w493567 : Prop := w795906 → w978262
def w003660 : Prop := w944816 → w914200 → w795906 → w293232
def w932093 : Prop := w944816 → w914200 → w498489 → w536990 → w234647 → w142919 → w795906 →
  w978262 → w293232 → w970079

structure w533550 : Prop where
  order : w944816
  w885065 : w069700
  count : w348619
  w515110 : w914200
  w262700 : w974887
  theta : w831864
  zeros : w142919
  w727006 : w009347
  translation : w493567
  w864399 : w003660
  w679122 : w932093
  w891823 : w395737
  line : w415455
  distinct : w231509

theorem w477800 (s : w533550) : w470843 := by
  intro p _ Λ A c T hp hΛ hc hA hT w560890
  obtain ⟨η, θ, hθ⟩ := s.theta Λ
  obtain ⟨f, hf, w085608, hper, w472461⟩ := s.w891823 Λ η θ hθ p A c _ hp hc hA w560890
  have w727006 := s.w727006 s.zeros
  have := Fintype.ofFinite A
  have p1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (by omega)
  refine (s.w679122 s.order s.w515110 (s.w262700 s.w515110) (s.w885065 s.order) (s.count s.order) s.zeros w727006
    (s.translation w727006) (s.w864399 s.order s.w515110 w727006) Λ η θ hθ _ T _ ![Λ.ω₁ / 2, Λ.ω₂ / 2] A
    (fun a i => w030968 Λ (a.1 i)) f hf w085608 hper ((s.order _ _).1.2 fun v k hk => ?_)
    (fun a => ⟨a.1, a.2, fun i => by simp⟩) fun a b h => Subtype.ext (funext fun i => s.distinct p Λ _ _ (h i))).imp
    (fun h => ?_) fun h => ?_
  · exact (((s.w515110 _).2 f ((w727006 Λ η θ hθ _).1 f hf).1).2.2 v k).symm.trans (w472461 v k (by omega))
  · rw [Nat.card_eq_fintype_card]
    exact h.trans (by nlinarith)
  · obtain ⟨ν, h₁, h₂⟩ := s.line p Λ A T _ hΛ hT h
    exact ⟨ν, h₁, h₂.trans (by omega)⟩

end w387988.w875162
