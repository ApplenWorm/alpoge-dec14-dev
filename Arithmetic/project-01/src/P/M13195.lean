import Mathlib
import P.M40516

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692.B

open scoped NNReal ENNReal Topology
open Filter

noncomputable section

def w595827 {σ : Type} [Fintype σ] {A : Type} [CommMonoid A] (x : σ → A) (α : σ →₀ ℕ) : A :=
  ∏ i, x i ^ α i

def wt {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (α : σ →₀ ℕ) : ℝ≥0∞ :=
  ∏ i, (ρ i : ℝ≥0∞) ^ α i

def w982518 {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (f : MvPowerSeries σ ℂ) : ℝ≥0∞ :=
  ∑' α : σ →₀ ℕ, (‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt ρ α

def w697864 {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) : Set (MvPowerSeries σ ℂ) :=
  {f | w982518 ρ f < ⊤}

def w045484 {σ : Type} (ρ : σ → ℝ≥0) : Prop := ∀ i, 0 < ρ i

def w636764 (σ : Type) [Fintype σ] : Set (MvPowerSeries σ ℂ) :=
  {f | ∃ ρ : σ → ℝ≥0, w045484 ρ ∧ w982518 ρ f < ⊤}

def w588466 {σ : Type} [Fintype σ] {A : Type} [NormedCommRing A] [NormedAlgebra ℂ A] (y : σ → A)
    (f : MvPowerSeries σ ℂ) : A :=
  ∑' α : σ →₀ ℕ, MvPowerSeries.coeff α f • w595827 y α

def ev {σ : Type} [Fintype σ] (f : MvPowerSeries σ ℂ) (x : σ → ℂ) : ℂ := w588466 x f

def w380442 {Λ X : Type} (γ : Λ →₀ ℕ) (β : X →₀ ℕ) : Λ ⊕ X →₀ ℕ :=
  Finsupp.sumFinsuppEquivProdFinsupp.symm (γ, β)

def slice {Λ X : Type} (f : MvPowerSeries (Λ ⊕ X) ℂ) (β : X →₀ ℕ) : MvPowerSeries Λ ℂ :=
  fun γ => MvPowerSeries.coeff (w380442 γ β) f

open Classical in
def w639974 {Λ X : Type} (a : MvPowerSeries Λ ℂ) : MvPowerSeries (Λ ⊕ X) ℂ :=
  fun γ => if (Finsupp.sumFinsuppEquivProdFinsupp γ).2 = 0 then
    MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp γ).1 a else 0

def w045681 {Λ X : Type} (β : X →₀ ℕ) : MvPowerSeries (Λ ⊕ X) ℂ :=
  MvPowerSeries.monomial (w380442 0 β) 1

open Classical in
def w130215 {σ : Type} [Fintype σ] (S : Finset σ) (n : ℕ) (f : MvPowerSeries σ ℂ) :
    MvPowerSeries σ ℂ :=
  fun α => if (∑ i ∈ S, α i) < n ∧ ∀ i, i ∉ S → α i = 0 then MvPowerSeries.coeff α f else 0

def w586789 {Y : Type} (s : ℂ) (y : Y → ℂ) : Option Y → ℂ := fun o => Option.elim o s y

def w028931 {Y R w373012 : Type} (γ : Y ⊕ (R ⊕ w373012) →₀ ℕ) : w373012 →₀ ℕ :=
  (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumFinsuppEquivProdFinsupp γ).2).2

def w411771 {σ : Type} [Fintype σ] {J : Type} [Fintype J] (a : J → MvPowerSeries σ ℂ)
    (f : MvPowerSeries σ ℂ) : Prop :=
  ∃ h : J → MvPowerSeries σ ℂ, (∀ j, h j ∈ w636764 σ) ∧ f = ∑ j, h j * a j

def v511422 {D R : Type} [Fintype D] [Fintype R] [DecidableEq D] (h : (D → ℂ) → (R → ℂ))
    (x : D → ℂ) : Matrix R D ℂ :=
  LinearMap.toMatrix' ((fderiv ℂ h x : (D → ℂ) →L[ℂ] (R → ℂ)) : (D → ℂ) →ₗ[ℂ] (R → ℂ))

def w109742 {V : Type} (w847787 : Finset V) (G : V → MvPolynomial V ℂ) :
    Set (Ideal (MvPolynomial V ℂ)) :=
  {𝔭 | 𝔭.IsPrime ∧ (∀ j, j ∉ w847787 → G j ∈ 𝔭) ∧
    ∀ f ∈ MvPolynomial.supported ℂ (w847787 : Set V), f ∈ 𝔭 → f = 0}

def w494149 : Prop :=
  ∀ (σ : Type) [Fintype σ] (ρ : σ → ℝ≥0) (f g : MvPowerSeries σ ℂ) (c : ℂ),
    w982518 ρ (f + g) ≤ w982518 ρ f + w982518 ρ g ∧
      w982518 ρ (c • f) = (‖c‖₊ : ℝ≥0∞) * w982518 ρ f ∧ w982518 ρ 1 = 1

def w371885 : Prop :=
  ∀ (σ : Type) [Fintype σ] (ρ : σ → ℝ≥0) (f g : MvPowerSeries σ ℂ),
    w982518 ρ (f * g) ≤ w982518 ρ f * w982518 ρ g

def w888116 : Prop :=
  ∀ (σ : Type) [Fintype σ] (ρ ρ' : σ → ℝ≥0), (∀ i, ρ i ≤ ρ' i) →
    ∀ f : MvPowerSeries σ ℂ, w982518 ρ f ≤ w982518 ρ' f

def w608831 : Prop :=
  ∀ (σ : Type) [Fintype σ] (ρ : σ → ℝ≥0), w045484 ρ → ∀ F : ℕ → MvPowerSeries σ ℂ,
    ∑' k, w982518 ρ (F k) < ⊤ → ∃ f : MvPowerSeries σ ℂ,
      (∀ α, HasSum (fun k => MvPowerSeries.coeff α (F k)) (MvPowerSeries.coeff α f)) ∧
        w982518 ρ f ≤ ∑' k, w982518 ρ (F k)

def w760026 : Prop :=
  ∀ (σ : Type) [Fintype σ] (A : Type) [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A],
    ‖(1 : A)‖ ≤ 1 → ∀ (ρ : σ → ℝ≥0) (y : σ → A), (∀ i, ‖y i‖ ≤ (ρ i : ℝ)) →
      ∀ f ∈ w697864 ρ, ∀ g ∈ w697864 ρ,
        HasSum (fun α => MvPowerSeries.coeff α f • w595827 y α) (w588466 y f) ∧
          ‖w588466 y f‖ ≤ (w982518 ρ f).toReal ∧ w588466 y (f + g) = w588466 y f + w588466 y g ∧
          w588466 y (f * g) = w588466 y f * w588466 y g ∧ w588466 y (1 : MvPowerSeries σ ℂ) = 1 ∧
          ∀ c : ℂ, w588466 y (c • f) = c • w588466 y f

def w078233 : Prop :=
  ∀ (σ : Type) [Fintype σ] (Φ : (σ → ℂ) → ℂ),
    AnalyticAt ℂ Φ 0 ↔ ∃ f ∈ w636764 σ, Φ =ᶠ[𝓝 0] ev f

def w004209 : Prop :=
  ∀ f ∈ w636764 Unit, ∀ g ∈ w636764 Unit, ev f =ᶠ[𝓝 0] ev g → f = g

def w827510 : Prop :=
  ∀ (σ : Type) [Fintype σ] (S : Finset σ) (ρ r₁ r₂ : ℝ≥0) (n : ℕ) (f : MvPowerSeries σ ℂ)
    (x : σ → ℂ), 0 < ρ → r₁ ≤ ρ → r₂ ≤ ρ → w982518 (fun _ => ρ) f < ⊤ →
    (∀ i ∈ S, ‖x i‖ ≤ (r₁ : ℝ)) → (∀ i, i ∉ S → ‖x i‖ ≤ (r₂ : ℝ)) →
    ‖ev (f - w130215 S n f) x‖ ≤
      (w982518 (fun _ => ρ) f).toReal * (((r₁ : ℝ) / ρ) ^ n + (r₂ : ℝ) / ρ)

def w525363 : Prop :=
  ∀ (Λ X : Type) [Fintype Λ] [Fintype X] (w405805 : Λ → ℝ≥0) (w243586 : X → ℝ≥0)
    (f : MvPowerSeries (Λ ⊕ X) ℂ),
    w982518 (Sum.elim w405805 w243586) f = ∑' β : X →₀ ℕ, w982518 w405805 (slice f β) * wt w243586 β

def w689799 : Prop :=
  ∀ (σ τ : Type) [Fintype σ] [Fintype τ] (ρ : σ → ℝ≥0) (ρ' : τ → ℝ≥0)
    (e : (σ →₀ ℕ) → (τ →₀ ℕ)), Function.Injective e → (∀ α, wt ρ' (e α) ≤ wt ρ α) →
    ∀ (f : MvPowerSeries σ ℂ) (g : MvPowerSeries τ ℂ),
      (∀ α, MvPowerSeries.coeff (e α) g = MvPowerSeries.coeff α f) →
      (∀ β, β ∉ Set.range e → MvPowerSeries.coeff β g = 0) → w982518 ρ' g ≤ w982518 ρ f

def w699407 {σ τ : Type} (e : σ ≃ τ) (f : MvPowerSeries σ ℂ) : MvPowerSeries τ ℂ :=
  fun β => MvPowerSeries.coeff (Finsupp.equivMapDomain e.symm β) f

def w370010 : Prop :=
  (∀ (Λ X : Type) [Fintype Λ] [Fintype X] (w405805 : Λ → ℝ≥0) (w243586 : X → ℝ≥0)
      (f : MvPowerSeries (Λ ⊕ X) ℂ), w982518 (Sum.elim w405805 w243586) f < ⊤ →
      ∀ (lam : Λ → ℂ) (x : X → ℂ), (∀ i, ‖lam i‖ ≤ (w405805 i : ℝ)) → (∀ i, ‖x i‖ ≤ (w243586 i : ℝ)) →
        HasSum (fun β : X →₀ ℕ => ev (slice f β) lam * w595827 x β) (ev f (Sum.elim lam x))) ∧
  (∀ (Λ X : Type) [Fintype Λ] [Fintype X] (a : MvPowerSeries Λ ℂ) (lam : Λ → ℂ) (x : X → ℂ),
      ev (w639974 (X := X) a) (Sum.elim lam x) = ev a lam) ∧
  (∀ (σ τ : Type) [Fintype σ] [Fintype τ] (e : σ ≃ τ) (f : MvPowerSeries σ ℂ) (y : τ → ℂ),
      ev (w699407 e f) y = ev f (fun i => y (e i)))

def w529457 : Prop :=
  ∀ (σ J : Type) [Fintype σ] [Fintype J] (ρ : σ → ℝ≥0), w045484 ρ →
    ∀ (α : J → σ →₀ ℕ) (u : J → MvPowerSeries σ ℂ), (∀ j, w982518 ρ (u j) ≤ wt ρ (α j) / 2) →
    ∀ f ∈ w697864 ρ, ∃ (h : J → MvPowerSeries σ ℂ) (r : MvPowerSeries σ ℂ),
      f = ∑ j, h j * (MvPowerSeries.monomial (α j) 1 + u j) + r ∧
        ∑ j, w982518 ρ (h j) * wt ρ (α j) ≤ 2 * w982518 ρ f ∧
        ∀ β, MvPowerSeries.coeff β r ≠ 0 → ∀ j, ¬ α j ≤ β

def w324007 : Prop :=
  ∀ (σ : Type) [Fintype σ] (ω : σ → ℕ), (∀ i, 0 < ω i) →
    ∀ (g : MvPowerSeries σ ℂ) (α₀ : σ →₀ ℕ), g ∈ w636764 σ → MvPowerSeries.coeff α₀ g = 1 →
    (∀ α, α ≠ α₀ → MvPowerSeries.coeff α g ≠ 0 → ∑ i, ω i * α₀ i < ∑ i, ω i * α i) →
    ∀ᶠ θ in 𝓝[>] (0 : ℝ≥0),
      w982518 (fun i => θ ^ ω i) (g - MvPowerSeries.monomial α₀ 1) ≤ wt (fun i => θ ^ ω i) α₀ / 2

def w073053 : Prop :=
  ∀ (Y : Type) [Fintype Y] (P : MvPowerSeries (Option Y) ℂ) (μ : ℕ), P ∈ w636764 (Option Y) →
    (∀ k < μ, MvPowerSeries.coeff (Finsupp.single none k) P = 0) →
    MvPowerSeries.coeff (Finsupp.single none μ) P ≠ 0 →
    ∀ f ∈ w636764 (Option Y), ∃ h ∈ w636764 (Option Y),
      ∀ α : Option Y →₀ ℕ, μ ≤ α none → MvPowerSeries.coeff α (f - h * P) = 0

def w763803 : Prop :=
  ∀ (Y : Type) [Fintype Y] (f : (Option Y → ℂ) → ℂ), AnalyticAt ℂ f 0 → ¬ (f =ᶠ[𝓝 0] 0) →
    ∃ c : Y → ℤ, ¬ ((fun s : ℂ => f (w586789 s (fun i => s * (c i : ℂ)))) =ᶠ[𝓝 0] 0)

def w390086 : Prop :=
  ∀ (σ K : Type) [Fintype σ] [Fintype K] (J : K → Type) [∀ k, Fintype (J k)]
    (a : ∀ k, J k → MvPowerSeries σ ℂ), (∀ k j, a k j ∈ w636764 σ) →
    ∀ ε : ℝ≥0, 0 < ε → ∃ ρ : σ → ℝ≥0, w045484 ρ ∧ (∀ i, ρ i < ε) ∧ ∃ C : ℝ≥0,
      ∀ k, ∀ f ∈ w697864 ρ, w411771 (a k) f →
        ∃ h : J k → MvPowerSeries σ ℂ, f = ∑ j, h j * a k j ∧
          ∀ j, w982518 ρ (h j) ≤ (C : ℝ≥0∞) * w982518 ρ f

def w302640 : Prop :=
  ∀ (σ : Type) [Fintype σ] (S : Set (MvPowerSeries σ ℂ)), S ⊆ w636764 σ →
    ∃ F : Finset (MvPowerSeries σ ℂ), (↑F : Set (MvPowerSeries σ ℂ)) ⊆ S ∧
      ∀ f ∈ S, w411771 (fun x : F => (x : MvPowerSeries σ ℂ)) f

def w442963 : Prop :=
  ∀ (Λ X : Type) [Fintype Λ] [Fintype X] (Φ : MvPowerSeries (Λ ⊕ X) ℂ), Φ ∈ w636764 (Λ ⊕ X) →
    ∃ (A : Finset (X →₀ ℕ)) (U : (X →₀ ℕ) → MvPowerSeries (Λ ⊕ X) ℂ),
      (∀ β ∈ A, slice Φ β ≠ 0) ∧ (∀ β ∈ A, U β ∈ w636764 (Λ ⊕ X) ∧ slice (U β) 0 = 1) ∧
        Φ = ∑ β ∈ A, w639974 (slice Φ β) * w045681 β * U β

def w455145 : Prop :=
  ∀ (Y w373012 : Type) [Fintype Y] [Fintype w373012] (ℓ : ℕ)
    (lt : (w373012 →₀ ℕ) → (w373012 →₀ ℕ) → Prop), IsStrictTotalOrder (w373012 →₀ ℕ) lt →
    (∀ a b c, lt a b → lt (a + c) (b + c)) → (∀ b, b ≠ 0 → lt 0 b) →
    ∀ κ : w373012 → Fin ℓ → ℚ,
    ∃ (r : ℕ) (β β' : Fin r → w373012 →₀ ℕ),
      (∀ i, lt (β' i) (β i) ∧ w211692.F.w927159 κ (β i) = w211692.F.w927159 κ (β' i)) ∧
      ∀ Φ ∈ w636764 (Y ⊕ w373012), ∃ w418848 ∈ w636764 (Y ⊕ (Fin r ⊕ w373012)),
        (∀ γ γ' : Y ⊕ (Fin r ⊕ w373012) →₀ ℕ, MvPowerSeries.coeff γ w418848 ≠ 0 →
          MvPowerSeries.coeff γ' w418848 ≠ 0 → w211692.F.w927159 κ (w028931 γ) = w211692.F.w927159 κ (w028931 γ') →
          w028931 γ = w028931 γ') ∧
        ∃ ρ : ℝ≥0, 0 < ρ ∧ ρ ≤ 1 ∧ ∃ C : ℕ, ∀ (y : Y → ℂ) (lam : Fin r → ℂ) (ν : w373012 → ℂ),
          (∀ i, ‖y i‖ < (ρ : ℝ)) → (∀ j, ‖ν j‖ < (ρ : ℝ)) → (∀ i, ‖lam i‖ ≤ (ρ : ℝ) ^ C) →
          (∀ i, w595827 ν (β i) = lam i * w595827 ν (β' i)) →
          ev w418848 (Sum.elim y (Sum.elim lam ν)) = ev Φ (Sum.elim y ν)

def w429064 : Prop :=
  ∀ (D R : Type) [Fintype D] [Fintype R] [DecidableEq D] (h : (D → ℂ) → (R → ℂ)),
    ContDiffAt ℂ 1 h 0 →
    (∀ (k : ℕ) (e₁ : Fin k → R) (e₂ : Fin k → D), ((v511422 h 0).submatrix e₁ e₂).det = 0 →
      ∀ᶠ x in 𝓝 0, ((v511422 h x).submatrix e₁ e₂).det = 0) →
    (v511422 h 0).rank < Fintype.card D →
    ∃ γ : ℂ → (D → ℂ), γ 0 = 0 ∧ AnalyticAt ℂ γ 0 ∧ deriv γ 0 ≠ 0 ∧
      ∀ᶠ w in 𝓝 (0 : ℂ), h (γ w) = h 0

def w468327 : Prop :=
  ∀ (V : Type) [Fintype V] (w847787 : Finset V) (δ : ℕ) (G : V → MvPolynomial V ℂ),
    (∀ j, j ∉ w847787 → G j ≠ 0 ∧ G j ∈ MvPolynomial.supported ℂ (insert j (↑w847787 : Set V)) ∧
      MvPolynomial.degreeOf j (G j) ≤ δ) →
    (w109742 w847787 G).Finite ∧ (w109742 w847787 G).ncard ≤ δ ^ (Fintype.card V - w847787.card)

def w817985 : Prop :=
  w494149 → w371885 → w888116 → w608831 → w760026 → w078233 → w004209 → w827510 → w525363 → w689799 → w370010 → w529457 → w324007 → w073053 → w390086 → w302640 →
    w442963 → w455145 → w429064 → w468327 →
      w211692.F.w283145 ∧ w211692.F.w104877 ∧ w211692.F.w604587 ∧ w211692.F.w652590 ∧ w468327

theorem w113202 {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) : w982518 ρ 0 = 0 := by
  simp [w982518]

theorem w919823 (V : Type) [Fintype V] (δ : ℕ) (G : V → MvPolynomial V ℂ) :
    ∀ j, j ∉ (Finset.univ : Finset V) → G j ≠ 0 ∧
      G j ∈ MvPolynomial.supported ℂ (insert j (↑(Finset.univ : Finset V) : Set V)) ∧
      MvPolynomial.degreeOf j (G j) ≤ δ :=
  fun j hj => absurd (Finset.mem_univ j) hj

theorem w861746 :
    IsStrictTotalOrder (Empty →₀ ℕ) (fun _ _ => False) ∧
      (∀ a b c : Empty →₀ ℕ, False → (fun _ _ => False) (a + c) (b + c)) ∧
      ∀ b : Empty →₀ ℕ, b ≠ 0 → False :=
  ⟨{ trichotomous := fun a b _ _ => Subsingleton.elim a b,
     irrefl := fun _ h => h, trans := fun _ _ _ h _ => h },
   fun _ _ _ h => h, fun _ hb => hb (Subsingleton.elim _ _)⟩

end

end w211692.B
