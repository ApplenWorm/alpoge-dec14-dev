import P.M78943

noncomputable section

open MvPolynomial Filter Topology
open scoped InnerProductSpace

namespace w341306

abbrev w704041 (n : ℕ) : Type := MvPolynomial (Fin n) ℂ

variable {n : ℕ}

def w232148 (d : ℕ) (F : w704041 n) : Prop := F.IsHomogeneous d ∧ w209013 F

def v466447 (F : w704041 n) : Submodule ℂ (w704041 n) :=
  Submodule.span ℂ (Set.range fun q : Fin n × Fin n => X q.1 * pderiv q.2 F)

def w214054 (d : ℕ) (Φ : ℂ → w704041 n) (t₀ : ℂ) : Prop :=
  (∀ α, AnalyticAt ℂ (fun t => (Φ t).coeff α) t₀) ∧ ∀ᶠ t in 𝓝 t₀, (Φ t).IsHomogeneous d

def w398064 (Φ : ℂ → w704041 n) (ξ : w704041 n) (t₀ : ℂ) : Prop :=
  ∀ α, HasDerivAt (fun t => (Φ t).coeff α) (ξ.coeff α) t₀

def w714145 {T : Type} (d : ℕ) (l : Filter T) (Φ : T → w704041 n) (F : w704041 n) : Prop :=
  F.IsHomogeneous d ∧ (∀ᶠ t in l, (Φ t).IsHomogeneous d) ∧ ∀ α, Tendsto (fun t => (Φ t).coeff α) l (𝓝 (F.coeff α))

def w923969 {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {p : ℕ} (v : Fin p → V) : ℝ :=
  (Matrix.gram ℂ v).det.re

def v788731 (Ψ : ℂ → ℝ) (t₀ : ℂ) (κ : ℝ) : Prop := ∃ (g : ℂ → ℂ) (C : ℝ), AnalyticAt ℂ g t₀ ∧
  Real.exp (g t₀).re = Ψ t₀ ∧ ∀ᶠ t in 𝓝 t₀, Real.exp ((g t).re + κ * ‖t - t₀‖ ^ 2 - C * ‖t - t₀‖ ^ 3) ≤ Ψ t

structure w869881 (d r : ℕ) (c : ℝ) (θ : w704041 n → w704041 n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)) : Prop where
  pos : 0 < c
  ker : ∀ F ξ, w232148 d F → ξ.IsHomogeneous d → (θ F ξ = 0 ↔ ξ ∈ v466447 F)
  cont : ∀ (T : Type) (l : Filter T) (Φ ξ w005195 : T → w704041 n) (F η η' : w704041 n), w209013 F → w714145 d l Φ F →
    w714145 d l ξ η → w714145 d l w005195 η' → Tendsto (fun t => ⟪θ (Φ t) (ξ t), θ (Φ t) (w005195 t)⟫_ℂ) l (𝓝 ⟪θ F η, θ F η'⟫_ℂ)
  support : ∀ (p : ℕ) (Φ : ℂ → w704041 n) (ξ : Fin p → ℂ → w704041 n) (η : w704041 n) (t₀ : ℂ), w214054 d Φ t₀ →
    w209013 (Φ t₀) → (∀ a, w214054 d (ξ a) t₀) → w398064 Φ η t₀ →
    0 < w923969 (fun a => θ (Φ t₀) (ξ a t₀)) →
      v788731 (fun t => w923969 fun a => θ (Φ t) (ξ a t)) t₀ 0 ∧
      (θ (Φ t₀) η ∈ Submodule.span ℂ (Set.range fun a => θ (Φ t₀) (ξ a t₀)) →
        v788731 (fun t => w923969 fun a => θ (Φ t) (ξ a t)) t₀ (c * ‖θ (Φ t₀) η‖ ^ 2))

structure w401049 (d r : ℕ) (c : ℝ) (θ : w704041 n → w704041 n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)) : Prop
    extends w869881 d r c θ where
  w301483 : ∀ (Φ : ℂ → w704041 n) (η : w704041 n) (t₀ t : ℂ) (R : ℝ),
    (∀ α, DifferentiableOn ℂ (fun s => (Φ s).coeff α) (Metric.ball t₀ R)) → (∀ s ∈ Metric.ball t₀ R, w232148 d (Φ s)) →
    t ∈ Metric.ball t₀ R → w398064 Φ η t → c * ‖θ (Φ t) η‖ ^ 2 ≤ 2 * R ^ 2 / (R ^ 2 - ‖t - t₀‖ ^ 2) ^ 2
  invariant : ∀ (F ξ w005195 : w704041 n) (g : GL (Fin n) ℂ), w232148 d F → ξ.IsHomogeneous d → w005195.IsHomogeneous d →
    ⟪θ (subst g.val F) (subst g.val ξ), θ (subst g.val F) (subst g.val w005195)⟫_ℂ = ⟪θ F ξ, θ F w005195⟫_ℂ

def w023567 : Prop := ∀ n d : ℕ, 2 ≤ d → ∃ (r : ℕ) (c : ℝ) (θ : w704041 n → w704041 n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)),
  w401049 d r c θ

end w341306
