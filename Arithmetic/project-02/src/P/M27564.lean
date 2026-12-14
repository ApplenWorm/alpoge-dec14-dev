import P.M49245

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace w439130.w705092
open w772194 (v506607 w142498)

variable {X : Type} {n : ℕ}

def w166840.w392675 (U : w166840 X n) (ψ κ : X → ℝ) (v : ℤ × ℤ × ℤ) : X → ℝ :=
  (v.1 : ℝ) • U.α + (v.2.1 : ℝ) • ψ + (v.2.2 : ℝ) • κ

variable [TopologicalSpace X]

def w166840.v307400 (U : w166840 X n) (Λ : X → ℝ) (c : ℕ) : Prop := ∀ (k r : ℕ) (σ : Fin r → X → ℂ), 0 < k →
  (∀ i, σ i ∈ U.v832321 ((k : ℝ) • Λ)) → ∃ C : ℝ, ∀ x₀ ∈ U.Ω, ∃ f, U.w750543 f ∧
    (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (Λ x + c * U.α x)) ∧ v728589 σ x₀ ^ (k : ℝ)⁻¹ * Real.exp (c * U.α x₀) ≤ ‖f x₀‖ ^ 2

structure v298554.w736986 (A : v298554 X) (U : w166840 X n) (ψ κ θ : X → ℝ) (m : ℕ) : Prop where
  w023062 : U.w712291
  pos : 0 < m
  bound : A.v475981 U ψ
  w998487 : A.w990291 U
  w825250 : A.w060531 U θ
  free : ∃ c : ℕ, U.w026923 (κ + (c : ℝ) • U.α) ∧ U.w026923 ((m : ℝ) • ψ + (c : ℝ) • U.α)
  boundary : U.v414791 θ ∧ U.Le 0 θ
  finite : ∀ ε > (0 : ℝ), U.v296260 (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) < ⊤
  w045661 : ∀ v, A.w723051 U κ (U.w392675 ((m : ℝ) • ψ) κ v)
  exact : ∃ c : ℕ, ∀ v, U.v307400 (U.w392675 ((m : ℝ) • ψ) κ v) c

def w824210 : Prop := ∀ (n m : ℕ) (X : Type) [TopologicalSpace X] (A : v298554 X) (U : w166840 X (n + 1))
  (ψ κ θ : X → ℝ), A.w736986 U ψ κ θ m → ∀ ε > (0 : ℝ), U.w618655 (κ - ψ + ε • U.α)

end w439130.w705092
