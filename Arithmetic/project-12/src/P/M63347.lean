module

public import P.M46990
public import P.M77016

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803
open w903466

section w062698
variable {A : v746865} (d : v622112 A) (R : w913560) (lam : ℕ → ℕ)

structure w668408 (y : ℕ → A.M.F) : Prop where
  fin : ∀ i, A.w152852 (y i)
  range : ∃ ρ : ℕ → ℕ, (∀ i, w904492.w327685 (y i) (ρ i)) ∧
    (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)
  mean : (fun i => (y i).v463997) =o[(R.U : Filter ℕ)] fun i => (lam i : ℝ)
  height : (fun i => d.D (y i)) =O[(R.U : Filter ℕ)] fun i => (lam i : ℝ) ^ 2 * R.J i
abbrev w769829 (A : v746865) := w758492 R.U (fun _ => A.M.F) (fun _ => 0) fun i => 1 / (lam i : ℝ)
def v208099 (y : ℕ → A.M.F) (x : w769829 R lam A) : Prop := w668408 d R lam y ∧ ∃ h, x = SeparationQuotient.mk ⟨y, h⟩
def w083006 (a : ℝ≥0) : Set (w769829 R lam A) :=
  {x | ∃ y, v208099 d R lam y x ∧ ∀ᶠ i in (R.U : Filter ℕ), w904492.w327685 (y i) ⌈(a : ℝ) * lam i⌉₊}
def w733139 : Set (w769829 R lam A) := {x | ∃ y, v208099 d R lam y x} ∩ closure (⋃ a, w083006 d R lam a)
noncomputable def w154632 (x : w769829 R lam A) : ℝ :=
  sInf {r | ∃ y, v208099 d R lam y x ∧ r = w973788 R.U fun i => d.D (y i) / ((lam i : ℝ) ^ 2 * R.J i)}
def w781595 (x : w769829 R lam A) (w : ∀ p : ℕ × Nat.Primes, (A.res p.2).M.F) : Prop :=
  ∃ y, v208099 d R lam y x ∧ (fun p => dist (A.w420401 p.2 (y p.1)) (w p)) =o[R.w113581] fun p => (lam p.1 : ℝ)
end w062698

structure v232698 (R : w913560) where
  A : v746865
  d : v622112 A
  c₀ : ℝ
  hA : d.w339979 c₀
  lam : ℕ → ℕ
  w838450 : Tendsto lam atTop atTop
  w571296 : ∀ᶠ i in atTop, Real.log (R.J i) ≤ lam i
  w084376 : ∀ᶠ i in atTop, (lam i : ℝ) ≤ R.J i ^ (1 / 20 : ℝ)
  κ : ℝ
  κ₁ : ℝ
  w664480 : 0 < κ
  w374330 : ℕ → ℝ
  w978420 : ℕ → ℝ
  w590038 : Tendsto (fun i => w374330 i / (lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 κ)
  w527027 : Tendsto (fun i => w978420 i / lam i) (R.U : Filter ℕ) (𝓝 κ₁)
  ζ : ∀ p : ℕ × Nat.Primes, w745122 (p := p.2) (A.res p.2) R.n
  w870895 : ∀ᶠ p in R.w113581, w216828 (ζ p) (w374330 p.1) (w978420 p.1) (lam p.1)
  w305037 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin R.n → ℝ≥0) (k : ℕ) (ε : ℝ), α ≠ γ →
    w004246 (fun j => a (α, j)) (fun j => a (γ, j)) → 0 < ε →
    ∀ᶠ p in R.w113581, w151421 (ζ p) (w374330 p.1) α γ a k (ε * (lam p.1 : ℝ) ^ 2)
  lift : ∀ z, R.w300071 z → ∀ j : Fin R.n, ∃ (L : w453644) (y : ℕ → A.M.F) (E : _), R.v322820 L z ∧ w668408 d R lam y ∧
    w973788 R.U (fun i => d.D (y i) / ((lam i : ℝ) ^ 2 * R.J i)) ≤ (j + 1) * κ * R.v115716 z ∧ R.w648824 (fun _ : Unit => L) E ∧
    (fun p => dist (A.w420401 p.2 (y p.1)) (ζ p (E p) (Pi.single ((), j) 1))) =o[R.w113581] fun p => (lam p.1 : ℝ)

end w357961.w075803
