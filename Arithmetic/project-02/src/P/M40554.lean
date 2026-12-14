import P.M42872

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v285448.w591097
open w357961 w357961.w560388.w846893 MvPolynomial

def w292134 (p : ℕ) [Fact p.Prime] (n : ℕ) (K : Type) [CommRing K] {ι : Type} (dep : ι → ℕ) {d : ℕ}
    (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) : w300491 p ι (v129527 K fun _ : Fin d => n) :=
  w300491.v254319 (fun l => n - dep l) fun l => eval₂ (WittVector.map C) (w317477 p (fun _ : Fin d => n) K) (Ξ l)

def w166135 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) (dep : ι → ℕ) (d n : ℕ)
    (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (z : Fin d → WittVector p K) (R : v129527 K dep), (∀ l, dep l ≤ n) →
    ev K (fun _ : Fin d => n) z (ev K dep (w292134 p n K dep Ξ) R) =
      ev K dep (w300491.v254319 (fun l => n - dep l) fun l => eval z (Ξ l)) R

def w925301 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
    (d n e₀ : ℕ) (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (N : ℝ) (R : v129527 K dep), (∀ l, dep l ≤ n) →
    (∀ l, (Ξ l).totalDegree ≤ e₀) → R ∈ w271546 p dep K 1 N →
    ev K dep (w292134 p n K dep Ξ) R ∈ w271546 p (fun _ : Fin d => n) K 1 (e₀ * N)

def w171433 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
    (d n : ℕ) (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (y : Fin d → WittVector p K) (θ : ℝ) (R : v129527 K dep),
    (∀ l, dep l ≤ n) → R ∈ w084218 dep K (w300491.v254319 (fun l => n - dep l) fun l => eval y (Ξ l)) 1 θ →
    ev K dep (w292134 p n K dep Ξ) R ∈ w084218 (fun _ : Fin d => n) K y 1 θ

end w439130.w906888.v285448.w591097
