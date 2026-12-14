import P.M24923
import P.M18942

noncomputable section

open Set Filter Topology Metric Polynomial

namespace w439130.w705092.w303889.w027204
open v776857
open w772194 (v506607 w142498)

variable {B : Type} {k d : ℕ}

def v929462 (ξ : v506607 2) : v506607 1 := fun _ => ξ 0

def w323645 (U : w166840 B 1) (u : B → w209440 k d) (Δ : MvPolynomial (Fin 2) ℂ) : w166840 (B × ℂ × ℂ) 2 :=
  ⟨{z | z.1 ∈ U.Ω ∧ MvPolynomial.eval ![U.p z.1 0, z.2.1] Δ ≠ 0 ∧ ((u z.1).F z.2.1).IsRoot z.2.2},
    fun z => ![U.p z.1 0, z.2.1], Δ⟩

def w337320 (U : w166840 B 1) (u : B → w209440 k d) (Δ : MvPolynomial (Fin 2) ℂ) : Prop :=
  ∀ ξ : v506607 2, MvPolynomial.eval ξ Δ ≠ 0 →
    MvPolynomial.eval (v929462 ξ) U.Δ ≠ 0 ∧ ∀ x ∈ U.v288850 (v929462 ξ), ((u x).F (ξ 1)).Separable

theorem w055272 (v : v506607 1) (t : ℂ) : v929462 ![v 0, t] = v :=
  funext fun i => by rw [Subsingleton.elim i 0]; rfl

theorem w602143 (ξ : v506607 2) : AnalyticAt ℂ v929462 ξ :=
  AnalyticAt.pi fun _ => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).analyticAt ξ

theorem w051018 : Continuous v929462 := continuous_pi fun _ => continuous_apply 0

theorem w785667 (ξ : v506607 2) (Q : MvPolynomial (Fin 1) ℂ) :
    MvPolynomial.eval ξ (MvPolynomial.rename (fun _ => 0) Q) = MvPolynomial.eval (v929462 ξ) Q :=
  MvPolynomial.eval_rename _ _ _

theorem w103235 (ξ : v506607 2) : w142498 (v929462 ξ) ≤ w142498 ξ := by
  rw [w772194.w142498, Fin.sum_univ_one]
  exact w889701 ξ 0

end w439130.w705092.w303889.w027204
