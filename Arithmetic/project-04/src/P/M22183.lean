import P.M20283
import P.M94120

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

namespace w591438

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {U : w166840 X n} {W : Fin r → X → ℂ}

private theorem w714132 (hW : ∀ i, U.w418478 (W i)) (l : Module.Dual ℂ (Fin r → ℂ)) :
    U.w418478 fun x => l fun i => W i x := by
  refine w087933 (w573108 (s := Finset.univ) fun i _ =>
    w234660 (hW i) (w268897 (l (Pi.single i 1)))) fun x _ => ?_
  rw [LinearMap.pi_apply_eq_sum_univ l]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul]
  congr 2
  ext j
  simp [Pi.single_apply, eq_comm]

private theorem w283795 (l : Module.Dual ℂ (Fin r → ℂ)) :
    ∃ K ≥ (0 : ℝ), ∀ v, ‖l v‖ ≤ K * √(w142498 v) := by
  refine ⟨‖LinearMap.toContinuousLinearMap l‖, norm_nonneg _, fun v => ?_⟩
  refine ((LinearMap.toContinuousLinearMap l).le_opNorm v).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (w970712 v)) (norm_nonneg _)

private theorem w834387 (sh : w742713) (li : Liouville) (hU : U.w169128)
    (hW : ∀ i, U.w418478 (W i)) (h : ∀ x ∈ U.Ω, 0 < v728589 W x) {ξ : v506607 n} (hξ : MvPolynomial.eval ξ U.Δ ≠ 0) :
    ∃ (Q : MvPolynomial (Fin n) ℂ) (a : ℕ) (C : ℝ), MvPolynomial.eval ξ Q ≠ 0 ∧
      ∀ x ∈ U.Ω, v455516 U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖ ≤ C * √(v728589 W x) := by
  have : Finite (U.v288850 ξ) := hU.2.2.2 ξ
  obtain ⟨l, hl⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℂ)
    (fun (x : U.v288850 ξ) (i : Fin r) => W i x) fun x hx =>
      (h x x.2.1).ne' ((w406581 _).2 hx)
  obtain ⟨Q, a, C, hC, hQ, hle⟩ := w334650 sh li hU (w714132 hW l)
  obtain ⟨K, -, hK⟩ := w283795 l
  refine ⟨Q, a, C * K, hQ ξ hξ fun x hx => hl ⟨x, hx⟩, fun x hx => (hle x hx).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hK _) hC.le

end w591438

open w591438 in
theorem w625345 : w071507 := by
  intro sh li _ n X _ U r W hU hW h
  obtain ⟨a, C, hC⟩ := w330590 U (g := fun x => √(v728589 W x))
    fun ξ hξ => w834387 sh li hU hW h hξ
  refine ⟨2 * a, C ^ 2, fun x hx => ?_⟩
  have h₁ : v455516 U.Δ (U.p x) ^ (2 * a) * 1 ≤ C ^ 2 * v728589 W x := by
    have := pow_le_pow_left₀ (pow_nonneg (w622393 _ _) a) (hC x hx) 2
    rwa [mul_pow, Real.sq_sqrt (h x hx).le, ← pow_mul, mul_comm a 2, ← mul_one (_ ^ (2 * a))] at this
  have h₂ := (w932602 _ _ _ _ _).1 h₁
  rw [mul_one] at h₂
  exact h₂.trans_eq (by ring)

end w439130.w705092.v776857
