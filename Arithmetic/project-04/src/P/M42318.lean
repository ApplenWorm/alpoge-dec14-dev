import P.M43332

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

variable {n : ℕ}

def v076777 (a : v506607 (n + 1)) (z : v506607 n) : v506607 (n + 1) := Fin.cons (a 0 + ∑ i : Fin n, a i.succ * z i) z

theorem w612160 (a : v506607 (n + 1)) (z : v506607 n) : Fin.tail (v076777 a z) = z := by
  simp [v076777]

theorem w052072 (a : v506607 (n + 1)) : Differentiable ℂ (v076777 a) := by
  refine differentiable_pi.2 (Fin.cases ?_ fun i => ?_)
  · simp only [v076777, Fin.cons_zero]; fun_prop
  · simp only [v076777, Fin.cons_succ]; fun_prop

theorem w327566 (z : v506607 n) : Differentiable ℂ fun a : v506607 (n + 1) => v076777 a z := by
  refine differentiable_pi.2 (Fin.cases ?_ fun i => ?_)
  · simp only [v076777, Fin.cons_zero]; fun_prop
  · simp only [v076777, Fin.cons_succ]; fun_prop

theorem w612031 (ξ : v506607 (n + 1)) : v076777 (Pi.single 0 (ξ 0)) (Fin.tail ξ) = ξ := by
  simp [v076777]

theorem w450704 (a : v506607 (n + 1)) (u v : v506607 n) (s : ℂ) : v076777 a (u + s • v) =
    v076777 a u + s • (Fin.cons (∑ i : Fin n, a i.succ * v i) v : v506607 (n + 1)) := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [v076777, mul_add, Finset.sum_add_distrib, Finset.mul_sum, add_assoc, mul_left_comm]
  · simp [v076777]

theorem w607638 (a : v506607 (n + 1)) (z : v506607 n) : w142498 z ≤ w142498 (v076777 a z) := by
  simp [v076777, w142498, Fin.sum_univ_succ]

theorem w855471 (a : v506607 (n + 1)) : ∃ K ≥ (1 : ℝ), ∀ z, 1 + w142498 (v076777 a z) ≤ K * (1 + w142498 z) := by
  refine ⟨1 + w142498 a, by linarith [w584610 a], fun z => ?_⟩
  have h1 : ‖a 0 + ∑ i : Fin n, a i.succ * z i‖ ≤
      ∑ j : Fin (n + 1), ‖a j‖ * (Fin.cons 1 fun i => ‖z i‖ : Fin (n + 1) → ℝ) j := by
    rw [Fin.sum_univ_succ]
    refine (norm_add_le _ _).trans ?_
    simpa using (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_mul_le (a (Fin.succ i)) (z i))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖a j‖)
    (Fin.cons 1 fun i => ‖z i‖ : Fin (n + 1) → ℝ)
  have h3 : ∑ j, (Fin.cons 1 fun i => ‖z i‖ : Fin (n + 1) → ℝ) j ^ 2 = 1 + w142498 z := by
    simp [w142498, Fin.sum_univ_succ]
  have h4 : w142498 (v076777 a z) = ‖a 0 + ∑ i : Fin n, a i.succ * z i‖ ^ 2 + w142498 z := by
    simp [v076777, w142498, Fin.sum_univ_succ]
  have h5 := (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  rw [h3] at h5
  rw [h4]
  change _ ≤ w142498 a * _ at h5
  linarith

variable {X : Type} (U : w166840 X (n + 1)) (a : v506607 (n + 1))

theorem w328206 (z : v506607 n) : MvPolynomial.eval z (U.slice a).Δ = MvPolynomial.eval (v076777 a z) U.Δ := by
  have : ∀ j, MvPolynomial.eval z ((Fin.cons (MvPolynomial.C (a 0) + ∑ i : Fin n,
      MvPolynomial.C (a i.succ) * MvPolynomial.X i) MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin n) ℂ) j) =
      v076777 a z j := Fin.cases (by simp [v076777]) (by simp [v076777])
  change MvPolynomial.eval z (MvPolynomial.aeval _ U.Δ) = _
  induction U.Δ using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X, this]

theorem w475707 (x : X) : x ∈ (U.slice a).Ω ↔ x ∈ U.Ω ∧ v076777 a ((U.slice a).p x) = U.p x := by
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => (congrFun h 0).symm⟩
  have : v076777 a ((U.slice a).p x) = Fin.cons (U.p x 0) (Fin.tail (U.p x)) := by
    rw [h]; rfl
  rw [this, Fin.cons_self_tail]

theorem w104286 (z : v506607 n) : (U.slice a).v288850 z = U.v288850 (v076777 a z) := by
  ext x
  simp only [w166840.v288850, mem_inter_iff, w475707, mem_preimage, mem_singleton_iff]
  constructor
  · rintro ⟨⟨h, h'⟩, rfl⟩
    exact ⟨h, h'.symm⟩
  · rintro ⟨h, h'⟩
    have : (U.slice a).p x = z := by
      change Fin.tail (U.p x) = z
      rw [h', w612160]
    exact ⟨⟨h, by rw [this, h']⟩, this⟩

theorem w435333 [TopologicalSpace X] {O : Set (v506607 (n + 1))} {σ : v506607 (n + 1) → X} (h : U.w166675 O σ) :
    (U.slice a).w166675 (v076777 a ⁻¹' O) (σ ∘ v076777 a) := by
  have hc := (w052072 a).continuous
  refine ⟨h.1.preimage hc, h.2.1.comp hc.continuousOn fun _ hz => hz, fun z hz => ?_⟩
  have : σ (v076777 a z) ∈ (U.slice a).v288850 z := by
    rw [w104286]
    exact h.2.2 _ hz
  exact this

end w439130.w705092.v776857
