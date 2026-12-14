import Mathlib
import P.M64212
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace w810138.w468798

private lemma w586095 {n : Type} [Fintype n] [DecidableEq n]
    (f : Module.Dual ℂ (Matrix n n ℂ)) (M : Matrix n n ℂ) :
    f M = ∑ p, ∑ q, f (Matrix.single p q 1) * M p q := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [show Matrix.single p q (M p q) = M p q • Matrix.single p q (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]

private lemma w097532 {n : Type} [Fintype n] (S : Submodule ℂ (Matrix n n ℂ))
    (M : Matrix n n ℂ) (h : ∀ f : Module.Dual ℂ (Matrix n n ℂ), (∀ x ∈ S, f x = 0) → f M = 0) :
    M ∈ S := by
  by_contra hM
  obtain ⟨f, hf, hS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hM inferInstance
  refine hf (h f fun x hx => ?_)
  have hx' : f x ∈ S.map f := Submodule.mem_map_of_mem hx
  rwa [hS, Submodule.mem_bot] at hx'

private lemma w637876 {d n : Type} [Fintype d] [Fintype n] [DecidableEq n]
    (F : (d → ℂ) → Matrix n n ℂ) (s : Set (d → ℂ)) (hF : w906474 ℂ F s)
    (f : Module.Dual ℂ (Matrix n n ℂ)) : AnalyticOnNhd ℂ (fun w => f (F w)) s := by
  have e : (fun w => f (F w)) = fun w => ∑ p, ∑ q, f (Matrix.single p q 1) * F w p q :=
    funext fun w => w586095 f (F w)
  rw [e]
  exact Finset.analyticOnNhd_fun_sum _ fun p _ => Finset.analyticOnNhd_fun_sum _ fun q _ =>
    analyticOnNhd_const.mul (hF p q)

private lemma w008640 {d n : Type} [Fintype n] [DecidableEq n] (h0 : w314287)
    (D : Set (d → ℂ)) (F : (d → ℂ) → Matrix n n ℂ) (hF : ∀ p q, w305501 D fun w => F w p q)
    (f : Module.Dual ℂ (Matrix n n ℂ)) : w305501 D fun w => f (F w) := by
  have h := (h0 (d → ℂ) d D id).1 (n × n) (fun w k => F w k.1 k.2)
    (∑ p, ∑ q, MvPolynomial.C (f (Matrix.single p q 1)) * MvPolynomial.X (p, q))
    (fun k => hF k.1 k.2)
  have e : (fun w => f (F w)) = fun w => MvPolynomial.eval (fun k : n × n => F w k.1 k.2)
      (∑ p, ∑ q, MvPolynomial.C (f (Matrix.single p q 1)) * MvPolynomial.X (p, q)) := by
    funext w
    rw [w586095 f (F w)]
    simp [map_sum]
  unfold w305501
  rw [e]
  exact h

private lemma w231306 {d n : Type} [Fintype d] [Fintype n] [DecidableEq n]
    (S : Submodule ℂ (Matrix n n ℂ)) (F : (d → ℂ) → Matrix n n ℂ) (w v : d → ℂ)
    (hF : w906474 ℂ F {w}) (hS : ∀ᶠ y in 𝓝 w, F y ∈ S) : w069117 ℂ F w v ∈ S := by
  refine w097532 S _ fun f hf => ?_
  have hd : ∀ p q, HasFDerivAt (fun y => F y p q) (fderiv ℂ (fun y => F y p q) w) w :=
    fun p q => ((hF p q) w rfl).differentiableAt.hasFDerivAt
  have hsum : HasFDerivAt (fun y => f (F y))
      (∑ p, ∑ q, f (Matrix.single p q 1) • fderiv ℂ (fun y => F y p q) w) w := by
    have h := HasFDerivAt.fun_sum (u := Finset.univ) fun p _ =>
      HasFDerivAt.fun_sum (u := Finset.univ) fun q _ => (hd p q).const_mul (f (Matrix.single p q 1))
    convert h using 1
    funext y
    exact w586095 f (F y)
  have w579418 : HasFDerivAt (fun y => f (F y)) (0 : (d → ℂ) →L[ℂ] ℂ) w :=
    (hasFDerivAt_const 0 w).congr_of_eventuallyEq (hS.mono fun y hy => hf _ hy)
  have h2 := congrArg (fun L : (d → ℂ) →L[ℂ] ℂ => L v) (hsum.unique w579418)
  rw [w586095]
  simpa [w069117] using h2

private lemma w716461 {n : Type} [Fintype n] (s : Set (Matrix n n ℂ))
    (h : ∀ x ∈ s, ∀ y ∈ s, x * y - y * x ∈ Submodule.span ℂ s) : w598045 (Submodule.span ℂ s) := by
  have h1 : ∀ x ∈ s, ∀ y ∈ Submodule.span ℂ s, x * y - y * x ∈ Submodule.span ℂ s := by
    intro x hx y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact h x hx y hy
    | zero => simp
    | add y z _ _ hy hz =>
      convert add_mem hy hz using 1
      noncomm_ring
    | smul r y _ hy =>
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
      exact Submodule.smul_mem _ r hy
  intro x hx y hy
  induction hx using Submodule.span_induction with
  | mem x hx => exact h1 x hx y hy
  | zero => simp
  | add x z _ _ hx hz =>
    convert add_mem hx hz using 1
    noncomm_ring
  | smul r x _ hx =>
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
    exact Submodule.smul_mem _ r hx

theorem w799578 : w259339 := by
  intro h0 h1 hA hB hC d n _ _ _ _ c a Δ D w636541 hc w557112 w313712 w153870
  obtain ⟨hom, w006444, hchain⟩ := hA d n c D w636541.w575932 hc w557112
  have w706694 : ∀ u ∈ Δ, ∑ i, deriv (fun t => a t i) u • v407895 c i (a u) = 0 := by
    intro u hu
    have e := hchain a u (w636541.w464246 u hu) (w636541.maps hu)
    rw [w313712 u hu, mul_one] at e
    rw [← e]
    ext p q
    have hc1 : (fun t => c (a t) p q) =ᶠ[𝓝 u] fun _ => (1 : Matrix n n ℂ) p q :=
      Filter.eventually_of_mem (w636541.isOpen.mem_nhds hu) fun t ht => congrFun (congrFun (w313712 t ht) p) q
    simp only [w069117, Matrix.of_apply, Matrix.zero_apply]
    rw [hc1.fderiv_eq]
    simp
  obtain ⟨w780697, hu2, K, μ, hμ, w000881⟩ := hB d n (v407895 c) a Δ D w636541 hom w153870
  have w503105 : a w780697 ∈ D := w636541.maps hu2
  have hΔ : ∀ᶠ u in 𝓝 w780697, u ∈ Δ := w636541.isOpen.mem_nhds hu2
  have w752278 : ∀ᶠ u in 𝓝 w780697, ∀ j, v407895 c j (a u) ∈
      Submodule.span ℂ (Set.range fun i => v407895 c i (a w780697)) := by
    refine hC d n (v407895 c) a w780697 K μ (w636541.w464246 w780697 hu2)
      (fun i p q => (hom i p q).mono (Set.singleton_subset_iff.2 w503105)) hμ w000881 ?_
    filter_upwards [hΔ] with u hu
    refine ⟨w706694 u hu, fun j => ?_⟩
    have w171211 := w006444 (a u) (w636541.maps hu)
    calc ∑ i, deriv (fun t => a t i) u •
          (w069117 ℂ (v407895 c j) (a u) (Pi.single i 1) - w069117 ℂ (v407895 c i) (a u) (Pi.single j 1))
        = ∑ i, deriv (fun t => a t i) u •
          (v407895 c i (a u) * v407895 c j (a u) - v407895 c j (a u) * v407895 c i (a u)) :=
          Finset.sum_congr rfl fun i _ => by rw [w171211 i j]
      _ = (∑ i, deriv (fun t => a t i) u • v407895 c i (a u)) * v407895 c j (a u) -
          v407895 c j (a u) * ∑ i, deriv (fun t => a t i) u • v407895 c i (a u) := by
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_sub, smul_mul_assoc, mul_smul_comm]
      _ = 0 := by rw [w706694 u hu, zero_mul, mul_zero, sub_zero]
  have w264725 : ∀ w ∈ D, ∀ j, v407895 c j w ∈ Submodule.span ℂ (Set.range fun i => v407895 c i (a w780697)) := by
    intro w hw j
    refine w097532 _ _ fun f hf => ?_
    refine (h1 d).1 D (fun w => f (v407895 c j w)) a w780697 w636541.w575932 w636541.conv.isPreconnected
      (w637876 (v407895 c j) D (hom j) f) (w008640 h0 D (v407895 c j) (w153870 j) f)
      (w636541.ind w780697 hu2) ?_ w hw
    filter_upwards [w752278, hΔ] with u hn hu
    exact ⟨w636541.maps hu, hf _ (hn j)⟩
  have w197245 : ∀ i j, w069117 ℂ (v407895 c j) (a w780697) (Pi.single i 1) ∈
      Submodule.span ℂ (Set.range fun i => v407895 c i (a w780697)) := fun i j =>
    w231306 _ _ _ _ (fun p q => (hom j p q).mono (Set.singleton_subset_iff.2 w503105))
      (Filter.eventually_of_mem (w636541.w575932.mem_nhds w503105) fun y hy => w264725 y hy j)
  refine ⟨w780697, hu2, w706694 w780697 hu2, w716461 _ ?_, w264725⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  rw [← w006444 _ w503105 i j]
  exact sub_mem (w197245 i j) (w197245 j i)

end w810138.w468798
