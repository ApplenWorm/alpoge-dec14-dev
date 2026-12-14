import P.M00384

set_option autoImplicit false
noncomputable section
namespace w810138.w527224
open Metric

namespace w110910

theorem w079362 (c : ℂ) {δ : ℝ} (hδ : 0 < δ) : (ball c δ).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => c + ((δ / (n + 2) : ℝ) : ℂ)) ?_ ?_
  · intro m n h
    have h2 : ((δ / (m + 2) : ℝ) : ℂ) = ((δ / (n + 2) : ℝ) : ℂ) := by simpa using h
    have h3 : δ / (m + 2) = δ / (n + 2) := by exact_mod_cast h2
    have hm : (0 : ℝ) < m + 2 := by positivity
    have hn : (0 : ℝ) < n + 2 := by positivity
    rw [div_eq_div_iff hm.ne' hn.ne'] at h3
    have : (m : ℝ) = n := by nlinarith
    exact_mod_cast this
  · intro n
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem w308310 {d : Type} [Fintype d] (P : MvPolynomial d ℚ) (hP : P ≠ 0) :
    Dense {y : d → ℂ | MvPolynomial.aeval y P ≠ 0} := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨c, hc⟩
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hU c hc
  by_contra w713276
  rw [Set.not_nonempty_iff_eq_empty] at w713276
  apply hP
  have hz : ∀ y ∈ ball c δ, MvPolynomial.aeval y P = 0 := by
    intro y hy
    by_contra k
    have : y ∈ U ∩ {y : d → ℂ | MvPolynomial.aeval y P ≠ 0} := ⟨hb hy, k⟩
    rw [w713276] at this
    exact this
  have hm : MvPolynomial.map (algebraMap ℚ ℂ) P = 0 := by
    apply MvPolynomial.funext_set (fun i => ball (c i) δ) (fun i => w079362 (c i) hδ)
    intro x hx
    rw [MvPolynomial.eval_map, map_zero, ← MvPolynomial.aeval_def]
    apply hz
    rw [mem_ball, dist_pi_lt_iff hδ]
    intro i
    exact hx i (Set.mem_univ i)
  exact MvPolynomial.map_injective _ (algebraMap ℚ ℂ).injective (by rw [hm, map_zero])

theorem v777704 : w226838 := by
  intro d _ a ε hε
  have hc : Countable (MvPolynomial d ℚ) := by
    refine Function.Injective.countable (f := fun P : MvPolynomial d ℚ =>
      Finsupp.onFinset P.support (fun m => P.coeff m) (fun m h => MvPolynomial.mem_support_iff.2 h)) ?_
    intro P Q h
    ext m
    have := DFunLike.congr_fun h m
    simpa [Finsupp.onFinset_apply] using this
  have ho : ∀ P : {P : MvPolynomial d ℚ // P ≠ 0}, IsOpen {y : d → ℂ | MvPolynomial.aeval y P.1 ≠ 0} := by
    intro P
    have : Continuous fun y : d → ℂ => MvPolynomial.aeval y P.1 := by
      simp only [MvPolynomial.aeval_def, ← MvPolynomial.eval_map]
      exact MvPolynomial.continuous_eval _
    exact isOpen_ne_fun this continuous_const
  have hD := dense_iInter_of_isOpen ho (fun P => w308310 P.1 P.2)
  obtain ⟨y, hy1, hy2⟩ := hD.inter_open_nonempty (ball a ε) isOpen_ball ⟨a, mem_ball_self hε⟩
  refine ⟨y, hy1, ?_⟩
  rw [algebraicIndependent_iff]
  intro p hp
  by_contra k
  exact (Set.mem_iInter.1 hy2 ⟨p, k⟩) hp


end w110910

theorem w570480 : w226838 := w110910.v777704

end w810138.w527224
