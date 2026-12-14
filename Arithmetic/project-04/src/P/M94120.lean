import P.M18942
import P.M22012

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

namespace w591438

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : w166840 X n}

theorem w334650 (sh : w742713) (li : Liouville) (hU : U.w169128) {f : X → ℂ} (hf : U.w418478 f) :
    ∃ (Q : MvPolynomial (Fin n) ℂ) (a : ℕ), ∃ C > (0 : ℝ),
      (∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → (∀ x ∈ U.v288850 ξ, f x ≠ 0) → MvPolynomial.eval ξ Q ≠ 0) ∧
      ∀ x ∈ U.Ω, v455516 U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖ ≤ C * ‖f x‖ := by
  obtain ⟨w499379, a, C₀, hC₀⟩ := hf
  set m := a * (U.Δ.totalDegree + 1)
  set F : X → ℂ := fun x => MvPolynomial.eval (U.p x) U.Δ ^ a * f x with hF
  have hC : (1 : ℝ) ≤ max C₀ 1 := le_max_right _ _
  set C := max C₀ 1
  have w444788 : ∀ x ∈ U.Ω, ‖F x‖ ≤ C * (1 + w142498 (U.p x)) ^ m := fun x hx => by
    rw [hF, norm_mul, norm_pow]
    exact (hC₀ x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_pos (w754003 _) _).le)
  obtain ⟨Q, hQ⟩ := w888721 sh li hU (w772980 (w947094 (w690205 U.Δ) a) w499379) w444788
  obtain ⟨C', hC', hΔ⟩ := w111741 U.Δ
  obtain ⟨K, hK, w182131⟩ := w160078 U.Δ
  refine ⟨Q, m * U.v957260 + U.Δ.totalDegree * a, K ^ (m * U.v957260 + U.Δ.totalDegree * a) * (C ^ U.v957260 * C' ^ a),
    by positivity, fun ξ hξ w713276 => ?_, fun x hx => ?_⟩
  · obtain ⟨r, hr, σ, -, -, hb⟩ := w653116 sh hU hξ
    have hbij := hb ξ (mem_ball_self hr)
    rw [← hQ ξ hξ, w952889 hbij]
    refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    have hi := hbij.mapsTo (mem_univ i)
    exact mul_ne_zero (pow_ne_zero _ (hU.2.1 _ hi.1)) (w713276 _ hi)
  · have hξ := hU.2.1 x hx
    obtain ⟨r, hr, σ, -, -, hb⟩ := w653116 sh hU hξ
    have hbij := hb _ (mem_ball_self hr)
    obtain ⟨j, -, hj⟩ := hbij.surjOn (show x ∈ U.v288850 (U.p x) from ⟨hx, rfl⟩)
    set T := 1 + w142498 (U.p x)
    have hT : 1 ≤ T := w140862 _
    have hB : 1 ≤ C * T ^ m := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hT)
    have w220781 : ∏ i ∈ Finset.univ.erase j, ‖F (σ i (U.p x))‖ ≤ (C * T ^ m) ^ U.v957260 := by
      refine (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (g := fun _ => C * T ^ m) fun i _ => ?_).trans ?_
      · have hi := hbij.mapsTo (mem_univ i)
        have := w444788 _ hi.1
        rwa [show U.p (σ i (U.p x)) = U.p x from hi.2] at this
      · rw [Finset.prod_const]
        exact pow_le_pow_right₀ hB ((Finset.card_le_univ _).trans (Fintype.card_fin _).le)
    have w227398 : ‖MvPolynomial.eval (U.p x) Q‖ ≤ (C' * T ^ U.Δ.totalDegree) ^ a * ‖f x‖ * (C * T ^ m) ^ U.v957260 := by
      rw [← hQ _ hξ, w952889 hbij, norm_prod,
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), show σ j (U.p x) = x from hj]
      refine mul_le_mul ?_ w220781 (Finset.prod_nonneg fun i _ => norm_nonneg _) (by positivity)
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hΔ _) _) (norm_nonneg _)
    have hρ := w622393 U.Δ (U.p x)
    calc v455516 U.Δ (U.p x) ^ (m * U.v957260 + U.Δ.totalDegree * a) * ‖MvPolynomial.eval (U.p x) Q‖
        ≤ v455516 U.Δ (U.p x) ^ (m * U.v957260 + U.Δ.totalDegree * a) *
          ((C' * T ^ U.Δ.totalDegree) ^ a * ‖f x‖ * (C * T ^ m) ^ U.v957260) :=
          mul_le_mul_of_nonneg_left w227398 (pow_nonneg hρ _)
      _ = (v455516 U.Δ (U.p x) * T) ^ (m * U.v957260 + U.Δ.totalDegree * a) * (C ^ U.v957260 * C' ^ a * ‖f x‖) := by
          simp only [mul_pow, pow_add, pow_mul]; ring
      _ ≤ K ^ (m * U.v957260 + U.Δ.totalDegree * a) * (C ^ U.v957260 * C' ^ a * ‖f x‖) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (w182131 _) _) (by positivity)
      _ = _ := by ring

end w591438

end w439130.w705092.v776857
