import P.M18942
import P.M22012

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

variable {n : ℕ}

theorem w322457 (w938749 : w551207) (Δ : MvPolynomial (Fin n) ℂ) : ∃ c > (0 : ℝ), ∃ K > (0 : ℝ),
    ∀ ξ, ∀ ζ ∈ ball ξ (c * v455516 Δ ξ), MvPolynomial.eval ζ Δ ≠ 0 ∧ v455516 Δ ξ ≤ K * v455516 Δ ζ := by
  obtain ⟨c, hc, h⟩ := w938749 n Δ
  refine ⟨c, hc, 2 * (2 * Fintype.card (Fin n) + 2) ^ (Δ.totalDegree + 1), by positivity, fun ξ ζ hζ => ?_⟩
  obtain ⟨h₁, h₂⟩ := h ξ
  have hξ := w754003 ξ
  have hζ' := w754003 ζ
  have hpos : 0 < v455516 Δ ξ := (mul_pos_iff_of_pos_left hc).1 (pos_of_mem_ball hζ)
  have hΔ : 0 < ‖MvPolynomial.eval ξ Δ‖ := norm_pos_iff.2 ((w206379 Δ ξ).1 hpos)
  have hr : c * v455516 Δ ξ ≤ c * ‖MvPolynomial.eval ξ Δ‖ / (1 + w142498 ξ) ^ Δ.totalDegree := by
    rw [mul_div_assoc, v455516]
    gcongr
    · exact w140862 ξ
    · exact Nat.le_succ _
  have w313712 : ‖ζ - ξ‖ ≤ 1 :=
    ((mem_ball_iff_norm.1 hζ).le.trans hr).trans ((div_le_one (by positivity)).2 h₁)
  have w117673 : ‖MvPolynomial.eval ξ Δ‖ ≤ 2 * ‖MvPolynomial.eval ζ Δ‖ := by
    have h₃ := h₂ ζ (ball_subset_closedBall (ball_subset_ball hr hζ))
    have h₄ := norm_sub_norm_le (MvPolynomial.eval ξ Δ) (MvPolynomial.eval ζ Δ)
    rw [norm_sub_rev] at h₄
    linarith
  refine ⟨norm_pos_iff.1 (by linarith), ?_⟩
  have hw := pow_le_pow_left₀ hζ'.le (w156146 w313712) (Δ.totalDegree + 1)
  rw [mul_pow] at hw
  rw [v455516, v455516, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ ≤ 2 * ‖MvPolynomial.eval ζ Δ‖ * ((2 * Fintype.card (Fin n) + 2) ^ (Δ.totalDegree + 1) *
        (1 + w142498 ξ) ^ (Δ.totalDegree + 1)) := by gcongr
    _ = _ := by ring

theorem w443034 (sh : w742713) (w938749 : w551207) {X : Type} [TopologicalSpace X] {U : w166840 X n}
    (hU : U.w169128) {ι : Type*} [Finite ι] {F : ι → X → ℂ} (hF : ∀ i, U.w418478 (F i)) :
    ∃ a : ℕ, ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ξ r σ, U.w166675 (ball ξ r) σ → r ≤ c * v455516 U.Δ ξ →
      ∀ i, ∀ ζ ∈ ball ξ r, v455516 U.Δ ξ ^ a * ‖F i (σ ζ) - F i (σ ξ)‖ ≤ C * ‖ζ - ξ‖ := by
  obtain ⟨c, hc, K, hK, w982931⟩ := w322457 w938749 U.Δ
  obtain ⟨b, C, hC, hb⟩ := w229665 hF
  refine ⟨b + 1, c, hc, 2 * (K ^ b * C) / c, by positivity, fun ξ r σ hσ hr i ζ hζ => ?_⟩
  have hξ : ξ ∈ ball ξ r := mem_ball_self (pos_of_mem_ball hζ)
  have hs : ball ξ r ⊆ ball ξ (c * v455516 U.Δ ξ) := ball_subset_ball hr
  have hρ : 0 < v455516 U.Δ ξ := (mul_pos_iff_of_pos_left hc).1 (pos_of_mem_ball (hs hζ))
  obtain ⟨w344819, w205544⟩ := hσ.2.2 ξ hξ
  obtain ⟨τ, hτ, e⟩ := w862612 sh hU isOpen_ball (convex_ball ξ (c * v455516 U.Δ ξ))
    (fun z hz => (w982931 ξ z hz).1) w344819 (w205544.symm ▸ hs hξ)
  rw [w205544] at e
  have heq : EqOn τ σ (ball ξ r) :=
    w347426 sh hU (w446448 hτ isOpen_ball hs) hσ (convex_ball ξ r).isPreconnected hξ e
  have w700477 : ∀ z ∈ ball ξ (c * v455516 U.Δ ξ), v455516 U.Δ ξ ^ b * ‖F i (τ z)‖ ≤ K ^ b * C := fun z hz => by
    have h₁ := hb i (τ z) (hτ.2.2 z hz).1
    rw [(hτ.2.2 z hz).2] at h₁
    calc _ ≤ (K * v455516 U.Δ z) ^ b * ‖F i (τ z)‖ := by gcongr; exact (w982931 ξ z hz).2
      _ = K ^ b * (v455516 U.Δ z ^ b * ‖F i (τ z)‖) := by ring
      _ ≤ _ := by gcongr
  have hmaps : MapsTo (F i ∘ τ) (ball ξ (c * v455516 U.Δ ξ))
      (closedBall ((F i ∘ τ) ξ) (2 * (K ^ b * C) / v455516 U.Δ ξ ^ b)) := fun z hz => by
    rw [mem_closedBall_iff_norm, le_div_iff₀' (by positivity)]
    calc _ ≤ v455516 U.Δ ξ ^ b * (‖F i (τ z)‖ + ‖F i (τ ξ)‖) := by gcongr; exact norm_sub_le _ _
      _ ≤ _ := by linarith [w700477 z hz, w700477 ξ (hs hξ)]
  have key := Complex.dist_le_div_mul_dist_of_mapsTo_ball ((hF i).1 _ _ hτ) hmaps (hs hζ)
  simp only [Function.comp_apply, dist_eq_norm, heq hζ, e] at key
  calc _ ≤ v455516 U.Δ ξ ^ (b + 1) * (2 * (K ^ b * C) / v455516 U.Δ ξ ^ b / (c * v455516 U.Δ ξ) * ‖ζ - ξ‖) := by gcongr
    _ = _ := by rw [pow_succ]; field_simp

end w439130.w705092.v776857
