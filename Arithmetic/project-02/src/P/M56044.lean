import P.M18942

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

namespace w068415

theorem w788642 {n d : ℕ} {S : Set (v506607 n)} {F : v506607 n → ℂ → ℂ}
    (hF : ∀ ξ ∈ S, ∃ y : Fin d → ℂ, ∀ s, F ξ s = ∏ i, (s - y i))
    (hQ : ∀ s, ∃ Q : MvPolynomial (Fin n) ℂ, ∀ ξ ∈ S, F ξ s = MvPolynomial.eval ξ Q) :
    ∃ P : Polynomial (MvPolynomial (Fin n) ℂ), ∀ ξ ∈ S, ∀ s, P.eval₂ (MvPolynomial.eval ξ) s = F ξ s := by
  classical
  choose Q hQ using hQ
  set v : Fin (d + 1) → ℂ := fun j => (j : ℕ)
  have w573381 : Set.InjOn v (Finset.univ : Finset (Fin (d + 1))) := fun i _ j _ h =>
    Fin.ext (Nat.cast_injective (R := ℂ) h)
  refine ⟨∑ j, Polynomial.C (Q (v j)) * (Lagrange.basis Finset.univ v j).map MvPolynomial.C, fun ξ hξ s => ?_⟩
  obtain ⟨y, hy⟩ := hF ξ hξ
  set G : Polynomial ℂ := ∏ i, (Polynomial.X - Polynomial.C (y i)) with hG
  have w415612 : ∀ t, G.eval t = F ξ t := fun t => by simp [hG, hy, Polynomial.eval_prod]
  have w795580 : G.degree < (Finset.univ : Finset (Fin (d + 1))).card := by
    rw [hG, Polynomial.degree_prod]
    simp only [Polynomial.degree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one]
    exact_mod_cast Nat.lt_succ_self d
  have hC : (MvPolynomial.eval ξ).comp MvPolynomial.C = RingHom.id ℂ := RingHom.ext fun c => by simp
  rw [← w415612 s, Lagrange.eq_interpolate w573381 w795580, Lagrange.interpolate_apply, Polynomial.eval₂_finsetSum,
    Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_map, hC, Polynomial.eval₂_id, Polynomial.eval_mul,
    Polynomial.eval_C, w415612, hQ _ ξ hξ]

end w068415

theorem w471780 : w796376 := by
  intro sh li n X _ U hU
  refine ⟨w113339, fun f g hf hg => ⟨w211944 hf hg, w234660 hf hg⟩, fun f g => w087933,
    fun f hf => ?_⟩
  obtain ⟨w499379, a, C, hC⟩ := hf
  refine ⟨a, w068415.w788642 (d := U.v957260) (S := {ξ | MvPolynomial.eval ξ U.Δ ≠ 0})
    (F := fun ξ s => ∏ᶠ x ∈ U.v288850 ξ, (s - MvPolynomial.eval ξ U.Δ ^ a * f x)) (fun ξ hξ => ?_) fun s => ?_⟩
  · obtain ⟨r, hr, σ, -, -, hσ⟩ := w653116 sh hU hξ
    exact ⟨fun i => MvPolynomial.eval ξ U.Δ ^ a * f (σ i ξ), fun s =>
      w952889 (hσ ξ (mem_ball_self hr)) _⟩
  · obtain ⟨Q, hQ⟩ := w888721 sh li hU
      (f := fun x => s - MvPolynomial.eval (U.p x) U.Δ ^ a * f x)
      (w340370 (w244508 s) (w772980 (w947094 (w690205 U.Δ) a) w499379)) (m := a * (U.Δ.totalDegree + 1))
      (C := ‖s‖ + C) fun x hx => by
        have h₁ : 1 ≤ (1 + w142498 (U.p x)) ^ (a * (U.Δ.totalDegree + 1)) := one_le_pow₀ (w140862 _)
        have h₂ := hC x hx
        have h₃ := norm_sub_le s (MvPolynomial.eval (U.p x) U.Δ ^ a * f x)
        rw [norm_mul, norm_pow] at h₃
        nlinarith [norm_nonneg s]
    refine ⟨Q, fun ξ hξ => (finprod_mem_congr rfl fun x hx => ?_).trans (hQ ξ hξ)⟩
    rw [show U.p x = ξ from hx.2]

end w439130.w705092.v776857
