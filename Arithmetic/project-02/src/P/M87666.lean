import P.M24923

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w303889
open w541206 w742786
open w772194 (v506607)

theorem w921915 {R : Type} [CommRing R] {k : ℕ} (hk : 0 < k) (e : v167553 k → R) : ∃ E : R[X],
    ∀ (ρ : R →+* ℂ) (d : ℕ) (u : w209440 k d) (T : ℂ), u.1 = ρ ∘ e → (u.F T).natDegree = k →
      (E.eval₂ ρ T ≠ 0 ↔ (u.F T).Separable) := by
  let F : R[X][X] := X ^ k - C (X ^ (k + 1)) + ∑ p : v167553 k, C (C (e p) * X ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)
  refine ⟨resultant F F.derivative k (k - 1), fun ρ d u T hu hd => ?_⟩
  have hF : F.map (eval₂RingHom ρ T) = u.F T := by
    simp only [F, w209440.F, hu, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_mul,
      Polynomial.map_pow, map_X, map_C, coe_eval₂RingHom, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, Function.comp]
  have h0 : u.F T ≠ 0 := ne_zero_of_natDegree_gt (hd ▸ hk)
  rw [← coe_eval₂RingHom, ← resultant_map_map, ← derivative_map, hF]
  generalize u.F T = q at hd h0
  rw [← hd, ← natDegree_derivative, Ne, resultant_eq_zero_iff, separable_def]
  simp [h0]

end w439130.w705092.w303889
