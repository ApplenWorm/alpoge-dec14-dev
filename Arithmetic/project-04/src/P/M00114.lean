module
public import P.M39924
public import P.M79229
public import P.M62939
public import P.M29358
public import P.M47420
public import P.M65979

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module
open scoped Classical

theorem w270096 : w220962 := by
  intro w257914 L _ _ ι p _ τ j ξ ψ Z g hp hτ _ hψ hmo w512847
  obtain ⟨N, A, r, b, β, n, m, R, hR, w820497⟩ := w257914 p ψ.det (le_trans (by norm_num) hp) hψ
  obtain ⟨e, H, M, _, _, _, _, _, κ, ζ, W, P, γ₀, M', _, _, _, κ', ρ, hζ, w249735, hΔ, w436931, w242663, hκ',
    w014942, hρ, w401770, hH, w051453, hle, w703266⟩ := w726039 ι hp τ j ξ hτ hR w820497 ψ rfl hmo
  let _ : Algebra L M' := ((algebraMap M M').comp (algebraMap L M)).toAlgebra
  have : IsScalarTower L M M' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨w169087, hsize⟩ := w169086 ι hp τ j ξ hτ hζ w249735 hΔ P w436931 γ₀ w242663 κ' hκ' w014942 hR
    ψ rfl e hle H hH w051453 w703266 ρ hρ w401770 Z g w512847
  set c : ℝ := (p : ℝ) ^ (1 / 4 : ℝ) / 8 with hc
  set S : HeightOneSpectrum (𝓞 M') → ℝ := fun w' => ∑ w ∈ Z,
    if w262961 w' w then g w * w191320 (F := L) w' else 0 with hS
  have hS0 : ∀ w', 0 ≤ c * S w' := fun w' => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun w hw => by
      split_ifs
      · exact mul_nonneg (w512847 w hw).2.2.1.le (Nat.cast_nonneg _)
      · exact le_rfl)
  have w887421 := w448077 M' ρ (algebraMap L M' (j 0)) (algebraMap L M' (j 1)) p (2 * N)
    A (fun w' => c * S w') Fact.out (by have := hR.pos.1; omega)
    (le_trans hR.pole (Nat.mul_le_mul_left _ (by omega))) w401770 hS0 w169087 hsize
  rw [w428660, w428660] at w887421
  have hsum : (∑ᶠ w', c * S w' * log (Ideal.absNorm w'.asIdeal)) =
      c * ∑ᶠ w', S w' * log (Ideal.absNorm w'.asIdeal) := by
    rw [mul_finsum]
    exact finsum_congr fun _ => mul_assoc _ _ _
  have key : c * ((∑ w ∈ Z, g w * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L) ≤
      2 * 10 ^ 30 * (ht (j 0) + ht (j 1) + log p ^ 3) := by
    rw [← w631312 (M := M') Z g, ← mul_div_assoc, ← hsum]
    exact w887421
  have hlhs : (p : ℝ) ^ (1 / 4 : ℝ) / 4 * (∑ w ∈ Z, g w * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L =
      2 * (c * ((∑ w ∈ Z, g w * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L)) := by
    rw [hc]
    ring
  rw [hlhs]
  linarith

end w387988.v622112
