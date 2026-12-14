import P.M30414

noncomputable section

namespace w439130.w893729.Val

open Module w902588 IntermediateField Polynomial
open scoped NNReal Classical

namespace w274470

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w738985 (x : K) (p : k[X]) :
    aeval x p = algebraMap k⟮x⟯ K (aeval (AdjoinSimple.gen k x) p) := by
  rw [← Polynomial.aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

theorem w951423 {g t : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ t) (n : ℕ) (h : g ≤ t ^ (n + 1)) :
    g ^ (1 / (n + 1 : ℝ)) ≤ t := by
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  calc g ^ (1 / (n + 1 : ℝ)) ≤ (t ^ (n + 1)) ^ (1 / (n + 1 : ℝ)) :=
        Real.rpow_le_rpow hg h (by positivity)
    _ = t := by
        rw [one_div, show (n + 1 : ℝ) = ((n + 1 : ℕ) : ℝ) by push_cast; ring]
        exact Real.pow_rpow_inv_natCast ht (by omega)

end w274470

open w274470 in
theorem w661340 : w954408 := by
  intro hP hD hT hO hF k K _ _ _ _ X s b hb β w φ hφ c ρ hρ
  obtain ⟨w592256, hfin, -⟩ := hO k K X s b hb
  have : CharZero k := w030724.w734117 (k := k) (F := K)
  have : FiniteDimensional k⟮X.x⟯ K := hfin
  have : CharZero k⟮X.x⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮X.x⟯).injective
  obtain ⟨w366876, w430840⟩ := (hD k K β X.x c).1 ρ hρ w592256 inferInstance
  obtain ⟨ν, w039498, w976881⟩ := hT k⟮X.x⟯ K w366876 (φ * v809484 X b ^ w)
  have w840653 : v930162 β X.x c ρ ν := by
    intro p
    rw [← w430840 p, w738985, w039498]
  refine ⟨ν, w840653, ?_⟩
  have hpos : ∀ j, 0 < max ρ (v115716 β (c - b j)) := fun j => lt_of_lt_of_le hρ (le_max_left _ _)
  have w094430 : 0 < ∏ j, max ρ (v115716 β (c - b j)) := Finset.prod_pos fun j _ => hpos j
  have w450383 : (ν (v809484 X b) : ℝ) = ∏ j, max ρ (v115716 β (c - b j)) := by
    unfold v809484
    rw [map_prod, NNReal.coe_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    have h1 := w840653 (Polynomial.X - C (b j))
    simp only [map_sub, aeval_X, aeval_C] at h1
    rw [h1, (hP k β c ρ hρ).lin (b j)]
  have hsup : (⨆ i : Fin (v957260 X), w290733 (v115716 β) (v159054 X ((φ * v809484 X b ^ w) ^ (i.1 + 1))) c ρ ^
      (1 / (i.1 + 1 : ℝ))) ≤ ν (φ * v809484 X b ^ w) := by
    refine Real.iSup_le (fun i => ?_) (NNReal.coe_nonneg _)
    have htrace := (hF k K X s b hb w φ hφ (i.1 + 1)).1
    have hg : w290733 (v115716 β) (v159054 X ((φ * v809484 X b ^ w) ^ (i.1 + 1))) c ρ =
        w366876 (algebraMap k⟮X.x⟯ K (Algebra.trace k⟮X.x⟯ K ((φ * v809484 X b ^ w) ^ (i.1 + 1)))) := by
      rw [← w430840, w738985]
      unfold w101466 at htrace
      rw [htrace]
    refine w951423 (by rw [hg]; exact NNReal.coe_nonneg _) (NNReal.coe_nonneg _) i.1 ?_
    rw [hg, ← NNReal.coe_pow]
    exact_mod_cast w976881 (i.1 + 1)
  have hψ : (ν (φ * v809484 X b ^ w) : ℝ) = ν φ * (∏ j, max ρ (v115716 β (c - b j))) ^ w := by
    rw [map_mul, map_pow, NNReal.coe_mul, NNReal.coe_pow, w450383]
  unfold w648733
  calc _ ≤ (ν (φ * v809484 X b ^ w) : ℝ) * (ρ / ∏ j, max ρ (v115716 β (c - b j))) ^ w :=
        mul_le_mul_of_nonneg_right hsup (by positivity)
    _ = ν φ * ρ ^ w := by
        rw [hψ, div_pow, mul_assoc, mul_div_assoc', mul_comm (_ ^ w) (ρ ^ w), mul_div_assoc,
          div_self (pow_ne_zero _ w094430.ne'), mul_one]

end w439130.w893729.Val
