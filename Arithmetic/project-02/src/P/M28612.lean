import P.M30414

noncomputable section

namespace w439130.w893729.Val

open Module w902588 IntermediateField Polynomial
open scoped NNReal Classical

namespace w759267

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w789033 (hP : w787180) (β : Valuation k ℝ≥0) (p : k[X]) (c : k) {ρ : ℝ} (hρ : 0 < ρ) :
    0 ≤ w290733 (v115716 β) p c ρ := by
  obtain ⟨j, hj⟩ := (hP k β c ρ hρ).w571671 p
  rw [hj]
  exact mul_nonneg (NNReal.coe_nonneg _) (pow_nonneg hρ.le _)

end w759267

open w759267 in
theorem w691994 : w910409 := by
  intro hP hS hO hF k K _ _ _ _ X s b hb β N w hN hβ φ hφ c ρ hρ ν hν
  obtain ⟨-, hfd, -, -⟩ := hO k K X s b hb
  have hk : CharZero k := w030724.w734117 (F := K)
  have hkx : CharZero k⟮X.x⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮X.x⟯).injective
  have w592256 := fun i => ((hF k K X s b hb) w φ hφ i).1
  set ψ := φ * v809484 X b ^ w with hψ
  set G : ℝ := ⨆ i : Fin (v957260 X), w290733 (v115716 β) (v159054 X (ψ ^ (i.1 + 1))) c ρ ^ (1 / (i.1 + 1 : ℝ))
  have w736210 : 0 ≤ G := Real.iSup_nonneg fun i => Real.rpow_nonneg (w789033 hP β _ c hρ) _
  have w107972 : ∀ p : k[X],
      (ν (algebraMap k⟮X.x⟯ K (aeval (AdjoinSimple.gen k X.x) p)) : ℝ) = w290733 (v115716 β) p c ρ := by
    intro p
    rw [← Polynomial.aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
    exact hν p
  have hle : ν ψ ≤ G.toNNReal := by
    refine hS k⟮X.x⟯ K ℝ≥0 ν ψ _ N hN ?_ ?_
    · have h1 := hν (C (N.factorial : k))
      rw [aeval_C, (hP k β c ρ hρ).const, map_natCast] at h1
      have h2 : (β (N.factorial : k) : ℝ) = 1 := by exact_mod_cast hβ
      exact_mod_cast h1.trans h2
    · intro i hi
      rw [← w592256 (i + 1)]
      rw [← NNReal.coe_le_coe, NNReal.coe_pow, w107972, Real.coe_toNNReal _ w736210]
      have hg := w789033 hP β (v159054 X (ψ ^ (i + 1))) c hρ
      have hi' : w290733 (v115716 β) (v159054 X (ψ ^ (i + 1))) c ρ ^ (1 / (i + 1 : ℝ)) ≤ G :=
        le_ciSup (f := fun j : Fin (v957260 X) =>
          w290733 (v115716 β) (v159054 X (ψ ^ (j.1 + 1))) c ρ ^ (1 / (j.1 + 1 : ℝ))) (Finite.bddAbove_range _) ⟨i, hi⟩
      calc w290733 (v115716 β) (v159054 X (ψ ^ (i + 1))) c ρ
          = (w290733 (v115716 β) (v159054 X (ψ ^ (i + 1))) c ρ ^ (1 / (i + 1 : ℝ))) ^ (i + 1) := by
            rw [one_div, show (i + 1 : ℝ) = ((i + 1 : ℕ) : ℝ) by push_cast; ring,
              Real.rpow_inv_natCast_pow hg (Nat.succ_ne_zero i)]
        _ ≤ G ^ (i + 1) := pow_le_pow_left₀ (Real.rpow_nonneg hg _) hi' _
  have w745081 : ∀ j, (ν (X.x - algebraMap k K (b j)) : ℝ) = max ρ (β (c - b j)) := by
    intro j
    have h1 := hν (Polynomial.X - C (b j))
    rwa [map_sub, aeval_X, aeval_C, (hP k β c ρ hρ).lin] at h1
  have w094430 : 0 < ∏ j, max ρ (β (c - b j) : ℝ) :=
    Finset.prod_pos fun j _ => lt_of_lt_of_le hρ (le_max_left _ _)
  have w137697 : (ν φ : ℝ) * (∏ j, max ρ (β (c - b j) : ℝ)) ^ w ≤ G := by
    have h1 : (ν ψ : ℝ) ≤ G := by
      have h2 := NNReal.coe_le_coe.mpr hle
      rwa [Real.coe_toNNReal _ w736210] at h2
    rw [hψ, map_mul, map_pow, v809484, map_prod, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_prod] at h1
    simpa only [w745081] using h1
  show (ν φ : ℝ) * ρ ^ w ≤ G * (ρ / ∏ j, max ρ (β (c - b j) : ℝ)) ^ w
  calc (ν φ : ℝ) * ρ ^ w
      = ((ν φ : ℝ) * (∏ j, max ρ (β (c - b j) : ℝ)) ^ w) * (ρ / ∏ j, max ρ (β (c - b j) : ℝ)) ^ w := by
        rw [div_pow, mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ (pow_ne_zero _ w094430.ne')]
    _ ≤ G * (ρ / ∏ j, max ρ (β (c - b j) : ℝ)) ^ w :=
        mul_le_mul_of_nonneg_right w137697 (pow_nonneg (div_nonneg hρ.le w094430.le) _)

end w439130.w893729.Val
