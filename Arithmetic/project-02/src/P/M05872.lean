import P.M30414

noncomputable section

namespace w439130.w893729.Val

open Module w902588 IntermediateField Polynomial
open scoped NNReal Classical

namespace w789151

theorem w904435 {K : Type} [Field K] (V : ValuationSubring K) {y : K} (hy : y ≠ 0)
    (h1 : y ∈ V) (h2 : y⁻¹ ∈ V) : V.valuation y = 1 := by
  have a := (V.valuation_le_one_iff y).mpr h1
  have c := (V.valuation_le_one_iff y⁻¹).mpr h2
  rw [map_inv₀] at c
  have w713276 : V.valuation y ≠ 0 := by simpa using hy
  exact le_antisymm a ((inv_le_one₀ (zero_lt_iff.mpr w713276)).mp c)

theorem w026699 {k K : Type} [Field k] [Field K] [Algebra k K] (X : Frame k K) {s : ℕ}
    (b : Fin s → k) (hb : Function.Injective b) (β : Valuation k ℝ≥0) (w : ℕ) (φ : K)
    (w147913 : w482155 (v115716 β) X b w φ ≤ 1) (i j' : Fin s) (hj' : j' ≠ i) (j : Fin (v957260 X)) :
    w290733 (v115716 β) (v159054 X ((φ * v809484 X b ^ w) ^ (j.1 + 1))) (b i) (β (b i - b j')) ≤
      ((∏ l ∈ Finset.univ.erase i, max (β (b i - b j')) (β (b i - b l)) : ℝ≥0) ^ (w * (j.1 + 1)) : ℝ≥0) := by
  set ρ : ℝ := (β (b i - b j') : ℝ) with hρ
  have w083854 : 0 < ρ := by
    rw [hρ, NNReal.coe_pos, pos_iff_ne_zero, Ne, Valuation.zero_iff, sub_eq_zero]
    exact fun h => hj' (hb h).symm
  set g := w290733 (v115716 β) (v159054 X ((φ * v809484 X b ^ w) ^ (j.1 + 1))) (b i) ρ with hg
  have hg0 : 0 ≤ g := Real.iSup_nonneg fun _ => mul_nonneg (NNReal.coe_nonneg _) (pow_nonneg w083854.le _)
  set M : ℝ := ∏ l ∈ Finset.univ.erase i, max ρ (β (b i - b l)) with hM
  have w931902 : 0 < M := Finset.prod_pos fun l _ => lt_max_of_lt_left w083854
  have w728137 : ∏ l, max ρ (v115716 β (b i - b l)) = ρ * M := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [v115716, sub_self, map_zero, NNReal.coe_zero, max_eq_left w083854.le, hM]
  have hgs : w648733 (v115716 β) X b w φ (b i) ρ ≤ 1 := by
    refine le_trans ?_ w147913
    exact le_ciSup (f := fun π : Fin s × Fin s => w648733 (v115716 β) X b w φ (b π.1) (v115716 β (b π.1 - b π.2)))
      (Set.finite_range _).bddAbove (i, j')
  have hsup : g ^ (1 / ((j.1 : ℝ) + 1)) ≤
      ⨆ i' : Fin (v957260 X), w290733 (v115716 β) (v159054 X ((φ * v809484 X b ^ w) ^ (i'.1 + 1))) (b i) ρ ^ (1 / ((i'.1 : ℝ) + 1)) :=
    le_ciSup (f := fun i' : Fin (v957260 X) =>
      w290733 (v115716 β) (v159054 X ((φ * v809484 X b ^ w) ^ (i'.1 + 1))) (b i) ρ ^ (1 / ((i'.1 : ℝ) + 1)))
      (Set.finite_range _).bddAbove j
  unfold w648733 at hgs
  rw [w728137, div_mul_cancel_left₀ w083854.ne'] at hgs
  have w432456 : g ^ (1 / ((j.1 : ℝ) + 1)) ≤ M ^ w := by
    have h := le_trans (mul_le_mul_of_nonneg_right hsup (by positivity)) hgs
    rw [inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)] at h
    exact h
  have w610183 : ((j.1 + 1 : ℕ) : ℝ)⁻¹ = 1 / ((j.1 : ℝ) + 1) := by push_cast; rw [one_div]
  have key : g = (g ^ (1 / ((j.1 : ℝ) + 1))) ^ (j.1 + 1) := by
    rw [← w610183, Real.rpow_inv_natCast_pow hg0 (Nat.succ_ne_zero _)]
  rw [key]
  calc (g ^ (1 / ((j.1 : ℝ) + 1))) ^ (j.1 + 1) ≤ (M ^ w) ^ (j.1 + 1) :=
        pow_le_pow_left₀ (by positivity) w432456 _
    _ = _ := by rw [← pow_mul, hM]; push_cast; rfl

theorem w412264 {k K : Type} [Field k] [Field K] [Algebra k K] (X : Frame k K) {s : ℕ}
    (b : Fin s → k) (hx : ∀ c, X.x ≠ algebraMap k K c) (w : ℕ) (φ : K) (i : Fin s) (n : ℕ)
    (w592256 : w101466 X ((φ * v809484 X b ^ w) ^ n)) :
    algebraMap k⟮X.x⟯ K (Algebra.trace k⟮X.x⟯ K ((φ * (X.x - algebraMap k K (b i)) ^ w) ^ n)) =
      aeval X.x (v159054 X ((φ * v809484 X b ^ w) ^ n)) /
        (∏ l ∈ Finset.univ.erase i, (X.x - algebraMap k K (b l))) ^ (w * n) := by
  set Q : k⟮X.x⟯ := ∏ l ∈ Finset.univ.erase i, (AdjoinSimple.gen k X.x - algebraMap k k⟮X.x⟯ (b l))
    with hQ
  have w375737 : algebraMap k⟮X.x⟯ K Q = ∏ l ∈ Finset.univ.erase i, (X.x - algebraMap k K (b l)) := by
    simp only [hQ, map_prod, map_sub, AdjoinSimple.algebraMap_gen, ← IsScalarTower.algebraMap_apply]
  have w561534 : (∏ l ∈ Finset.univ.erase i, (X.x - algebraMap k K (b l))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l _ => sub_ne_zero.mpr (hx (b l))
  have hψ : (φ * (X.x - algebraMap k K (b i)) ^ w) ^ n = (Q ^ (w * n))⁻¹ • (φ * v809484 X b ^ w) ^ n := by
    rw [Algebra.smul_def, map_inv₀, map_pow, w375737, v809484,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    generalize ∏ l ∈ Finset.univ.erase i, (X.x - algebraMap k K (b l)) = P at w561534 ⊢
    generalize X.x - algebraMap k K (b i) = t
    field_simp
    ring
  rw [hψ, LinearMap.map_smul, smul_eq_mul, map_mul, map_inv₀, map_pow, w375737, ← w592256,
    ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen, div_eq_inv_mul]

end w789151

theorem w774236 : w549891 := by
  intro _ hPow w230038 w819823 w876472 k K _ _ _ _ X s b hB β N w V hN w945698 hV φ hφ w147913
  have : CharZero k := w030724.w734117 (F := K)
  obtain ⟨w208364, hfin, -⟩ := w230038 k K X s b hB
  have hx : ∀ c, X.x ≠ algebraMap k K c := fun c h => w208364 (by rw [h]; exact isAlgebraic_algebraMap c)
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ
    (fun j => V.valuation (X.x - algebraMap k K (b j)))
    ⟨⟨0, by have := hB.two; omega⟩, Finset.mem_univ _⟩
  refine ⟨i, (V.valuation_le_one_iff _).mp ?_⟩
  have : CharZero k⟮X.x⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮X.x⟯).injective
  have w076243 : V.valuation (N.factorial : K) = 1 := by
    have w532320 : (N.factorial : k) ≠ 0 := fun h => by rw [h, map_zero] at w945698; exact zero_ne_one w945698
    rw [← map_natCast (algebraMap k K)]
    refine w789151.w904435 V ((_root_.map_ne_zero _).mpr w532320) ((hV _).mpr w945698.le) ?_
    rw [← map_inv₀, hV, map_inv₀, w945698, inv_one]
  refine hPow k⟮X.x⟯ K V.ValueGroup V.valuation (φ * (X.x - algebraMap k K (b i)) ^ w) 1 N hN w076243 ?_
  intro j hj
  rw [one_pow, V.valuation_le_one_iff]
  obtain ⟨w592256, w795580⟩ := w819823 k K X s b hB w φ hφ (j + 1)
  rw [w789151.w412264 X b hx w φ i (j + 1) w592256]
  refine w876472 k K β V X.x s (w * (j + 1)) b i _ hV hB.inj hB.two hx ?_
    (fun l => hi l (Finset.mem_univ l)) ?_
  · refine w795580.trans ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  · intro j' hj'
    exact w789151.w026699 X b hB.inj β w φ w147913 i j' hj' ⟨j, hj⟩

end w439130.w893729.Val
