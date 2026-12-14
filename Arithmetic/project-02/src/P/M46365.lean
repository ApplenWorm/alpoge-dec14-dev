import P.M17143

noncomputable section

open MvPolynomial w439130.V w439130.V.w052580 NumberField
open w439130.w733592.w726078 w439130.w733592.w254250

namespace w439130.w633140

theorem w949724 : w652785 := by
  classical
  intro L K _ _ _ X Δ F N _ _ _ _ s π y T w hc hC hπ w799057 hT
  obtain ⟨w167635, a, ha, w524822⟩ := hC
  intro j b l hl hx hr he hlt
  dsimp only [w546665.v684650] at hl hr he hlt ⊢
  obtain ⟨O, hO⟩ := w733592.w759731 F N π w.1 (fun a c => w.add_le a c)
  have hsub : ∀ a ∈ O, a ∈ π.A := fun a ha => w263124 hπ w.1 O hO ha
  have w869306 : ∀ a ∈ π.A, w (π.val a) ≤ 1 → a ∈ O := fun a ha h => (hO a ha).1.2 h
  have w322930 : ∀ a ∈ O, w (π.val a) ≤ 1 := fun a ha => (hO a (hsub a ha)).1.1 ha
  have w242314 : ∀ a, O.valuation a < 1 → w (π.val a) < 1 := fun a ha =>
    (hO a (hsub a ((O.valuation_le_one_iff a).1 ha.le))).2.1 ha
  have hyb : y b ≠ 0 := hc.v915263 w167635.1 b fun i => (w585182.1 (hx i).1).1
  have w502249 : ∀ i, y i / y b ∈ O := fun i => by
    obtain ⟨hm, w500811⟩ := hx i
    rw [← (hc.w893250 i b hyb).2]
    exact w869306 _ (w585182.1 hm).2 (by rwa [w939580] at w500811)
  have hE : ∀ l', aeval X.x (Δ.eqn j l') / X.x b ^ Δ.deg j ∈ s.A ∧
      s.val (aeval X.x (Δ.eqn j l') / X.x b ^ Δ.deg j) = a j l' / y b ^ Δ.deg j := fun l' =>
    hc.w403925 (Δ.homogeneous j l') b hyb (w799057 j l') (ha j l')
  obtain ⟨w162504, w686898⟩ := w585182.1 he
  rw [w939580] at hlt ⊢
  have hvu : O.valuation (s.val (aeval X.x (Δ.eqn j l) / X.x b ^ Δ.deg j)) < 1 := (hO _ w686898).2.2 hlt
  have w740289 : ∀ l', O.valuation (a j l' / y b ^ Δ.deg j) < 1 := by
    intro l'
    obtain ⟨hrm, hrw⟩ := hr l'
    obtain ⟨hr1, w367731⟩ := w585182.1 hrm
    have w831384 := w869306 _ w367731 (by rwa [w939580] at hrw)
    have heq : aeval X.x (Δ.eqn j l') / X.x b ^ Δ.deg j =
        aeval X.x (Δ.eqn j l') / aeval X.x (Δ.eqn j l) * (aeval X.x (Δ.eqn j l) / X.x b ^ Δ.deg j) := by
      rw [div_mul_div_cancel₀ hl]
    rw [← (hE l').2, heq, v939105 s hr1 w162504, map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 w831384)).trans_lt hvu
  rcases w524822 O (fun c w251034 => w869306 c (hT c w251034).1 (hT c w251034).2) j b hyb w502249 with
    ⟨l', hl'⟩ | ⟨x', w769502, w205954⟩
  · exact absurd hl' (not_le.2 (w740289 l'))
  have w076789 := w205954 l
  rw [← (hE l).2] at w076789
  set u := s.val (aeval X.x (Δ.eqn j l) / X.x b ^ Δ.deg j) with w657862
  have w378092 := Δ.w124439
  have w815846 : O.valuation x' ^ Δ.level < 1 := pow_lt_one₀ zero_le w769502 w378092.ne'
  rcases Nat.eq_zero_or_pos (Δ.weight j) with hw0 | w398848
  · rw [hw0, pow_zero] at w076789
    exact absurd w076789 (not_le.2 w815846)
  have w561123 : x' ∈ O := (O.valuation_le_one_iff x').1 w769502.le
  have w644148 := hsub x' w561123
  have hwx' := w517797 w (w242314 x' w769502)
  have key : w (π.val u) ^ Δ.weight j ≤ w (π.val x') ^ Δ.level := by
    by_cases hx0 : x' = 0
    · have w961853 : O.valuation u = 0 := by
        rw [hx0, map_zero, zero_pow w378092.ne'] at w076789
        exact (pow_eq_zero_iff w398848.ne').1 (le_antisymm w076789 zero_le)
      rw [(Valuation.zero_iff _).1 w961853, w390056, map_zero, zero_pow w398848.ne']
      exact pow_nonneg (apply_nonneg w _) _
    have w712842 : x' ^ Δ.level ≠ 0 := pow_ne_zero _ hx0
    have w966650 : u ^ Δ.weight j / x' ^ Δ.level ∈ O := by
      rw [← O.valuation_le_one_iff, map_div₀, map_pow, map_pow]
      exact div_le_one_of_le₀ w076789 zero_le
    have hq := hsub _ w966650
    calc w (π.val u) ^ Δ.weight j = w (π.val (u ^ Δ.weight j)) := by rw [v855644 π w686898, map_pow]
      _ = w (π.val (u ^ Δ.weight j / x' ^ Δ.level)) * w (π.val x') ^ Δ.level := by
          conv_lhs => rw [← div_mul_cancel₀ (u ^ Δ.weight j) w712842]
          rw [v939105 π hq (pow_mem w644148 _), v855644 π w644148, map_mul, map_pow]
      _ ≤ 1 * w (π.val x') ^ Δ.level :=
          mul_le_mul_of_nonneg_right (w322930 _ w966650) (pow_nonneg (apply_nonneg w _) _)
      _ = _ := one_mul _
  have hN : (0 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := lt_trans zero_lt_one (v142292 w)
  calc w (π.val u) ^ Δ.weight j * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ Δ.level ≤
        ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ^ Δ.level *
          (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ Δ.level :=
        mul_le_mul_of_nonneg_right (key.trans (pow_le_pow_left₀ (apply_nonneg w _) hwx' _)) (by positivity)
    _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hN.ne', one_pow]

end w439130.w633140
