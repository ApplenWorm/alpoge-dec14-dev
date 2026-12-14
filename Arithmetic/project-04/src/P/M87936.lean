import P.M41888
import P.M59626

noncomputable section

open MvPolynomial w439130.V w439130.V.w052580 NumberField Module Height

namespace w439130.w733592.w254250

open w439130.w733592.w726078

section w633140

variable {k K F E : Type} [Field k] [Field K] [Algebra k K] [Field F] [Algebra k F] [Field E]

theorem w727602 {M : ℕ} (s : v294081 K F) (hk : ∀ a : k, s.val (algebraMap k K a) = algebraMap k F a)
    (x : Fin (M + 1) → K) (y : Fin (M + 1) → F) (hx : ∀ i, x i ∈ s.A ∧ y i = y 0 * s.val (x i)) (hy0 : y 0 ≠ 0)
    {b : Fin (M + 1)} (hb : (x b)⁻¹ ∈ s.A) {Q : MvPolynomial (Fin (M + 1)) k} {n : ℕ} (hQ : Q.IsHomogeneous n) :
    aeval x Q / x b ^ n ∈ s.A ∧ aeval y Q / y b ^ n = s.val (aeval x Q / x b ^ n) := by
  obtain ⟨hm, w573381⟩ := w613453 s hk x y hx hQ
  have hinv : (x b ^ n)⁻¹ ∈ s.A := by
    rw [← inv_pow]
    exact pow_mem hb n
  refine ⟨by rw [div_eq_mul_inv]; exact mul_mem hm hinv, ?_⟩
  have hyb : y b ^ n = y 0 ^ n * s.val (x b) ^ n := by rw [(hx b).2, mul_pow]
  rw [v834441 s hm (pow_mem (hx b).1 n) hinv, v855644 s (hx b).1, w573381, hyb, mul_div_mul_left _ _ (pow_ne_zero n hy0)]

theorem w263124 {π : v294081 F E} (hπ : w399005 π) (w : AbsoluteValue E ℝ) (O : ValuationSubring F)
    (hO : ∀ a ∈ π.A, (a ∈ O ↔ w (π.val a) ≤ 1) ∧ (O.valuation a < 1 ↔ w (π.val a) < 1)) {a : F} (ha : a ∈ O) :
    a ∈ π.A := by
  by_contra hna
  rcases hπ a with h | ⟨h1, h2⟩
  · exact hna h
  have ha0 : a ≠ 0 := fun h0 => hna (h0 ▸ zero_mem _)
  have hlt : O.valuation a⁻¹ < 1 := (hO a⁻¹ h1).2.2 (by rw [h2, map_zero]; exact zero_lt_one)
  have hle : O.valuation a ≤ 1 := (O.valuation_le_one_iff a).2 ha
  have w313712 : O.valuation a * O.valuation a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ ha0, map_one]
  have w728137 : O.valuation a * O.valuation a⁻¹ < 1 := (mul_le_of_le_one_left' hle).trans_lt hlt
  rw [w313712] at w728137
  exact lt_irrefl _ w728137

variable [NumberField E]

theorem w589676 (w031609 : w376600) {Y : v827334 k K} (Δ : w546665 Y) (s : v294081 K F) {π : v294081 F E}
    (hπ : w399005 π) (y : Fin (Y.M + 1) → F) (T : Finset F)
    (hk : ∀ a : k, s.val (algebraMap k K a) = algebraMap k F a)
    (hy : ∀ i, Y.x i ∈ s.A ∧ y i = y 0 * s.val (Y.x i)) (hy0 : y 0 ≠ 0) (w852013 : ∀ i, (Y.x i)⁻¹ ∈ s.A)
    (hT : ∀ c ∈ T, c ∈ π.A) (hc : Δ.w119656 T y)
    (w : FinitePlace E) (hw : ∀ c ∈ T, w (π.val c) ≤ 1) : Δ.v407544 (comp π s) w := by
  intro j b l hl hx hr he hlt
  obtain ⟨O, hO⟩ := w031609 F E π w.1 (fun a c => w.add_le a c)
  have hsub : ∀ a ∈ O, a ∈ π.A := fun a ha => w263124 hπ w.1 O hO ha
  have w869306 : ∀ a ∈ π.A, w (π.val a) ≤ 1 → a ∈ O := fun a ha h => (hO a ha).1.2 h
  have w322930 : ∀ a ∈ O, w (π.val a) ≤ 1 := fun a ha => (hO a (hsub a ha)).1.1 ha
  have w242314 : ∀ a, O.valuation a < 1 → w (π.val a) < 1 := fun a ha =>
    (hO a (hsub a ((O.valuation_le_one_iff a).1 ha.le))).2.1 ha
  have hxb := hy b
  have w881113 : s.val (Y.x b) ≠ 0 := v422543 s hxb.1 (w852013 b) (Y.x_ne b)
  have hyb : y b ≠ 0 := by
    rw [hxb.2]
    exact mul_ne_zero hy0 w881113
  have w502249 : ∀ i, y i / y b ∈ O := fun i => by
    obtain ⟨hm, w500811⟩ := hx i
    have w107972 : y i / y b = s.val (Y.x i / Y.x b) := by
      rw [v834441 s (hy i).1 hxb.1 (w852013 b), (hy i).2, hxb.2, mul_div_mul_left _ _ hy0]
    rw [w107972]
    exact w869306 _ (w585182.1 hm).2 (by rwa [w939580] at w500811)
  have hE : ∀ l', aeval Y.x (Δ.eqn j l') / Y.x b ^ Δ.deg j ∈ s.A ∧
      aeval y (Δ.eqn j l') / y b ^ Δ.deg j = s.val (aeval Y.x (Δ.eqn j l') / Y.x b ^ Δ.deg j) := fun l' =>
    w727602 s hk Y.x y hy hy0 (w852013 b) (Δ.homogeneous j l')
  obtain ⟨w162504, w686898⟩ := w585182.1 he
  rw [w939580] at hlt ⊢
  have hvu : O.valuation (s.val (aeval Y.x (Δ.eqn j l) / Y.x b ^ Δ.deg j)) < 1 := (hO _ w686898).2.2 hlt
  have w740289 : ∀ l', O.valuation (aeval y (Δ.eqn j l') / y b ^ Δ.deg j) < 1 := by
    intro l'
    obtain ⟨hrm, hrw⟩ := hr l'
    obtain ⟨hr1, w367731⟩ := w585182.1 hrm
    have w831384 := w869306 _ w367731 (by rwa [w939580] at hrw)
    have heq : aeval Y.x (Δ.eqn j l') / Y.x b ^ Δ.deg j =
        aeval Y.x (Δ.eqn j l') / aeval Y.x (Δ.eqn j l) * (aeval Y.x (Δ.eqn j l) / Y.x b ^ Δ.deg j) := by
      rw [div_mul_div_cancel₀ hl]
    rw [(hE l').2, heq, v939105 s hr1 w162504, map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 w831384)).trans_lt hvu
  rcases hc O (fun c w251034 => w869306 c (hT c w251034) (hw c w251034)) j b hyb w502249 with ⟨l', hl'⟩ | ⟨x', w769502, w205954⟩
  · exact absurd hl' (not_le.2 (w740289 l'))
  have w076789 := w205954 l
  rw [(hE l).2] at w076789
  set u := s.val (aeval Y.x (Δ.eqn j l) / Y.x b ^ Δ.deg j) with w657862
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

end w633140

end w439130.w733592.w254250
