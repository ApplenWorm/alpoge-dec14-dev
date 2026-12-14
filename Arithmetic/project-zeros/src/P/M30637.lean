module

public import P.M29847
import P.M81603
import P.M71103

@[expose] public section

noncomputable section

namespace w920300.w403676

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466 MeasureTheory

theorem w360066.w550822 (V : ℕ → ℝ) (M : ℕ) :
    ∑ j ∈ Finset.range (M + 1), (V j - V (j + 1)) * (j : ℝ) ^ 2 =
      ∑ n ∈ Finset.range M, (2 * (n : ℝ) + 1) * V (n + 1) - (M : ℝ) ^ 2 * V (M + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    push_cast
    ring

namespace w831772

variable {A : v746865} {k : ℕ} (F : w831772 A k)

theorem w712040 : F.E.w492462 = k * F.w669257 := by
  simp [w904492.v999155.w492462, F.w282092]

theorem w772289 {p : ℚ × ℚ} (hp : F.E.w932892 p) (a : ℝ) :
    ((F.E.v892529 p).v933416 F.E.w492462).step a =
      (F.E.w915440 ((2 * (F.E.w492462 : ℤ) - ⌈a⌉ + 1).toNat)).map (w781849 p _) := by
  rw [w560912.w328518, F.E.tov999155.w542641 hp]
  have h : F.E.tov999155.v498322 (a - (F.E.w492462 : ℝ)) = (2 * (F.E.w492462 : ℤ) - ⌈a⌉ + 1).toNat := by
    simp only [w904492.v999155.v498322, Int.ceil_sub_natCast]
    congr 1
    ring
  rw [h]

theorem w876368 {p : ℚ × ℚ} (hp : F.E.w932892 p) {a b : ℝ} (h : ⌈a⌉ = ⌈b⌉) :
    ((F.E.v892529 p).v933416 F.E.w492462).step a = ((F.E.v892529 p).v933416 F.E.w492462).step b := by
  rw [F.w772289 hp, F.w772289 hp, h]

theorem w355858 {p : ℚ × ℚ} (hp : F.E.w932892 p) {a : ℝ} (ha : a ≤ 0) :
    val (((F.E.v892529 p).v933416 F.E.w492462).step a) = val (⊤ : A.M.Sub Unit) := by
  have hc : ⌈a⌉ ≤ 0 := Int.ceil_le.2 (by simpa using ha)
  rw [F.w772289 hp, F.E.tov999155.w254140 hp (by omega)]

theorem w401665 {p : ℚ × ℚ} (hp : F.E.w932892 p) {a : ℝ} (ha : 2 * (F.E.w492462 : ℝ) < a) :
    val (((F.E.v892529 p).v933416 F.E.w492462).step a) = 0 := by
  have hc : 2 * (F.E.w492462 : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by push_cast; exact ha)
  have h0 : (2 * (F.E.w492462 : ℤ) - ⌈a⌉ + 1).toNat = 0 := by omega
  rw [F.w772289 hp, w322504.w230914, F.E.tov999155.w371211 hp, h0]
  simp [w904492.v999155.w687699]

theorem w785004 {p : ℚ × ℚ} (hp : F.E.w932892 p) {n : ℕ} (hn : n < 2 * F.E.w492462) :
    val (((F.E.v892529 p).v933416 F.E.w492462).step ((n : ℝ) + 1)) = F.E.w687699 (2 * F.E.w492462 - n) := by
  rw [F.w772289 hp, w322504.w230914, F.E.tov999155.w371211 hp]
  have h1 : ⌈(n : ℝ) + 1⌉ = (n : ℤ) + 1 := by rw [Int.ceil_add_one, Int.ceil_natCast]
  rw [h1]
  congr 1
  omega

theorem w043521 {p : ℚ × ℚ} (hp : F.E.w932892 p) (e : ℕ) : 0 ≤ F.E.w687699 e := by
  rw [← F.E.tov999155.w371211 hp e, ← w322504.w230914]
  exact w560912.w919790 _

theorem w510436 {p : ℚ × ℚ} (hp : F.E.w932892 p) (e : ℕ) : F.E.w687699 e ≤ 1 := by
  rw [← F.E.tov999155.w371211 hp e, ← w322504.w230914, ← A.mass, ← w322504.w948958]
  exact w560912.w021539 _

theorem w666329 {p : ℚ × ℚ} (hp : F.E.w932892 p) :
    w225675 ((F.E.v892529 p).v933416 F.E.w492462) ^ 2 =
      ∑ n : Fin (k * (2 * F.w669257)), (2 * (n : ℝ) + 1) * F.E.w687699 ((k * (2 * F.w669257)) - n) := by
  have hN : k * (2 * F.w669257) = 2 * F.E.w492462 := by rw [F.w712040]; ring
  obtain ⟨V, hV⟩ : ∃ V : ℕ → ℝ, V = fun j : ℕ => val (((F.E.v892529 p).v933416 F.E.w492462).step (j : ℝ)) := ⟨_, rfl⟩
  have hw : ∀ j : ℕ, 0 ≤ V j - V (j + 1) := fun j => by
    rw [hV]
    dsimp only
    push_cast
    exact sub_nonneg.2 (w560912.w472769 (((F.E.v892529 p).v933416 F.E.w492462).anti (by linarith)))
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure ℝ,
      μ = ∑ j ∈ Finset.range (2 * F.E.w492462 + 1), ENNReal.ofReal (V j - V (j + 1)) • Measure.dirac (j : ℝ) :=
    ⟨_, rfl⟩
  haveI : IsFiniteMeasure μ := ⟨by
    rw [hμ, Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.2 fun j _ => by
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have w451795 : ((F.E.v892529 p).v933416 F.E.w492462).v008408 = μ := by
    refine w560912.w556583 _ fun a => ?_
    have w220495 : ∀ j ∈ Finset.range (2 * F.E.w492462 + 1),
        (ENNReal.ofReal (V j - V (j + 1)) • Measure.dirac (j : ℝ)) (Set.Ici a) =
          ENNReal.ofReal (val (((F.E.v892529 p).v933416 F.E.w492462).step (max a (j : ℝ))) -
            val (((F.E.v892529 p).v933416 F.E.w492462).step (max a ((j + 1 : ℕ) : ℝ)))) := by
      intro j _
      rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ici, hV]
      dsimp only
      push_cast
      by_cases haj : a ≤ (j : ℝ)
      · rw [Set.indicator_of_mem (show (j : ℝ) ∈ Set.Ici a from haj), Pi.one_apply, mul_one,
          max_eq_right haj, max_eq_right (by linarith)]
      · push_neg at haj
        rw [Set.indicator_of_notMem (show (j : ℝ) ∉ Set.Ici a from not_le.2 haj), mul_zero,
          max_eq_left haj.le]
        by_cases w350689 : a ≤ (j : ℝ) + 1
        · have h1 : ⌈a⌉ = (j : ℤ) + 1 := by
            rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
          have h2 : ⌈(j : ℝ) + 1⌉ = (j : ℤ) + 1 := by rw [Int.ceil_add_one, Int.ceil_natCast]
          rw [max_eq_right w350689, F.w876368 hp (h1.trans h2.symm), sub_self, ENNReal.ofReal_zero]
        · push_neg at w350689
          rw [max_eq_left w350689.le, sub_self, ENNReal.ofReal_zero]
    have hnn : ∀ j ∈ Finset.range (2 * F.E.w492462 + 1),
        0 ≤ val (((F.E.v892529 p).v933416 F.E.w492462).step (max a (j : ℝ))) -
          val (((F.E.v892529 p).v933416 F.E.w492462).step (max a ((j + 1 : ℕ) : ℝ))) := fun j _ =>
      sub_nonneg.2 (w560912.w472769 (((F.E.v892529 p).v933416 F.E.w492462).anti
        (max_le_max le_rfl (by push_cast; linarith))))
    rw [measureReal_def, hμ, Measure.finsetSum_apply, Finset.sum_congr rfl w220495,
      ← ENNReal.ofReal_sum_of_nonneg hnn, ENNReal.toReal_ofReal (Finset.sum_nonneg hnn)]
    have w427663 := Finset.sum_range_sub'
      (fun j : ℕ => val (((F.E.v892529 p).v933416 F.E.w492462).step (max a (j : ℝ)))) (2 * F.E.w492462 + 1)
    rw [w427663, F.w401665 hp (a := max a ((2 * F.E.w492462 + 1 : ℕ) : ℝ))
      (lt_of_lt_of_le (by push_cast; linarith) (le_max_right _ _)), sub_zero]
    by_cases ha : a ≤ 0
    · rw [Nat.cast_zero, max_eq_right ha, F.w355858 hp le_rfl, F.w355858 hp ha]
    · push_neg at ha
      rw [Nat.cast_zero, max_eq_left ha.le]
  rw [w560912.w748461, w451795, hμ,
    integral_finsetSum_measure (fun j _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  rw [Finset.sum_congr rfl fun j _ => by
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw j), smul_eq_mul]]
  rw [w360066.w550822 V (2 * F.E.w492462)]
  have hV0 : V (2 * F.E.w492462 + 1) = 0 := by
    rw [hV]
    exact F.w401665 hp (by push_cast; linarith)
  rw [hV0, mul_zero, sub_zero,
    Fin.sum_univ_eq_sum_range (fun n => (2 * (n : ℝ) + 1) * F.E.w687699 (k * (2 * F.w669257) - n)), hN]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_range] at hn
  rw [hV]
  dsimp only
  push_cast
  rw [F.w785004 hp hn]

theorem w475914 {p : ℚ × ℚ} (hp : F.E.w932892 p) :
    ∑ n : Fin (k * (2 * F.w669257)), (((n : ℕ) / k : ℕ) : ℝ) * F.E.w687699 ((k * (2 * F.w669257)) - n) ≤
      w225675 ((F.E.v892529 p).v933416 F.E.w492462) ^ 2 / (2 * k) := by
  rw [F.w666329 hp, Finset.sum_div]
  refine Finset.sum_le_sum fun n _ => ?_
  have hρ := F.w043521 hp (k * (2 * F.w669257) - n)
  rcases Nat.eq_zero_or_pos k with hk | hk
  · have := n.2
    simp [hk] at this
  · have w942730 : (0 : ℝ) < k := by exact_mod_cast hk
    have h1 : (((n : ℕ) / k : ℕ) :    ℝ) ≤ (2 * (n : ℝ) + 1) / (2 * k) :=
      calc (((n : ℕ) / k : ℕ) : ℝ)    ≤ ((n : ℕ) : ℝ) / k := Nat.cast_div_le
        _ ≤ (2 * (n : ℝ) + 1) / (2    * k) := by
          rw [div_le_div_iff₀ w942730 (by positivity)]
          nlinarith
    calc (((n : ℕ) / k : ℕ) : ℝ) *    F.E.w687699 (k * (2 * F.w669257) - n)
        ≤ (2 * (n : ℝ) + 1) / (2 *    k) * F.E.w687699 (k * (2 * F.w669257) - n) :=
          mul_le_mul_of_nonneg_right  h1 hρ
      _ = (2 * (n : ℝ) + 1) * F.E.w687699 (k * (2 * F.w669257) - n) / (2 * k) := by ring

theorem w491340 {p : ℚ × ℚ} (hp : F.E.w932892 p) :
    w225675 ((F.E.v892529 p).v933416 F.E.w492462) ^ 2 / (2 * k) - 2 * k * (2 * F.w669257 : ℕ) ≤
      ∑ n : Fin (k * (2 * F.w669257)), ((n : ℝ) / k - 1) * F.E.w687699 ((k * (2 * F.w669257)) - n) := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp
  have w942730 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [F.w666329 hp]
  have hS : ∑ n : Fin (k * (2 * F.w669257)), F.E.w687699 (k * (2 * F.w669257) - n) ≤ (k : ℝ) * (2 * F.w669257) := by
    calc ∑ n : Fin (k * (2 * F.w669257)), F.E.w687699 (k * (2 * F.w669257) - n)
        ≤ ∑ _n : Fin (k * (2 * F.w669257)), (1 : ℝ) := Finset.sum_le_sum fun n _ => F.w510436 hp _
      _ = (k : ℝ) * (2 * F.w669257) := by simp
  have hS0 : 0 ≤ ∑ n : Fin (k * (2 * F.w669257)), F.E.w687699 (k * (2 * F.w669257) - n) :=
    Finset.sum_nonneg fun n _ => F.w043521 hp _
  have heq : ∑ n : Fin (k * (2 * F.w669257)), ((n : ℝ) / k - 1) * F.E.w687699 (k * (2 * F.w669257) - n) =
      (∑ n : Fin (k * (2 * F.w669257)), (2 * (n : ℝ) + 1) * F.E.w687699 (k * (2 * F.w669257) - n)) / (2 * k) -
        (1 + 1 / (2 * k)) * ∑ n : Fin (k * (2 * F.w669257)), F.E.w687699 (k * (2 * F.w669257) - n) := by
    rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    field_simp
    ring
  rw [heq]
  have w186242 : 1 / (2 * (k : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hm : 1 / (2 * (k : ℝ)) * ∑ n : Fin (k * (2 * F.w669257)), F.E.w687699 (k * (2 * F.w669257) - n) ≤
      1 / 2 * ∑ n : Fin (k * (2 * F.w669257)), F.E.w687699 (k * (2 * F.w669257) - n) :=
    mul_le_mul_of_nonneg_right w186242 hS0
  have w221876 : (0 : ℝ) ≤ (k : ℝ) * (2 * F.w669257) := by positivity
  push_cast
  nlinarith

end w831772

end w920300.w403676

