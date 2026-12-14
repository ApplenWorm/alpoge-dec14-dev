module

public import P.M57269
public import P.M39691

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w920300

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w535383.w600025

theorem w235177 {a₀ x y : ℝ} (ha : 0 < a₀) : a₀ * Real.exp (-y) < a₀ * Real.exp (-x) ↔ x < y := by
  constructor
  · intro h
    by_contra hc
    have hc' := not_lt.mp hc
    have : Real.exp (-x) ≤ Real.exp (-y) := Real.exp_le_exp.mpr (by linarith)
    have := mul_le_mul_of_nonneg_left this ha.le
    linarith
  · intro h
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) ha

theorem w437879 {a₀ x y : ℝ} (ha : 0 < a₀) : a₀ * Real.exp (-x) ≤ a₀ * Real.exp (-y) ↔ y ≤ x := by
  constructor
  · intro h
    by_contra hc
    have hc' := not_le.mp hc
    have : Real.exp (-y) < Real.exp (-x) := Real.exp_lt_exp.mpr (by linarith)
    have := mul_lt_mul_of_pos_left this ha
    linarith
  · intro h
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) ha.le

theorem w243805 {a₀ η x : ℝ} (ha : 0 < a₀) (M : ℝ) (t : ℕ) :
    a₀ * Real.exp (-x) ∈ Set.Ioc (a₀ * Real.exp (-(M * η)) * Real.exp (t * η))
      (a₀ * Real.exp (-(M * η)) * Real.exp ((t + 1) * η)) ↔
      (M - t - 1) * η ≤ x ∧ x < (M - t) * η := by
  have e1 : a₀ * Real.exp (-(M * η)) * Real.exp (t * η) = a₀ * Real.exp (-((M - t) * η)) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have e2 : a₀ * Real.exp (-(M * η)) * Real.exp ((t + 1) * η) = a₀ * Real.exp (-((M - t - 1) * η)) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [Set.mem_Ioc, e1, e2, w235177 ha, w437879 ha]
  exact and_comm

theorem w004702 {a₀ η μ : ℝ} (ha : 0 < a₀) (hη : 0 < η) (hμ : 0 < μ) (M : ℤ) (t : ℕ) :
    μ ∈ Set.Ioc (a₀ * Real.exp (-((M : ℝ) * η)) * Real.exp (t * η))
        (a₀ * Real.exp (-((M : ℝ) * η)) * Real.exp ((t + 1) * η)) ↔
      ⌊Real.log (a₀ / μ) / η⌋ = M - t - 1 := by
  have w421773 : a₀ * Real.exp (-Real.log (a₀ / μ)) = μ := by
    have := ha.ne'
    rw [Real.exp_neg, Real.exp_log (div_pos ha hμ), inv_div]
    field_simp
  have h := w243805 (x := Real.log (a₀ / μ)) (η := η) ha (M : ℝ) t
  rw [w421773] at h
  rw [h, Int.floor_eq_iff, le_div_iff₀ hη, div_lt_iff₀ hη]
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem w027857 {β₀ A a : ℝ} {c : ℕ} {B : ℝ} (w231743 : w177254 L β₀ A a c B) (b : Fin w231743.I)
    (τ : L ≃ₐ[ℚ] L) (u : ℝ) : 0 ≤ w231743.w664428 b τ u := by
  unfold w177254.w664428 w738418
  refine Finset.sum_nonneg fun ν _ => ?_
  unfold w697876
  split_ifs <;> positivity

theorem w286001 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ w402844 : ℕ, c₀ ≤ w402844 → ∀ (w908345 w066321 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
    ∀ bi : Fin w231743.I × Fin R.v958648, ∃ g : w566519, w231743.a₀ / (R.q₀ : ℝ) ^ 3 ≤ g.β ∧ g.β ≤ w231743.a₀ / R.q₀ ∧
      (g.K : ℝ) ≤ w231743.x ^ (a + 12) ∧ Real.exp (g.K * g.η) ≤ 2 ∧
      w354910.w662836 g w231743.sc.n (w342988 w231743.a₀ (R.S (.inr bi))) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hc₀⟩ := w497097.v075138 (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun w402844 w380836 w908345 w066321 c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hc₀ w402844 w380836 w908345 w066321 c B
  refine ⟨max x₁ 8, fun w231743 R hx bi => ?_⟩
  have w418287 : (8 : ℝ) ≤ w231743.x := le_trans (le_max_right _ _) hx
  obtain ⟨-, -, -, w577631, -⟩ := hx₁ w231743 R (le_trans (le_max_left _ _) hx)
  have hx0 : 0 < w231743.x := by linarith
  have hx1 : 1 ≤ w231743.x := by linarith
  have hT : (100 : ℝ) ≤ w231743.sc.T := w231743.sc.w487912
  have hh : 0 < w231743.h := lt_of_lt_of_le (by positivity) w231743.w370779.w712866
  have ha₀ : 0 < w231743.a₀ := by unfold w177254.a₀; positivity
  have w458178 : 0 < w231743.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) w231743.w835297
  have hM : (1 : ℝ) ≤ R.M₀ := by exact_mod_cast R.w309291
  have w029106 : 0 < R.w253013 := by unfold w497097.w253013; positivity
  have w390617 : R.w253013 ≤ 1 / 50 := by
    unfold w497097.w253013
    exact (div_le_self w458178.le hM).trans w231743.w551512
  have w471167 : R.w253013 ≤ 1 / 10 := by linarith
  obtain ⟨w547309, w500062⟩ := w519570 w029106 w471167
  have w046760 : (0 : ℝ) < w548596 R.w253013 := by exact_mod_cast w547309
  have w762708 : w231743.x ≤ R.q₀ := by
    have h1 : (1 : ℝ) ≤ (a + 12) * cH + 10 * (a + 8) := by
      have ha := R.w128842
      have : (0 : ℝ) ≤ (a + 12) * cH := mul_nonneg (by linarith) (Nat.cast_nonneg cH)
      linarith
    calc w231743.x = w231743.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ w231743.x ^ ((a + 12) * cH + 10 * (a + 8)) := Real.rpow_le_rpow_of_exponent_le hx1 h1
      _ ≤ R.q₀ := R.w313123
  have w190203 : (0 : ℝ) < R.q₀ := by linarith
  have hL2 : 2 ≤ R.w388437 := by
    unfold w497097.w388437
    have w376869 : Real.log 8 ≤ Real.log R.q₀ := Real.log_le_log (by norm_num) (by linarith)
    have w661768 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      norm_num
    have := Real.log_two_gt_d9
    linarith
  have w203211 := Real.log_two_lt_d9
  have w967888 : ((bi.2 : ℕ) : ℝ) + 1 ≤ R.v958648 := by exact_mod_cast bi.2.isLt
  have hpc : (R.v958648 : ℝ) * (R.w253013 * w548596 R.w253013) ≤ R.w388437 + 2 * Real.log 2 := by
    have hm : 0 < R.w253013 * w548596 R.w253013 := mul_pos w029106 w046760
    have hc := Nat.ceil_lt_add_one (div_nonneg (by linarith : (0 : ℝ) ≤ R.w388437) hm.le)
    have w651139 : (R.v958648 : ℝ) = ⌈R.w388437 / (R.w253013 * w548596 R.w253013)⌉₊ + 1 := by
      unfold w497097.v958648 w151171
      push_cast
      ring
    rw [w651139]
    have h1 : ((⌈R.w388437 / (R.w253013 * w548596 R.w253013)⌉₊ : ℝ) + 1) * (R.w253013 * w548596 R.w253013) ≤
        (R.w388437 / (R.w253013 * w548596 R.w253013) + 2) * (R.w253013 * w548596 R.w253013) :=
      mul_le_mul_of_nonneg_right (by linarith) hm.le
    rw [add_mul (R.w388437 / (R.w253013 * w548596 R.w253013)), div_mul_cancel₀ _ hm.ne'] at h1
    linarith
  obtain ⟨M, w357003⟩ : ∃ M : ℤ, M = ⌈R.w388437 / R.w253013⌉ + ((bi.2 : ℕ) + 1) * (w548596 R.w253013 : ℤ) := ⟨_, rfl⟩
  have w578897 : R.w388437 ≤ (⌈R.w388437 / R.w253013⌉ : ℝ) * R.w253013 := (div_le_iff₀ w029106).mp (Int.le_ceil _)
  have w053627 : (⌈R.w388437 / R.w253013⌉ : ℝ) * R.w253013 < R.w388437 + R.w253013 := by
    have := Int.ceil_lt_add_one (R.w388437 / R.w253013)
    have h := mul_lt_mul_of_pos_right this w029106
    rwa [add_mul, div_mul_cancel₀ _ w029106.ne', one_mul] at h
  have w406952 : (M : ℝ) * R.w253013 =
      (⌈R.w388437 / R.w253013⌉ : ℝ) * R.w253013 + (((bi.2 : ℕ) : ℝ) + 1) * (R.w253013 * w548596 R.w253013) := by
    rw [w357003]
    push_cast
    ring
  have hcol : (((bi.2 : ℕ) : ℝ) + 1) * (R.w253013 * w548596 R.w253013) ≤ R.v958648 * (R.w253013 * w548596 R.w253013) :=
    mul_le_mul_of_nonneg_right w967888 (mul_pos w029106 w046760).le
  have w009632 : 0 ≤ (((bi.2 : ℕ) : ℝ) + 1) * (R.w253013 * w548596 R.w253013) := by positivity
  have w400209 : R.w388437 ≤ (M : ℝ) * R.w253013 := by linarith
  have w238992 : (M : ℝ) * R.w253013 ≤ 3 * R.w388437 := by linarith
  have w869705 : 0 < w231743.a₀ * Real.exp (-((M : ℝ) * R.w253013)) := mul_pos ha₀ (Real.exp_pos _)
  refine ⟨⟨w231743.a₀ * Real.exp (-((M : ℝ) * R.w253013)), R.w253013, w548596 R.w253013, w869705, w029106, w390617⟩, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have hq3 : (R.q₀ : ℝ) ^ 3 = Real.exp (3 * R.w388437) := by
      unfold w497097.w388437
      rw [show (3 : ℝ) * Real.log R.q₀ = ((3 : ℕ) : ℝ) * Real.log R.q₀ by norm_num, Real.exp_nat_mul,
        Real.exp_log w190203]
    show w231743.a₀ / (R.q₀ : ℝ) ^ 3 ≤ w231743.a₀ * Real.exp (-((M : ℝ) * R.w253013))
    rw [hq3, div_eq_mul_inv, ← Real.exp_neg, w437879 ha₀]
    exact w238992
  ·
    have w094685 : (R.q₀ : ℝ) = Real.exp R.w388437 := by unfold w497097.w388437; rw [Real.exp_log w190203]
    show w231743.a₀ * Real.exp (-((M : ℝ) * R.w253013)) ≤ w231743.a₀ / R.q₀
    rw [w094685, div_eq_mul_inv, ← Real.exp_neg, w437879 ha₀]
    exact w400209
  ·
    show (w548596 R.w253013 : ℝ) ≤ w231743.x ^ (a + 12)
    have w537358 : (w548596 R.w253013 : ℝ) ≤ Real.log 2 / R.w253013 :=
      Nat.floor_le (div_nonneg (Real.log_nonneg one_le_two) w029106.le)
    have w390048 : Real.log 2 / R.w253013 ≤ 1 / R.w253013 := div_le_div_of_nonneg_right (by linarith) w029106.le
    have hxa : (w231743.x ^ (a + 7))⁻¹ ≤ R.w253013 := by
      have h1 : w231743.x ^ (-a) * w231743.x ^ (-7 : ℝ) ≤ w231743.η * w231743.x ^ (-7 : ℝ) :=
        mul_le_mul_of_nonneg_right w231743.w835297 (by positivity)
      have h2 : w231743.x ^ (-a) * w231743.x ^ (-7 : ℝ) = (w231743.x ^ (a + 7))⁻¹ := by
        rw [← Real.rpow_add hx0, ← Real.rpow_neg hx0.le]
        ring_nf
      have h3 := R.w732756
      unfold w497097.w253013
      linarith
    have hinv : 1 / R.w253013 ≤ w231743.x ^ (a + 7) := by
      rw [one_div]
      exact (inv_le_comm₀ (by positivity) w029106).mp hxa
    have hmono : w231743.x ^ (a + 7) ≤ w231743.x ^ (a + 12) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    linarith
  ·
    show Real.exp ((w548596 R.w253013 : ℝ) * R.w253013) ≤ 2
    calc Real.exp ((w548596 R.w253013 : ℝ) * R.w253013) ≤ Real.exp (Real.log 2) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = 2 := Real.exp_log two_pos
  ·
    have w886785 : ∀ τ u, R.S (.inr bi) τ u ≤ w231743.sc.n := by
      intro τ u
      show w383082 R.w253013 R.w388437 w231743.sc.n (w231743.w664428 bi.1) bi.2 τ u ≤ w231743.sc.n
      unfold w383082
      split_ifs
      · exact w287663 (fun τ u => w027857 w231743 bi.1 τ u) τ u
      · exact Nat.cast_nonneg _
    intro τ
    obtain ⟨-, -, g', -, -, w976902⟩ := w577631 (.inr bi)
    obtain ⟨⟨hmeas, hbdd, hanti, -⟩, -, -⟩ := w976902 τ
    refine ⟨⟨hmeas, hbdd, hanti, fun m hm => ?_⟩, ⟨fun d t ht μ hμ μ' hμ' => ?_, fun d μ hoff => ?_⟩, ?_⟩
    ·
      funext μ
      show w167969 w231743.a₀ (R.S (.inr bi) τ) m μ = 0
      unfold w167969
      rw [ite_eq_right_iff]
      rintro ⟨-, hlt⟩
      exfalso
      have h1 := w886785 τ (Real.log (w231743.a₀ / μ))
      have h2 : (w231743.sc.n : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    ·
      have w714569 : 0 < μ := lt_trans (mul_pos w869705 (Real.exp_pos _)) hμ.1
      have w273480 : 0 < μ' := lt_trans (mul_pos w869705 (Real.exp_pos _)) hμ'.1
      have hc := (w004702 ha₀ w029106 w714569 M t).mp hμ
      have hc' := (w004702 ha₀ w029106 w273480 M t).mp hμ'
      have w424931 := w063188 (L := R.w388437) (n := w231743.sc.n) (F := w231743.w664428 bi.1) w029106 (bi.2 : ℕ) τ
      have e1 : R.S (.inr bi) τ (Real.log (w231743.a₀ / μ)) = R.S (.inr bi) τ (Real.log (w231743.a₀ / μ')) := by
        show w383082 R.w253013 R.w388437 w231743.sc.n (w231743.w664428 bi.1) bi.2 τ (Real.log (w231743.a₀ / μ)) =
          w383082 R.w253013 R.w388437 w231743.sc.n (w231743.w664428 bi.1) bi.2 τ (Real.log (w231743.a₀ / μ'))
        rw [w424931 (Real.log (w231743.a₀ / μ)), w424931 (Real.log (w231743.a₀ / μ')), hc, hc']
      show w167969 w231743.a₀ (R.S (.inr bi) τ) d μ = w167969 w231743.a₀ (R.S (.inr bi) τ) d μ'
      unfold w167969
      rw [e1]
      simp only [w714569, w273480, true_and]
    ·
      show w167969 w231743.a₀ (R.S (.inr bi) τ) d μ = 0
      unfold w167969
      rw [ite_eq_right_iff]
      rintro ⟨w714569, hlt⟩
      exfalso
      have w713276 : R.S (.inr bi) τ (Real.log (w231743.a₀ / μ)) ≠ 0 := by
        have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        intro h0
        rw [h0] at hlt
        linarith
      have w660186 : ((⌈R.w388437 / R.w253013⌉ : ℝ) + ((bi.2 : ℕ) : ℝ) * w548596 R.w253013) * R.w253013 ≤
            Real.log (w231743.a₀ / μ) ∧
          Real.log (w231743.a₀ / μ) < ((⌈R.w388437 / R.w253013⌉ : ℝ) + (((bi.2 : ℕ) : ℝ) + 1) * w548596 R.w253013) * R.w253013 := by
        by_contra hcon
        apply w713276
        apply w319466 w029106 w471167
        rcases not_and_or.mp hcon with h | h
        · exact Or.inl (not_le.mp h)
        · exact Or.inr (not_lt.mp h)
      obtain ⟨N, hN⟩ : ∃ N : ℤ, N = ⌊Real.log (w231743.a₀ / μ) / R.w253013⌋ := ⟨_, rfl⟩
      have hN1 : ⌈R.w388437 / R.w253013⌉ + ((bi.2 : ℕ) : ℤ) * (w548596 R.w253013 : ℤ) ≤ N := by
        rw [hN, Int.le_floor, le_div_iff₀ w029106]
        push_cast
        exact w660186.1
      have hN2 : N < M := by
        rw [hN, Int.floor_lt, div_lt_iff₀ w029106, w357003]
        push_cast
        exact w660186.2
      obtain ⟨t, ht⟩ : ∃ t : ℕ, (t : ℤ) = M - 1 - N := ⟨(M - 1 - N).toNat, Int.toNat_of_nonneg (by omega)⟩
      have w858620 : t < w548596 R.w253013 := by
        have : (t : ℤ) < (w548596 R.w253013 : ℤ) := by rw [ht, w357003]; linarith
        exact_mod_cast this
      have hmem : μ ∈ Set.Ioc (w231743.a₀ * Real.exp (-((M : ℝ) * R.w253013)) * Real.exp (t * R.w253013))
          (w231743.a₀ * Real.exp (-((M : ℝ) * R.w253013)) * Real.exp ((t + 1) * R.w253013)) := by
        rw [w004702 ha₀ w029106 w714569 M t, ← hN]
        omega
      exact hoff t w858620 hmem
    ·
      intro k μ
      show w167969 w231743.a₀ (R.S (.inr bi) τ) k μ ≤ 1
      unfold w167969
      split_ifs <;> simp

end w535383.w600025

end w920300
