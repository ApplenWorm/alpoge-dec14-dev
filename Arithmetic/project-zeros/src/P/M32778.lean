module
public import P.M19487

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.w651662.w455554

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857 w920300.v493898 w920300.w651662

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

theorem w491507 {w675108 : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : w883580.w849085 w675108 b) (w238492 : w675108 ≤ n) (t : ℝ≥0) :
    w883580.w849085 n (t • b) := by
  obtain ⟨hm, ⟨B, hB⟩, ha, hz⟩ := hb
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) zero_le'
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (ha m μ) zero_le'
  · simp only [Pi.smul_apply]
    rw [hz m (w238492.trans hm'), _root_.smul_zero]

theorem w484914 (a : ℝ) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : 0 ≤ w721260 a b j μ := le_max_left _ _

theorem w098015 {a : ℝ} (ha : 0 ≤ a) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : w721260 a b j μ ≤ 3 * a * b j μ := by
  unfold w721260
  have hb : (0 : ℝ) ≤ b j μ := NNReal.coe_nonneg _
  have h1 := min_le_left (a * b j μ) μ
  have h2 := min_le_right (a * b j μ) μ
  have h3 : 0 ≤ a * b j μ := mul_nonneg ha hb
  refine max_le (by positivity) ?_
  nlinarith

theorem w008797 {a : ℝ} (ha : 0 ≤ a) {x y : ℝ} (hxy : x ≤ y) (μ : ℝ) :
    |max 0 (6 * min (a * x) μ - 3 * a * x - 2 * μ) - max 0 (6 * min (a * y) μ - 3 * a * y - 2 * μ)| ≤
      3 * a * (y - x) := by
  have hax : a * x ≤ a * y := mul_le_mul_of_nonneg_left hxy ha
  have w745081 : |(6 * min (a * x) μ - 3 * a * x - 2 * μ) - (6 * min (a * y) μ - 3 * a * y - 2 * μ)| ≤
      3 * a * (y - x) := by
    rw [abs_le]
    rcases min_cases (a * x) μ with ⟨h1, w860464⟩ | ⟨h1, w860464⟩ <;>
      rcases min_cases (a * y) μ with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> rw [h1, h2] <;> constructor <;> linarith
  calc _ = |max (6 * min (a * x) μ - 3 * a * x - 2 * μ) 0 - max (6 * min (a * y) μ - 3 * a * y - 2 * μ) 0| := by
        rw [max_comm 0, max_comm 0]
    _ ≤ _ := abs_max_sub_max_le_abs _ _ _
    _ ≤ _ := w745081

theorem w484343 {a : ℝ} (ha : 0 ≤ a) (b : ℕ → ℝ → ℝ≥0) {j j' : ℕ} {μ : ℝ} (hb : b j' μ ≤ b j μ) {ρ : ℝ}
    (hρ : |ρ| ≤ r / 2) :
    3 * a * r * (b j' μ : ℝ) / 2 + w721260 a b j' μ * ρ ≤ 3 * a * r * (b j μ : ℝ) / 2 + w721260 a b j μ * ρ := by
  have hb' : (b j' μ : ℝ) ≤ b j μ := by exact_mod_cast hb
  have h := w008797 ha hb' μ
  have hpos : 0 ≤ 3 * a * ((b j μ : ℝ) - b j' μ) := mul_nonneg (by positivity) (by linarith)
  have hm : (w721260 a b j' μ - w721260 a b j μ) * ρ ≤ 3 * a * ((b j μ : ℝ) - b j' μ) * (r / 2) := by
    calc _ ≤ |(w721260 a b j' μ - w721260 a b j μ) * ρ| := le_abs_self _
      _ = |w721260 a b j' μ - w721260 a b j μ| * |ρ| := abs_mul _ _
      _ ≤ _ := mul_le_mul h hρ (abs_nonneg _) hpos
  nlinarith

theorem w680920 (i : Fin (r + 1)) : |w047857.w687699 r i| ≤ r / 2 := by
  unfold w047857.w687699
  have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have h1 : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.2
  rw [abs_le]
  constructor <;> linarith

theorem w754240 (i : Fin r) : w047857.w687699 r i.succ = w047857.w687699 r i.castSucc - 1 := by
  unfold w047857.w687699
  simp only [Fin.val_succ, Fin.coe_castSucc]
  push_cast
  ring

theorem w548344 (L : w325693 p n) : w192414 n (w186447 r L.a L.b L.c) := by
  obtain ⟨w367314, ⟨w808137, w287275⟩, hba, hbz⟩ := L.w118035
  obtain ⟨w672386, ⟨w708367, hBc⟩, hca, hcz⟩ := L.w510227
  have ha : (0 : ℝ) ≤ L.a := NNReal.coe_nonneg _
  intro i
  refine ⟨fun m => ?_, ⟨(3 * (L.a : ℝ) * (w708367 + r / 2) + 6 * L.a * r).toNNReal, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · have hb := w367314 m
    have hc := w672386 m
    refine Measurable.indicator ?_ (measurableSet_Ici : MeasurableSet (Set.Ici (0.76 * (L.a : ℝ))))
    unfold w721260
    fun_prop
  · simp only [w186447, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have hc : (L.c m μ : ℝ) ≤ w708367 := by exact_mod_cast hBc m μ
      have hb1 : (L.b m μ : ℝ) ≤ 1 := by exact_mod_cast L.w478416 m μ
      have w055743 : (0 : ℝ) ≤ L.b m μ := NNReal.coe_nonneg _
      have hg0 := w484914 (L.a : ℝ) L.b m μ
      have hg := w098015 ha L.b m μ
      have hρ := (abs_le.mp (w680920 (r := r) i)).2
      have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      have h1 : w721260 L.a L.b m μ * w047857.w687699 r i ≤ w721260 L.a L.b m μ * (r / 2) := mul_le_mul_of_nonneg_left hρ hg0
      have h2 : w721260 L.a L.b m μ * (r / 2) ≤ 3 * L.a * (r / 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith
      have h3 : (L.a : ℝ) * L.c m μ ≤ L.a * w708367 := mul_le_mul_of_nonneg_left hc ha
      have h4 : (L.a : ℝ) * r * L.b m μ ≤ L.a * r * 1 := mul_le_mul_of_nonneg_left hb1 (mul_nonneg ha hr)
      have h5 : (0 : ℝ) ≤ L.a * r := mul_nonneg ha hr
      linarith
    · exact zero_le'
  · simp only [w186447, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have hcf : (L.b m μ : ℝ) + L.c (m + 1) μ ≤ L.c m μ := by exact_mod_cast L.w898692 m μ
      have w055743 : (0 : ℝ) ≤ L.b m μ := NNReal.coe_nonneg _
      have h := w484343 (r := r) ha L.b (hba m μ) (w680920 i)
      nlinarith
    · exact le_refl _
  · funext μ
    have w055743 : L.b m μ = 0 := by simp [hbz m (L.w795644.trans hm)]
    have hc0 : L.c m μ = 0 := by simp [hcz m (L.w795644.trans hm)]
    have hg : w721260 L.a L.b m μ = 0 := by
      unfold w721260
      rw [w055743]
      simp only [NNReal.coe_zero, mul_zero, sub_zero]
      apply max_eq_left
      have := min_le_left (0 : ℝ) μ
      have := min_le_right (0 : ℝ) μ
      linarith
    simp only [w186447, Set.indicator, Pi.zero_apply]
    rw [hg, w055743, hc0]
    simp

theorem w672513 (L : w325693 p n) : w948984 p (w186447 r L.a L.b L.c) := by
  have ha : (0 : ℝ) ≤ L.a := NNReal.coe_nonneg _
  refine ⟨fun i j μ _ => ?_, fun i j μ _ => ?_⟩
  · simp only [w186447, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      rw [w754240]
      have := w484914 (L.a : ℝ) L.b j μ
      nlinarith
    · exact le_refl _
  · simp only [w186447, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      rw [w754240]
      have hcf : (L.b j μ : ℝ) + L.c (j + 1) μ ≤ L.c j μ := by exact_mod_cast L.w898692 j μ
      have hb := L.w118035.2.2.1 j μ
      have h := w484343 (r := r) ha L.b hb (w680920 i.castSucc)
      have hg := w098015 ha L.b j μ
      have h3 : 3 * (L.a : ℝ) * ((L.b j μ : ℝ) + L.c (j + 1) μ) ≤ 3 * L.a * L.c j μ :=
        mul_le_mul_of_nonneg_left hcf (by positivity)
      nlinarith
    · exact le_refl _

end w920300.w651662.w455554
