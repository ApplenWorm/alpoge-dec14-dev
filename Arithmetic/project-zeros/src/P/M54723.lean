module
public import P.M03453
public import P.M98280
public import P.M19487
public import P.M32778
public import P.M72443
public import P.M66593
public import P.M94009

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w210008

open w883580 w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857 w920300.v468098 w920300.w651662

section w950587

variable {r : ℕ}

private theorem w484914 (a : ℝ) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : 0 ≤ w721260 a b j μ := le_max_left _ _

private theorem w098015 {a : ℝ} (ha : 0 ≤ a) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : w721260 a b j μ ≤ 3 * a * b j μ := by
  unfold w721260
  have hb : (0 : ℝ) ≤ b j μ := NNReal.coe_nonneg _
  have h1 := min_le_left (a * b j μ) μ
  have h2 := min_le_right (a * b j μ) μ
  have h3 : 0 ≤ a * b j μ := mul_nonneg ha hb
  refine max_le (by positivity) ?_
  nlinarith

private theorem w008797 {a : ℝ} (ha : 0 ≤ a) {x y : ℝ} (hxy : x ≤ y) (μ : ℝ) :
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

private theorem w484343 {a : ℝ} (ha : 0 ≤ a) (b : ℕ → ℝ → ℝ≥0) {j j' : ℕ} {μ : ℝ} (hb : b j' μ ≤ b j μ) {ρ : ℝ}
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

private theorem w680920 (i : Fin (r + 1)) : |w047857.w687699 r i| ≤ r / 2 := by
  unfold w047857.w687699
  have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have h1 : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.2
  rw [abs_le]
  constructor <;> linarith

end w950587

private theorem w650086 {m n : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : w883580.w849085 m b) (hmn : m ≤ n) :
    w883580.w849085 n b :=
  ⟨hb.1, hb.2.1, hb.2.2.1, fun j hj => hb.2.2.2 j (hmn.trans hj)⟩

private theorem w749614 {n r : ℕ} {a : ℝ} (ha : 0 ≤ a) {b c : ℕ → ℝ → ℝ≥0} (w418262 : w883580.w849085 n b)
    (w234599 : w883580.w849085 n c) (hb1 : ∀ m μ, b m μ ≤ 1) (hcf : ∀ m μ, b m μ + c (m + 1) μ ≤ c m μ) :
    w192414 n (w186447 r a b c) := by
  obtain ⟨w367314, ⟨w808137, w287275⟩, hba, hbz⟩ := w418262
  obtain ⟨w672386, ⟨w708367, hBc⟩, hca, hcz⟩ := w234599
  intro i
  refine ⟨fun m => ?_, ⟨(3 * a * (w708367 + r / 2) + 6 * a * r).toNNReal, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · have hb := w367314 m
    have hc := w672386 m
    refine Measurable.indicator ?_ (measurableSet_Ici : MeasurableSet (Set.Ici (0.76 * a)))
    unfold w721260
    fun_prop
  · simp only [w186447, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have hc : (c m μ : ℝ) ≤ w708367 := by exact_mod_cast hBc m μ
      have w489760 : (b m μ : ℝ) ≤ 1 := by exact_mod_cast hb1 m μ
      have w055743 : (0 : ℝ) ≤ b m μ := NNReal.coe_nonneg _
      have hg0 := w484914 a b m μ
      have hg := w098015 ha b m μ
      have hρ := (abs_le.mp (w680920 (r := r) i)).2
      have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      have h1 : w721260 a b m μ * w047857.w687699 r i ≤ w721260 a b m μ * (r / 2) := mul_le_mul_of_nonneg_left hρ hg0
      have h2 : w721260 a b m μ * (r / 2) ≤ 3 * a * (r / 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith
      have h3 : a * c m μ ≤ a * w708367 := mul_le_mul_of_nonneg_left hc ha
      have h4 : a * r * b m μ ≤ a * r * 1 := mul_le_mul_of_nonneg_left w489760 (mul_nonneg ha hr)
      have h5 : (0 : ℝ) ≤ a * r := mul_nonneg ha hr
      linarith
    · exact zero_le
  · simp only [w186447, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have w896288 : (b m μ : ℝ) + c (m + 1) μ ≤ c m μ := by exact_mod_cast hcf m μ
      have w055743 : (0 : ℝ) ≤ b m μ := NNReal.coe_nonneg _
      have h := w484343 (r := r) ha b (hba m μ) (w680920 i)
      nlinarith
    · exact le_refl _
  · funext μ
    have w055743 : b m μ = 0 := by simp [hbz m hm]
    have hc0 : c m μ = 0 := by simp [hcz m hm]
    have hg : w721260 a b m μ = 0 := by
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

theorem w723908 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U w683295 US zc : ℝ} {w914655 : Φ × Fin (r + 1) → w189047},
    v037641 h η β r k₀ → w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 →
    (∀ α j k, (w914655 α j k : ℝ) ≤ r * ((w914655 α j k : ℝ) - w914655 α (j + 1) k)) →
    (∀ α j k, w914655 α j k ≤ v599355.w929785 r η k₀ α.2 j k) → (∀ α j k, ¬ v599355.w864605 η k → w914655 α j k = 0) →
    (∀ x : w386538 Φ β r, w883580.w849085 sc.n (w438565.w327204 h η β r w914655 x)) ∧
    (∀ α, w192414 sc.n (w186447 (w021946 β r) (w841399 h) ((w914655 α).w321324 h η) (w189047.w321324 (fun j k => (r : ℝ≥0) * w914655 α j k) h η))) ∧
    (∀ α, w192414 sc.n (fun l : Fin (w021946 β r + 1) => (w459410 (β := β) h η w914655 (α, l)).w321324 h η)) := by
  refine ⟨0, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U w683295 US zc w914655 hN hR hst hle hoff
  have hrn : r ≤ sc.n := hR.r_le
  have w112801 : ∀ α, (w914655 α).v364617 r k₀ (w517947 η) := fun α =>
    w817777 hN (hst α) (hle α) (hoff α)
  refine ⟨fun x => ?_, fun α => ?_, fun α l => ?_⟩
  · exact w455554.w491507 (w189047.w984150 (w112801 x.1) h η) hrn _
  · have hc : w189047.w321324 (fun j k => (r : ℝ≥0) * w914655 α j k) h η = (r : ℝ≥0) • (w914655 α).w321324 h η := by
      funext j μ
      simp only [w189047.w321324, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [hc]
    refine w749614 (by unfold w841399; linarith [hN.h_pos])
      (w650086 (w189047.w984150 (w112801 α) h η) hrn)
      (w455554.w491507 (w189047.w984150 (w112801 α) h η) hrn _) (fun m μ => ?_) (fun m μ => ?_)
    · simp only [w189047.w321324]
      split_ifs
      · exact (w112801 α).2.1 _ _
      · exact zero_le_one
    · simp only [w189047.w321324, Pi.smul_apply, smul_eq_mul]
      split_ifs
      · have hs := hst α m (⌈Real.log (μ / h) / η⌉ - 1)
        rw [← NNReal.coe_le_coe]
        push_cast
        linarith
      · simp
  · exact w650086 (w189047.w984150 (w374184 hN (w112801 α) (Nat.lt_succ_iff.mp l.isLt)) h η) hrn

end w920300.v468098.w210008
