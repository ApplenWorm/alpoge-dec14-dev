module
public import P.M75473
public import P.M19487
public import P.M59994
public import P.M55205
public import P.M75122

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857

open w651662

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

private theorem w363501 {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) :
    h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η) < μ ∧
      μ ≤ h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) := by
  have h1 : ((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) < Real.log (μ / h) / η := by
    push_cast; linarith [Int.ceil_lt_add_one (Real.log (μ / h) / η)]
  have h2 : Real.log (μ / h) / η ≤ ((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1 := by
    push_cast; linarith [Int.le_ceil (Real.log (μ / h) / η)]
  have w491374 : 0 < μ / h := div_pos hμ hh
  constructor
  · have e : ((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η < Real.log (μ / h) := by
      have := mul_lt_mul_of_pos_right h1 hη
      rwa [div_mul_cancel₀ _ hη.ne'] at this
    have := Real.exp_lt_exp.mpr e
    rw [Real.exp_log w491374] at this
    calc h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η) < h * (μ / h) :=
          mul_lt_mul_of_pos_left this hh
      _ = μ := by field_simp
  · have e : Real.log (μ / h) ≤ (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η := by
      have := mul_le_mul_of_nonneg_right h2 hη.le
      rwa [div_mul_cancel₀ _ hη.ne'] at this
    have := Real.exp_le_exp.mpr e
    rw [Real.exp_log w491374] at this
    calc μ = h * (μ / h) := by field_simp
      _ ≤ h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) :=
          mul_le_mul_of_nonneg_left this hh.le

private theorem w682465 (P : w189047) (h η : ℝ) (j : ℕ) : Measurable (P.w321324 h η j) := by
  unfold w189047.w321324
  refine Measurable.ite (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) ?_ measurable_const
  exact (measurable_of_countable fun z : ℤ => P j (z - 1)).comp
    (Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η))

private theorem w790988 (X Y D : ℝ) (hD : 0 < D) : |max X 0 / D - max (Y / D) 0| ≤ |X - Y| / D := by
  have e : max X 0 / D = max (X / D) 0 := by rw [← max_div_div_right hD.le, zero_div]
  rw [e]
  calc |max (X / D) 0 - max (Y / D) 0| ≤ |X / D - Y / D| := abs_max_sub_max_le_abs _ _ _
    _ = |X - Y| / D := by rw [← sub_div, abs_div, abs_of_pos hD]

private theorem w646164 {a b c μ ν R l ρ η : ℝ} (ha : 0 < a) (hR : 0 < R) (hρ : R ≤ ρ) (w308160 : 0 ≤ l)
    (w633280 : l ≤ R) (hμν : μ ≤ ν) (hν : ν - μ ≤ 2 * η * μ) (w434817 : μ ≤ 3 * a) (hη : 0 ≤ η) :
    |(3 * a * (c + R * b / 2) + max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) * (R / 2 - l)) -
      (3 * a * (c + R * b / 2) + max 0 (6 * min (a * b) ν - 3 * a * b - 2 * ν) * (R / 2 - l))| /
      (3 * a * ρ) ≤ 10 * η := by
  have w401770 : 0 < ρ := lt_of_lt_of_le hR hρ
  set g₁ := max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) with hg₁
  set g₂ := max 0 (6 * min (a * b) ν - 3 * a * b - 2 * ν) with hg₂
  have hm1 : min (a * b) μ ≤ min (a * b) ν := min_le_min_left _ hμν
  have w304552 : min (a * b) ν ≤ min (a * b) μ + (ν - μ) := by
    rw [← min_add_add_right]
    exact min_le_min (by linarith) (by linarith)
  have hg : |g₁ - g₂| ≤ 8 * (ν - μ) := by
    rw [hg₁, hg₂, max_comm 0, max_comm 0]
    refine le_trans (abs_max_sub_max_le_abs _ _ _) ?_
    rw [abs_le]
    constructor <;> linarith
  have hl : |R / 2 - l| ≤ R / 2 := by
    rw [abs_le]
    constructor <;> linarith
  rw [div_le_iff₀ (by positivity)]
  have e : (3 * a * (c + R * b / 2) + g₁ * (R / 2 - l)) - (3 * a * (c + R * b / 2) + g₂ * (R / 2 - l)) =
      (g₁ - g₂) * (R / 2 - l) := by ring
  rw [e, abs_mul]
  have h1 : |g₁ - g₂| * |R / 2 - l| ≤ 8 * (ν - μ) * (R / 2) :=
    mul_le_mul hg hl (abs_nonneg _) (by linarith)
  have h2 : 8 * (ν - μ) * (R / 2) ≤ 8 * (2 * η * μ) * (R / 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h3 := mul_nonneg (mul_nonneg hη hR.le) (sub_nonneg.mpr w434817)
  have h4 := mul_le_mul_of_nonneg_left hρ (by positivity : (0 : ℝ) ≤ 24 * η * a)
  have h5 := mul_nonneg (mul_nonneg hη ha.le) w401770.le
  nlinarith

theorem w388407 (hN : v037641 h η β r k₀) {ω : w189047} (hω : ∀ j k, ω j k ≤ 1) (i : Fin (w021946 β r + 1)) (j : ℕ) {μ : ℝ}
    (hμ : μ ∈ w118222 (w841399 h)) (hμ' : μ ≤ 3 * w841399 h) :
    |(w186447 (w021946 β r) (w841399 h) (ω.w321324 h η) (w189047.w321324 (fun j k => (r : ℝ≥0) * ω j k) h η) i j μ : ℝ) /
        (3 * w841399 h * w288658 β r) - ((w982898 h η β r ω (fun j k => (r : ℝ≥0) * ω j k) i).w321324 h η j μ : ℝ)| ≤ 10 * η := by
  have hh := hN.h_pos
  have hη := hN.w890138
  have ha : 0 < w841399 h := by unfold w841399; positivity
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) (show (0.76 : ℝ) * w841399 h ≤ μ from hμ)
  obtain ⟨-, t2⟩ := w363501 hh hη hμ0
  have t1 := (w363501 hh hη hμ0).1
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.w879364
  have hR : (0 : ℝ) < w021946 β r := by
    have w264636 : (0 : ℝ) < 60 * (r : ℝ) / β := div_pos (by linarith) hN.w751549
    exact Nat.cast_pos.mpr (Nat.ceil_pos.mpr w264636)
  have hρ : (w021946 β r : ℝ) ≤ w288658 β r := by unfold w288658; push_cast; linarith
  have w911876 : ((i : ℕ) : ℝ) ≤ w021946 β r := by exact_mod_cast Nat.lt_succ_iff.mp i.2
  have w387727 : η ≤ 1 := by linarith [hN.w551512, hN.w496059]
  have w354342 : Real.exp η - 1 ≤ 2 * η := by
    have := Real.abs_exp_sub_one_le (x := η) (by rw [abs_of_pos hη]; exact w387727)
    rw [abs_of_pos hη] at this
    exact le_trans (le_abs_self _) this
  have hν : h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) - μ ≤ 2 * η * μ := by
    have e : h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) =
        h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η) * Real.exp η := by
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
    rw [e]
    have m1 := mul_le_mul_of_nonneg_right t1.le (Real.exp_pos η).le
    have w066881 := mul_le_mul_of_nonneg_left w354342 hμ0.le
    nlinarith
  simp only [w186447, Set.indicator_of_mem hμ, w189047.w321324, if_pos hμ0, w982898, w614566, w716089, w721260, w047857.w687699,
    Real.coe_toNNReal']
  exact le_trans (w790988 _ _ _ (mul_pos (mul_pos (by norm_num) ha) (lt_of_lt_of_le hR hρ)))
    (w646164 ha hR hρ (Nat.cast_nonneg _) w911876 t2 hν hμ' hη.le)

def w835683 (h η β : ℝ) (r : ℕ) (k₀ : ℤ) (i : ℕ) : w047857.w228079 (w021946 β r) := fun l j μ =>
  Real.toNNReal (3 * w841399 h * w288658 β r) * (w728383 h η β r k₀ (v599355.w929785 r η k₀ i) l).w321324 h η j μ +
    (if j < r then (w851890 h η k₀).indicator (fun _ => Real.toNNReal (30 * w841399 h * w288658 β r * η)) μ else 0)

theorem w886295 (hN : v037641 h η β r k₀) {p n : ℕ} [Fact p.Prime] {lo : ℝ} (hlo : 2 ≤ lo)
    (hp : 3 * w841399 h ≤ p * lo) (hrn : r ≤ n) (w888618 : lo ≤ h * Real.exp (k₀ * η))
    (w743437 : ∀ μ ∈ w851890 h η k₀, μ ∈ w357961.w560388.v383305 p) (i : ℕ) :
    ∃ L : w325693 p n, (L.a : ℝ) = w841399 h ∧ L.lo = lo ∧ L.w675108 = r ∧
      L.b = (w858668 h η β r k₀ (v599355.w929785 r η k₀ i)).w321324 h η ∧
      L.c = (w593578 h η β r k₀ (v599355.w929785 r η k₀ i)).w321324 h η ∧
      w129042 L (w851890 h η k₀) ∧ w047857.w192414 n (w835683 h η β r k₀ i) ∧
      (∀ l j μ, μ ∈ w118222 L.a → w186447 (w021946 β r) L.a L.b L.c l j μ ≤ w835683 h η β r k₀ i l j μ) ∧
      (∀ l j μ, μ ∉ w118222 L.a → w835683 h η β r k₀ i l j μ = w835683 h η β r k₀ i 0 j μ) ∧
      (∀ j μ, (L.c j μ : ℝ) ≤ 2 * r) ∧
      (∀ j μ, μ ∉ w118222 L.a → j < L.w675108 → L.c 0 μ ≠ 0 →
        3 * L.a * ((2 * r : ℝ) + w021946 β r / 2) + μ * w021946 β r / 2 ≤ w835683 h η β r k₀ i 0 j μ) := by
  obtain ⟨L, ha, w384177, hD, hb, hc, w800715, w009678⟩ := w350457.w441840 hN hlo hp hrn w888618 w743437 i
  refine ⟨L, ha, w384177, hD, hb, hc, w800715, w350457.w007155 hN hrn i, ?_, ?_, w009678, ?_⟩
  · intro l j μ hμ
    rw [ha] at hμ
    rw [ha, hb, hc]
    exact w350457.w612725 hN i l j hμ
  · intro l j μ hμ
    rw [ha] at hμ
    exact w350457.w912702 hN i l j hμ
  · intro j μ hμ hj hc0
    rw [ha] at hμ ⊢
    rw [hc] at hc0
    rw [hD] at hj
    exact w350457.w358968 hN i j hμ hj hc0

theorem w954423 (hN : v037641 h η β r k₀) {p n : ℕ} [Fact p.Prime] {lo : ℝ} (hlo : 2 ≤ lo)
    (hp : 3 * w841399 h ≤ p * lo) (hrn : r ≤ n) (w888618 : lo ≤ 6 / 5 * h)
    (w743437 : ∀ μ, 6 / 5 * h < μ → μ ≤ 8 / 5 * h → μ ∈ w357961.w560388.v383305 p) {ω : w189047}
    (hst : ∀ j k, (ω j k : ℝ) ≤ r * ((ω j k : ℝ) - ω (j + 1) k)) (hω : ∀ j k, ω j k ≤ 1)
    (hr : ∀ j k, r ≤ j → ω j k = 0) (hb : ∀ j k, ¬ v599355.w864605 η k → ω j k = 0) :
    ∃ L : w325693 p n, (L.a : ℝ) = w841399 h ∧ L.lo = lo ∧ L.w675108 = r ∧ L.b = ω.w321324 h η ∧
      L.c = w189047.w321324 (fun j k => (r : ℝ≥0) * ω j k) h η := by
  have hh := hN.h_pos
  have hη := hN.w890138
  have ha : 0 < w841399 h := by unfold w841399; positivity
  have w967578 : (0 : ℝ) < r := by exact_mod_cast hN.w879364
  have hanti : ∀ j k, ω (j + 1) k ≤ ω j k := by
    intro j k
    by_contra hc
    push_neg at hc
    have hc' : (ω j k : ℝ) < ω (j + 1) k := by exact_mod_cast hc
    have := mul_neg_of_pos_of_neg w967578 (sub_neg.mpr hc')
    linarith [hst j k, NNReal.coe_nonneg (ω j k)]
  have hsupp : ∀ P : w189047, (∀ j k, P j k ≠ 0 → ω j k ≠ 0) →
      ∀ j μ, P.w321324 h η j μ ≠ 0 → lo < μ ∧ μ ∈ w357961.w560388.v383305 p := by
    intro P hP j μ w713276
    unfold w189047.w321324 at w713276
    split_ifs at w713276 with hμ
    · obtain ⟨t1, t2⟩ := w363501 hh hη hμ
      have hib : v599355.w864605 η (⌈Real.log (μ / h) / η⌉ - 1) := by
        by_contra hnb
        exact hP _ _ w713276 (hb _ _ hnb)
      obtain ⟨hb1, hb2⟩ := hib
      have m1 := mul_le_mul_of_nonneg_left hb1 hh.le
      have w066881 := mul_le_mul_of_nonneg_left hb2 hh.le
      have e1 : 6 / 5 * h < μ := by linarith
      have e2 : μ ≤ 8 / 5 * h := by linarith
      exact ⟨lt_of_le_of_lt w888618 e1, w743437 μ e1 e2⟩
    · exact absurd rfl w713276
  have w702062 : (0 : ℝ≥0) < ⟨w841399 h, ha.le⟩ :=
    NNReal.coe_pos.mp (show (0 : ℝ) < ((⟨w841399 h, ha.le⟩ : ℝ≥0) : ℝ) from ha)
  refine ⟨w325693.mk ⟨w841399 h, ha.le⟩ lo r (ω.w321324 h η) (w189047.w321324 (fun j k => (r : ℝ≥0) * ω j k) h η)
      w702062 hlo hp hrn ?_ ?_ ?_ ?_ ?_ ?_, rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨w682465 _ _ _, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
    · unfold w189047.w321324
      split_ifs
      exacts [hω _ _, zero_le_one]
    · unfold w189047.w321324
      split_ifs
      exacts [hanti _ _, le_rfl]
    · funext μ
      unfold w189047.w321324
      split_ifs
      exacts [hr _ _ hj, rfl]
  · refine ⟨w682465 _ _ _, ⟨r, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
    · unfold w189047.w321324
      split_ifs
      exacts [mul_le_of_le_one_right (by positivity) (hω _ _), by positivity]
    · unfold w189047.w321324
      split_ifs
      exacts [mul_le_mul_of_nonneg_left (hanti _ _) (by positivity), le_rfl]
    · funext μ
      unfold w189047.w321324
      split_ifs
      · show (r : ℝ≥0) * ω j _ = 0
        rw [hr _ _ hj, mul_zero]
      · rfl
  · intro j μ
    unfold w189047.w321324
    split_ifs
    exacts [hω _ _, zero_le_one]
  · exact hsupp ω fun j k h => h
  · exact hsupp _ fun j k w713276 h0 => w713276 (by rw [h0, mul_zero])
  · intro j μ
    unfold w189047.w321324
    split_ifs
    · rw [← NNReal.coe_le_coe]
      push_cast
      linarith [hst j (⌈Real.log (μ / h) / η⌉ - 1)]
    · simp

end w920300.v468098
