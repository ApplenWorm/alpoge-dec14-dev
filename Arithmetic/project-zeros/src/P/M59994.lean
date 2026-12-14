module
public import P.M75473
public import P.M19487

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w350457

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.v468098 w920300.w651662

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

private theorem w733722 (P : w189047) {μ : ℝ} (hμ : 0 < μ) (j : ℕ) :
    P.w321324 h η j μ = P j (⌈Real.log (μ / h) / η⌉ - 1) := by
  unfold w189047.w321324; rw [ite_eq_left hμ]

private theorem w954268 (P : w189047) {μ : ℝ} (hμ : μ ≤ 0) (j : ℕ) : P.w321324 h η j μ = 0 := by
  unfold w189047.w321324; rw [ite_eq_right (not_lt.mpr hμ)]

private theorem w116225 (P : w189047) (B : ℝ≥0) (hB : ∀ j k, P j k ≤ B) (j : ℕ) (μ : ℝ) :
    P.w321324 h η j μ ≤ B := by
  unfold w189047.w321324; split_ifs
  · exact hB _ _
  · exact zero_le

private theorem w712080 (P : w189047) (m : ℕ) (B : ℝ≥0) (hB : ∀ j k, P j k ≤ B)
    (hanti : ∀ j k, P (j + 1) k ≤ P j k) (hz : ∀ j k, m ≤ j → P j k = 0) :
    w883580.w849085 m (P.w321324 h η) := by
  refine ⟨w682465 P h η, ⟨B, w116225 P B hB⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold w189047.w321324; split_ifs
    · exact hanti _ _
    · exact le_refl _
  · funext μ
    simp only [w189047.w321324, Pi.zero_apply, hz _ _ hj, ite_self]

private theorem w851893 (hh : 0 < h) (hη : 0 < η) {x y : ℝ} (hxy : x ≤ y) :
    h * Real.exp (x * η) ≤ h * Real.exp (y * η) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hxy hη.le)) hh.le

private theorem w118188 (hh : 0 < h) (hη : 0 < η) {μ : ℝ} {k : ℤ}
    (h1 : h * Real.exp (k * η) < μ) (h2 : μ ≤ h * Real.exp ((k + 1) * η)) :
    μ ∈ w851890 h η k₀ ↔ w492065 η k₀ k := by
  unfold w851890 w492065
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hA, hB⟩
    refine ⟨?_, ?_⟩
    · by_contra hk
      have hk' : (k : ℝ) + 1 ≤ k₀ := by exact_mod_cast (by omega : k + 1 ≤ k₀)
      linarith [w851893 hh hη hk']
    · by_contra hk
      have hk' : (w517947 η : ℝ) ≤ k := by exact_mod_cast (by omega : w517947 η ≤ k)
      linarith [w851893 hh hη hk']
  · rintro ⟨hA, hB⟩
    refine ⟨?_, ?_⟩
    · have : (k₀ : ℝ) ≤ k := by exact_mod_cast hA
      linarith [w851893 hh hη this]
    · have : (k : ℝ) + 1 ≤ w517947 η := by exact_mod_cast (by omega : k + 1 ≤ w517947 η)
      linarith [w851893 hh hη this]

private theorem w751303 (i j : ℕ) (k : ℤ) : v599355.w929785 r η k₀ i j k ≤ 1 := by
  unfold v599355.w929785 v599355.v407895
  have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
  split_ifs <;> first
      | exact le_refl _
      | exact zero_le
      | exact Real.toNNReal_le_one.mpr (by linarith)

private theorem w718112 (hr : 0 < r) (i : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    v599355.w929785 r η k₀ i j k = 0 := by
  unfold v599355.w929785 v599355.v407895
  have h0 : 1 - ((i : ℝ) + j) / r ≤ 0 := by
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    rw [sub_nonpos, le_div_iff₀ hr']
    have : (r : ℝ) ≤ j := by exact_mod_cast hj
    have : (0 : ℝ) ≤ i := by positivity
    linarith
  split_ifs <;> first
      | rfl
      | exact Real.toNNReal_eq_zero.mpr h0
      | (exfalso; omega)

private theorem w006331 (i j : ℕ) (k : ℤ) :
    v599355.w929785 r η k₀ i (j + 1) k ≤ v599355.w929785 r η k₀ i j k := by
  unfold v599355.w929785 v599355.v407895
  split_ifs <;> first
      | exact le_refl _
      | exact zero_le
      | (exfalso; omega)
      | exact Real.toNNReal_le_toNNReal (by push_cast; gcongr; linarith)

private theorem w313646 (hN : v037641 h η β r k₀) (i j : ℕ) {k : ℤ} (hk : v599355.w929785 r η k₀ i j k ≠ 0) :
    w492065 η k₀ k := by
  have hE : 0 < w517947 η := Int.ceil_pos.mpr (div_pos (Real.log_pos one_lt_two) hN.w890138)
  have := hN.w721048
  unfold v599355.w929785 at hk
  unfold w492065
  split_ifs at hk with h1 h2 <;> first
      | exact absurd rfl hk
      | exact ⟨by omega, h1.2⟩
      | exact ⟨h2.1, by omega⟩

private theorem w806078 (hN : v037641 h η β r k₀) {k : ℤ} (hk : w185362 h η β k) : 0 < k ∧ k < w517947 η := by
  obtain ⟨h1, h2⟩ := hk
  have hh := hN.h_pos
  have hη := hN.w890138
  have hβ := hN.w496059
  have w814361 := hN.w751549
  unfold w841399 at h1 h2
  unfold w716089 at h2
  have e1 : 0 < (k : ℝ) * η := by
    by_contra hc
    push Not at hc
    have := Real.exp_le_exp.mpr hc
    rw [Real.exp_zero] at this
    nlinarith [mul_le_mul_of_nonneg_left this hh.le]
  have e2 : Real.exp (((k : ℝ) + 1) * η) < 2 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_le_mul_of_nonneg_left hc hh.le]
  have w694113 : ((k : ℝ) + 1) * η < Real.log 2 := (Real.lt_log_iff_exp_lt two_pos).mpr e2
  have w033666 : (k : ℝ) + 1 < Real.log 2 / η := (lt_div_iff₀ hη).mpr w694113
  have w574061 : (k : ℝ) + 1 < (w517947 η : ℝ) := lt_of_lt_of_le w033666 (Int.le_ceil _)
  have w727708 : k + 1 < w517947 η := by exact_mod_cast w574061
  have w586233 : (0 : ℝ) < k := by
    by_contra hc
    push Not at hc
    nlinarith
  exact ⟨by exact_mod_cast w586233, by omega⟩

private theorem w498858 {r x y : ℝ} (hr : 1 ≤ r) (hx : x ≤ 1) (hy : r * y = r * x - 1) :
    max x 0 + r * max y 0 ≤ r * max x 0 := by
  rcases le_or_gt x 0 with h1 | h1 <;> rcases le_or_gt y 0 with h2 | h2
  · rw [max_eq_right h1, max_eq_right h2]; simp
  · nlinarith
  · rw [max_eq_left h1.le, max_eq_right h2]; nlinarith
  · rw [max_eq_left h1.le, max_eq_left h2.le]; nlinarith

private theorem w509273 (hr : 1 ≤ r) (i j : ℕ) (k : ℤ) :
    v599355.v407895 r i j k + (r : ℝ≥0) * v599355.v407895 r i (j + 1) k ≤ (r : ℝ≥0) * v599355.v407895 r i j k := by
  unfold v599355.v407895
  rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_natCast,
    Real.coe_toNNReal', Real.coe_toNNReal']
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
  refine w498858 hr1 (by linarith) ?_
  push_cast
  field_simp
  ring

private theorem w014500 (i j : ℕ) (k : ℤ) : w858668 h η β r k₀ (v599355.w929785 r η k₀ i) j k ≤ 1 := by
  unfold w858668
  split_ifs <;> first
      | exact w751303 i j k
      | exact le_refl _
      | exact zero_le

private theorem w381522 (i j : ℕ) (k : ℤ) :
    w593578 h η β r k₀ (v599355.w929785 r η k₀ i) j k ≤ 2 * (r : ℝ≥0) := by
  unfold w593578
  split_ifs
  · calc (r : ℝ≥0) * v599355.w929785 r η k₀ i j k ≤ r * 1 :=
        mul_le_mul_of_nonneg_left (w751303 i j k) zero_le
      _ ≤ 2 * r := by rw [mul_one]; exact le_mul_of_one_le_left (zero_le) one_le_two
  · exact_mod_cast Nat.sub_le (2 * r) j
  · exact zero_le
  · exact zero_le

private theorem w310888 (hr : 0 < r) (i : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    w858668 h η β r k₀ (v599355.w929785 r η k₀ i) j k = 0 := by
  unfold w858668
  split_ifs <;> first
      | rfl
      | exact w718112 hr i hj k
      | (exfalso; omega)

private theorem w168372 (hr : 0 < r) (i : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    w593578 h η β r k₀ (v599355.w929785 r η k₀ i) j k = 0 := by
  unfold w593578
  split_ifs <;> first
      | rfl
      | rw [w718112 hr i hj k, mul_zero]
      | (exfalso; omega)

private theorem w374083 (i j : ℕ) (k : ℤ) :
    w858668 h η β r k₀ (v599355.w929785 r η k₀ i) (j + 1) k ≤ w858668 h η β r k₀ (v599355.w929785 r η k₀ i) j k := by
  unfold w858668
  split_ifs <;> first
      | exact w006331 i j k
      | exact le_refl _
      | exact zero_le
      | (exfalso; omega)

private theorem w928758 (i j : ℕ) (k : ℤ) :
    w593578 h η β r k₀ (v599355.w929785 r η k₀ i) (j + 1) k ≤ w593578 h η β r k₀ (v599355.w929785 r η k₀ i) j k := by
  unfold w593578
  split_ifs <;> first
      | exact mul_le_mul_of_nonneg_left (w006331 i j k) zero_le
      | exact le_refl _
      | exact zero_le
      | (exfalso; omega)
      | exact_mod_cast (by omega : 2 * r - (j + 1) ≤ 2 * r - j)

private theorem w759432 (hN : v037641 h η β r k₀) (i j : ℕ) {k : ℤ}
    (hk : w858668 h η β r k₀ (v599355.w929785 r η k₀ i) j k ≠ 0) : w492065 η k₀ k := by
  unfold w858668 at hk
  split_ifs at hk <;> first
      | exact absurd rfl hk
      | exact w313646 hN i j hk
      | assumption

private theorem w084701 (hN : v037641 h η β r k₀) (i j : ℕ) {k : ℤ}
    (hk : w593578 h η β r k₀ (v599355.w929785 r η k₀ i) j k ≠ 0) : w492065 η k₀ k := by
  unfold w593578 at hk
  split_ifs at hk <;> first
      | exact absurd rfl hk
      | exact w313646 hN i j (right_ne_zero_of_mul hk)
      | assumption

private theorem w326931 (hN : v037641 h η β r k₀) (i j : ℕ) (k : ℤ) :
    w858668 h η β r k₀ (v599355.w929785 r η k₀ i) j k + w593578 h η β r k₀ (v599355.w929785 r η k₀ i) (j + 1) k ≤
      w593578 h η β r k₀ (v599355.w929785 r η k₀ i) j k := by
  unfold w858668 w593578
  by_cases hI : w185362 h η β k
  · simp only [ite_eq_left hI]
    obtain ⟨w532320, w578897⟩ := w806078 hN hI
    have e : ∀ m, v599355.w929785 r η k₀ i m k = v599355.v407895 r i m k := fun m => by
      unfold v599355.w929785; rw [ite_eq_left ⟨w532320.le, w578897⟩]
    simp only [e]
    exact w509273 hN.w879364 i j k
  · simp only [ite_eq_right hI]
    split_ifs <;> first
      | exact le_refl _
      | (exfalso; omega)
      | exact_mod_cast (by omega : 1 + (2 * r - (j + 1)) ≤ 2 * r - j)
      | (rw [add_zero]; exact_mod_cast (by omega : 1 ≤ 2 * r - j))
      | simp

private theorem w605426 (hN : v037641 h η β r k₀) {lo : ℝ} {p : ℕ}
    (w888618 : lo ≤ h * Real.exp (k₀ * η))
    (w743437 : ∀ μ ∈ w851890 h η k₀, μ ∈ w357961.w560388.v383305 p) (P : w189047)
    (hP : ∀ j k, P j k ≠ 0 → w492065 η k₀ k)
    (j : ℕ) (μ : ℝ) (w713276 : P.w321324 h η j μ ≠ 0) : lo < μ ∧ μ ∈ w357961.w560388.v383305 p := by
  have hμ : 0 < μ := by
    by_contra hc
    exact w713276 (w954268 P (not_lt.mp hc) j)
  rw [w733722 P hμ] at w713276
  obtain ⟨t1, t2⟩ := w363501 hN.h_pos hN.w890138 hμ
  have hw : μ ∈ w851890 h η k₀ := (w118188 hN.h_pos hN.w890138 t1 t2).mpr (hP _ _ w713276)
  have hw1 : h * Real.exp (k₀ * η) < μ := hw.1
  exact ⟨lt_of_le_of_lt w888618 hw1, w743437 μ hw⟩

theorem w441840 (hN : v037641 h η β r k₀) {p n : ℕ} [Fact p.Prime] {lo : ℝ} (hlo : 2 ≤ lo)
    (hp : 3 * w841399 h ≤ p * lo) (hrn : r ≤ n) (w888618 : lo ≤ h * Real.exp (k₀ * η))
    (w743437 : ∀ μ ∈ w851890 h η k₀, μ ∈ w357961.w560388.v383305 p) (i : ℕ) :
    ∃ L : w325693 p n, (L.a : ℝ) = w841399 h ∧ L.lo = lo ∧ L.w675108 = r ∧
      L.b = (w858668 h η β r k₀ (v599355.w929785 r η k₀ i)).w321324 h η ∧
      L.c = (w593578 h η β r k₀ (v599355.w929785 r η k₀ i)).w321324 h η ∧
      w129042 L (w851890 h η k₀) ∧ ∀ j μ, (L.c j μ : ℝ) ≤ 2 * r := by
  have hh := hN.h_pos
  have hη := hN.w890138
  have hr : 0 < r := hN.w879364
  have ha0 : 0 < w841399 h := by unfold w841399; positivity
  have hac : (((w841399 h).toNNReal : ℝ≥0) : ℝ) = w841399 h := Real.coe_toNNReal _ ha0.le
  refine ⟨{
      a := (w841399 h).toNNReal
      lo := lo
      w675108 := r
      b := (w858668 h η β r k₀ (v599355.w929785 r η k₀ i)).w321324 h η
      c := (w593578 h η β r k₀ (v599355.w929785 r η k₀ i)).w321324 h η
      a_pos := Real.toNNReal_pos.mpr ha0
      w322709 := hlo
      w500043 := by rw [hac]; exact hp
      w795644 := hrn
      w118035 := w712080 _ r 1 (w014500 i) (w374083 i) (fun j k hj => w310888 hr i hj k)
      w510227 := w712080 _ r (2 * (r : ℝ≥0)) (w381522 i) (w928758 i)
        (fun j k hj => w168372 hr i hj k)
      w478416 := w116225 _ 1 (w014500 i)
      w059639 := w605426 hN w888618 w743437 _ (w759432 hN i)
      w966450 := w605426 hN w888618 w743437 _ (w084701 hN i)
      w898692 := fun j μ => by
        unfold w189047.w321324
        split_ifs
        · exact w326931 hN i j _
        · simp }, hac, rfl, rfl, rfl, rfl, ⟨measurableSet_Ioc, ?_⟩, ?_⟩
  · intro j μ hμ
    dsimp only at hμ ⊢
    simp only [w118222, Set.mem_ofPred_eq, not_le, hac] at hμ
    unfold w841399 at hμ
    rcases le_or_gt μ 0 with hμ0 | hμ0
    · rw [w954268 _ hμ0]
      have w653346 : μ ∉ w851890 h η k₀ := fun hw => by
        have hw1 : h * Real.exp (k₀ * η) < μ := hw.1
        linarith [mul_pos hh (Real.exp_pos (k₀ * η))]
      rw [ite_eq_right fun hc => w653346 hc.2]
    · rw [w733722 _ hμ0]
      obtain ⟨t1, t2⟩ := w363501 hh hη hμ0
      have hnI : ¬ w185362 h η β (⌈Real.log (μ / h) / η⌉ - 1) := fun hI => by
        have hI1 := hI.1
        unfold w841399 at hI1
        nlinarith [hN.w496059]
      have hiff := w118188 (k₀ := k₀) hh hη t1 t2
      unfold w858668
      rw [ite_eq_right hnI]
      by_cases hW : w492065 η k₀ (⌈Real.log (μ / h) / η⌉ - 1)
      · rw [ite_eq_left hW]
        by_cases hj : j < r <;> simp [hj, hiff.mpr hW]
      · rw [ite_eq_right hW, ite_eq_right fun hc => hW (hiff.mp hc.2)]
  · intro j μ
    dsimp only
    exact_mod_cast w116225 _ (2 * (r : ℝ≥0)) (w381522 i) j μ

end w920300.v468098.w350457
