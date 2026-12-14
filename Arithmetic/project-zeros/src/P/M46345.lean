module

public import P.M03453
public import P.M09839

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w990366.w027765.w791053

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.v468098 w920300.v468098.w137839

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

private theorem w682465 (P : w189047) (h η : ℝ) (j : ℕ) : Measurable (P.w321324 h η j) := by
  unfold w189047.w321324
  refine Measurable.ite (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) ?_ measurable_const
  exact (measurable_of_countable fun z : ℤ => P j (z - 1)).comp
    (Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η))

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

private theorem w822109 (i l j : ℕ) (k : ℤ) : w137839.w495364 h η β r k₀ i l j k ≤ 1 := by
  unfold w137839.w495364
  refine div_le_one_of_le₀ ?_ zero_le
  calc ((w021946 β r - l : ℕ) : ℝ≥0) * w858668 h η β r k₀ (v599355.w929785 r η k₀ i) j k
        + w593578 h η β r k₀ (v599355.w929785 r η k₀ i) j k
      ≤ ((w021946 β r - l : ℕ) : ℝ≥0) * 1 + 2 * (r : ℝ≥0) :=
        add_le_add (mul_le_mul_of_nonneg_left (w014500 i j k) zero_le) (w381522 i j k)
    _ = ((w021946 β r - l : ℕ) : ℝ≥0) + 2 * r := by rw [mul_one]

private theorem w266303 (i l j : ℕ) (k : ℤ) :
    w137839.w495364 h η β r k₀ i l (j + 1) k ≤ w137839.w495364 h η β r k₀ i l j k := by
  unfold w137839.w495364
  refine div_le_div_of_nonneg_right ?_ zero_le
  exact add_le_add (mul_le_mul_of_nonneg_left (w374083 i j k) zero_le) (w928758 i j k)

private theorem w812568 (hr : 0 < r) (i l : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    w137839.w495364 h η β r k₀ i l j k = 0 := by
  unfold w137839.w495364
  rw [w310888 hr i hj k, w168372 hr i hj k, mul_zero, zero_add, zero_div]

theorem w810858 {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : v037641 h η β r k₀) {n : ℕ} (hrn : r ≤ n) (i l : ℕ) :
    w883580.w849085 n (w763547 h η β r k₀ i l) := by
  have hr : 0 < r := hN.w879364
  exact w712080 _ n 1 (w822109 i l) (w266303 i l)
    (fun j k hj => w812568 hr i l (le_trans hrn hj) k)

theorem w582004 {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : v037641 h η β r k₀) (i l m : ℕ) (μ : ℝ) :
    w763547 h η β r k₀ i l m μ ≤ 1 := by
  exact w116225 _ 1 (w822109 i l) m μ

end w920300.v468098.w990366.w027765.w791053
