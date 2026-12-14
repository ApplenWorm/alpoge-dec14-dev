module
public import P.M49854

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

theorem w374184 (hN : v037641 h η β r k₀) {ω : w189047} (hω : ω.v364617 r k₀ (w517947 η)) {l : ℕ} (hl : l ≤ w021946 β r) :
    (w809602 h η β r ω l).v364617 r k₀ (w517947 η) := by
  have hh := hN.h_pos
  have hr := hN.w879364
  have hz : ∀ j k, ω j k = 0 → w809602 h η β r ω l j k = 0 := fun j k h0 => by
    rw [w597998.w203512, h0]
    exact w597998.w844405 hh l k
  refine ⟨fun k j₁ j₂ hj => ?_, fun j k => ?_, fun j k hj => hz j k (hω.2.2.1 j k hj),
    fun j k w713276 => hω.2.2.2 j k fun h0 => w713276 (hz j k h0)⟩
  · simp only [w597998.w203512]
    exact w597998.w609972 hh hr hl _ (hω.1 k hj)
  · rw [w597998.w203512]
    exact w597998.w933711 hh hr l _ (hω.2.1 j k)

theorem w425524 (hN : v037641 h η β r k₀) (i : ℕ) {l : ℕ} (hl : l ≤ w021946 β r) :
    (w728383 h η β r k₀ (v599355.w929785 r η k₀ i) l).v364617 r k₀ (w517947 η) := by
  have hh := hN.h_pos
  have hr := hN.w879364
  have hω := w597998.w872220 hN i
  refine ⟨fun k j₁ j₂ hj => ?_, fun j k => ?_, fun j k hj => ?_, fun j k w713276 => ?_⟩
  · simp only [w728383]
    by_cases h1 : w185362 h η β k
    · simp only [ite_eq_left h1, w597998.w379133]
      exact w597998.w609972 hh hr hl _ (hω.1 k hj)
    · by_cases h2 : w492065 η k₀ k
      · simp only [ite_eq_right h1, ite_eq_left h2]
        by_cases h3 : j₂ < r
        · simp only [ite_eq_left h3, ite_eq_left (lt_of_le_of_lt hj h3), le_refl]
        · simp only [ite_eq_right h3, zero_le]
      · simp only [ite_eq_right h1, ite_eq_right h2, le_refl]
  · simp only [w728383]
    by_cases h1 : w185362 h η β k
    · simp only [ite_eq_left h1, w597998.w379133]
      exact w597998.w933711 hh hr l _ (hω.2.1 j k)
    · by_cases h2 : w492065 η k₀ k
      · simp only [ite_eq_right h1, ite_eq_left h2]
        split_ifs
        · exact w597998.w687126 hN
        · exact zero_le_one
      · simp only [ite_eq_right h1, ite_eq_right h2, zero_le_one]
  · simp only [w728383]
    by_cases h1 : w185362 h η β k
    · simp only [ite_eq_left h1, w597998.w379133, hω.2.2.1 j k hj]
      exact w597998.w844405 hh l k
    · have hj' : ¬j < r := by omega
      simp only [ite_eq_right h1, ite_eq_right hj', ite_self]
  · simp only [w728383] at w713276
    by_cases h1 : w185362 h η β k
    · simp only [ite_eq_left h1, w597998.w379133] at w713276
      refine hω.2.2.2 j k fun h0 => w713276 ?_
      rw [h0]
      exact w597998.w844405 hh l k
    · by_cases h2 : w492065 η k₀ k
      · exact h2
      · simp only [ite_eq_right h1, ite_eq_right h2] at w713276
        exact absurd rfl w713276

theorem w135500 (hN : v037641 h η β r k₀) (i : ℕ) {l : ℕ} (hl : l ≤ w021946 β r) :
    (w137839 h η β r k₀ (v599355.w929785 r η k₀ i) l).v364617 r k₀ (w517947 η) := by
  have hω := w597998.w872220 hN i
  have hρ : (0 : ℝ≥0) < w288658 β r := by
    have := hN.w879364
    have h0 : 0 < w288658 β r := by unfold w288658; omega
    exact_mod_cast h0
  refine ⟨fun k j₁ j₂ hj => ?_, fun j k => ?_, fun j k hj => ?_, fun j k w713276 => ?_⟩
  · have hw := hω.1 k hj
    simp only [w137839, w858668, w593578]
    by_cases h1 : w185362 h η β k
    · simp only [ite_eq_left h1]
      gcongr
    · by_cases h2 : w492065 η k₀ k
      · simp only [ite_eq_right h1, ite_eq_left h2]
        by_cases h3 : j₂ < r
        · simp only [ite_eq_left h3, ite_eq_left (lt_of_le_of_lt hj h3), mul_one]
          gcongr
        · simp only [ite_eq_right h3, mul_zero, add_zero, zero_div, zero_le]
      · simp only [ite_eq_right h1, ite_eq_right h2, mul_zero, add_zero, zero_div, le_refl]
  · simp only [w137839, w858668, w593578]
    rw [div_le_one hρ]
    by_cases h1 : w185362 h η β k
    · simp only [ite_eq_left h1]
      have hw := hω.2.1 j k
      calc _ ≤ ((w021946 β r - l : ℕ) : ℝ≥0) + r :=
            add_le_add (mul_le_of_le_one_right zero_le hw) (mul_le_of_le_one_right zero_le hw)
        _ ≤ w288658 β r := by exact_mod_cast (by unfold w288658; omega : w021946 β r - l + r ≤ w288658 β r)
    · by_cases h2 : w492065 η k₀ k
      · simp only [ite_eq_right h1, ite_eq_left h2]
        by_cases h3 : j < r
        · simp only [ite_eq_left h3, mul_one]
          exact_mod_cast (by unfold w288658; omega : w021946 β r - l + (2 * r - j) ≤ w288658 β r)
        · simp only [ite_eq_right h3, mul_zero, add_zero, zero_le]
      · simp only [ite_eq_right h1, ite_eq_right h2, mul_zero, add_zero, zero_le]
  · simp only [w137839, w858668, w593578]
    by_cases h1 : w185362 h η β k
    · simp only [ite_eq_left h1, hω.2.2.1 j k hj, mul_zero, add_zero, zero_div]
    · have hj' : ¬j < r := by omega
      simp only [ite_eq_right h1, ite_eq_right hj', ite_self, mul_zero, add_zero, zero_div]
  · by_contra hc
    apply w713276
    have hz : v599355.w929785 r η k₀ i j k = 0 := by
      by_contra h0
      exact hc (hω.2.2.2 j k h0)
    have hW : ¬w492065 η k₀ k := hc
    simp only [w137839, w858668, w593578, hz, ite_eq_right hW, mul_zero, add_zero, zero_div, ite_self]

theorem w489885 (hN : v037641 h η β r k₀) {l : ℕ} (hl : l ≤ w021946 β r) : (w719490 h η β r l).v364617 r k₀ (w517947 η) := by
  have hh := hN.h_pos
  have hr := hN.w879364
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 (by omega)
  have hθ := w597998.w983996 hN
  refine ⟨fun k ν₁ ν₂ hν => ?_, fun ν k => ?_, fun ν k hν => ?_, fun ν k w713276 => ?_⟩
  · simp only [w719490]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have hc : (ν₁ : ℝ) ≤ ν₂ := by exact_mod_cast hν
      have hb : max 0 (1 - (ν₂ : ℝ) / r) ≤ max 0 (1 - (ν₁ : ℝ) / r) := max_le_max le_rfl (by gcongr)
      linarith [w597998.w846007 hh hr hl (w716089 h η k) hb]
    · exact le_rfl
  · simp only [w719490]
    split_ifs
    · have hb1 : max 0 (1 - (ν : ℝ) / r) ≤ 1 :=
        max_le zero_le_one (by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) ν) hr0.le])
      calc _ ≤ Real.toNNReal 1 := Real.toNNReal_le_toNNReal
            (by linarith [w597998.w805074 (β := β) hh hr l (w716089 h η k) (le_max_left 0 _) hb1])
        _ = 1 := Real.toNNReal_one
    · exact zero_le_one
  · simp only [w719490]
    split_ifs
    · have hb : max 0 (1 - (ν : ℝ) / r) = 0 :=
        max_eq_left (by rw [sub_nonpos, one_le_div hr0]; exact_mod_cast hν)
      rw [hb, mul_zero, w597998.w994532 l (w597998.w967887 hh k), Real.toNNReal_eq_zero]
      linarith
    · rfl
  · simp only [w719490] at w713276
    split_ifs at w713276 with hk
    · obtain ⟨⟨h0, h1⟩, -⟩ := w597998.w849958 hN hk
      exact ⟨le_trans hN.w721048 h0, h1⟩
    · exact absurd rfl w713276

theorem w260995 (hN : v037641 h η β r k₀) (ω : w189047) (j : ℕ) (k : ℤ) :
    ∑ l : Fin (w021946 β r + 1), (w809602 h η β r ω l j k : ℝ) = ∑ l : Fin (w021946 β r + 1), (w398373 β r l : ℝ) * ω j k := by
  have hh := hN.h_pos
  have hr := hN.w879364
  have w826719 : ∀ l : Fin (w021946 β r + 1), (l : ℕ) ≤ w021946 β r := fun l => by have := l.2; omega
  have e1 : ∀ l : Fin (w021946 β r + 1),
      (w809602 h η β r ω l j k : ℝ) = w614566 h β r (ω j k) (r * ω j k) l (w716089 h η k) := fun l => by
    rw [w597998.w203512, Real.coe_toNNReal _ (w597998.w461353 hh hr (w826719 l) _ (NNReal.coe_nonneg _))]
  have e2 : ∀ l : Fin (w021946 β r + 1),
      ((w398373 β r l : ℝ≥0) : ℝ) * ω j k = ((w021946 β r : ℝ) - (l : ℕ) + r) / w288658 β r * ω j k := fun l => by
    have hc : ((w021946 β r - (l : ℕ) + r : ℕ) : ℝ) = (w021946 β r : ℝ) - (l : ℕ) + r := by
      rw [Nat.cast_add, Nat.cast_sub (w826719 l)]
    rw [w398373, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast, hc]
  rw [Finset.sum_congr rfl fun l _ => e1 l, Finset.sum_congr rfl fun l _ => e2 l]
  exact w597998.w630498 hh hr _ _

theorem w410333 (hN : v037641 h η β r k₀) {ω : w189047} (hω : ∀ j k, ω j k ≤ 1) {i : ℕ}
    (heq : ∀ j k, v599355.w314079 η β k → ω j k = v599355.v407895 r i j k) {l : ℕ} (hl : l ≤ w021946 β r) (j : ℕ) (k : ℤ) :
    Real.toNNReal ((w809602 h η β r ω l j k : ℝ) - w536569 β r) = w719490 h η β r l (i + j) k ∧
      Real.toNNReal ((w728383 h η β r k₀ (v599355.w929785 r η k₀ i) l j k : ℝ) - w536569 β r) = w719490 h η β r l (i + j) k := by
  have hh := hN.h_pos
  have hr := hN.w879364
  have hθ := w597998.w983996 hN
  by_cases hk : w185362 h η β k
  · obtain ⟨⟨h0, h1⟩, w054873⟩ := w597998.w849958 hN hk
    have hom : ((v599355.v407895 r i j k : ℝ≥0) : ℝ) = max 0 (1 - ((i + j : ℕ) : ℝ) / r) := by
      simp only [v599355.v407895, Real.coe_toNNReal']
      push_cast
      exact max_comm _ _
    have w099773 : v599355.w929785 r η k₀ i j k = v599355.v407895 r i j k := by
      simp only [v599355.w929785]
      exact ite_eq_left (show 0 ≤ k ∧ k < ⌈Real.log 2 / η⌉ from ⟨h0, h1⟩)
    constructor
    · rw [w597998.w203512, Real.coe_toNNReal _ (w597998.w461353 hh hr hl _ (NNReal.coe_nonneg _)),
        heq j k w054873, hom]
      simp only [w719490, ite_eq_left hk]
    · simp only [w728383, ite_eq_left hk, w597998.w379133]
      rw [Real.coe_toNNReal _ (w597998.w461353 hh hr hl _ (NNReal.coe_nonneg _)), w099773, hom]
      simp only [w719490, ite_eq_left hk]
  · have hPc : w719490 h η β r l (i + j) k = 0 := by simp only [w719490, ite_eq_right hk]
    rw [hPc]
    constructor
    · rw [Real.toNNReal_eq_zero, sub_nonpos, w597998.w203512,
        Real.coe_toNNReal _ (w597998.w461353          hh hr hl _ (NNReal.coe_nonneg _))]
      exact w597998.w948354 hN hk (NNReal.coe_nonneg  _) (by exact_mod_cast hω j k)
    · rw [Real.toNNReal_eq_zero, sub_nonpos]
      simp only [w728383, ite_eq_right hk]
      split_ifs
      · rw [Real.coe_toNNReal']
        exact max_le (w597998.w852746                 hN) hθ
      · simpa using hθ
      · simpa using hθ

theorem w696133 (hN : v037641 h η β r k₀) {l ν : ℕ} {k : ℤ} (hν : (ν : ℝ) ≤ β * r / 20)
    (hl : (l : ℝ) ≤ β * w021946 β r / 20) (hk : w841399 h * (1 - β / 20) ≤ h * Real.exp (k * η))
    (hk' : w716089 h η k ≤ w841399 h * (1 + β / 20)) : β / 70 ≤ (w719490 h η β r l ν k : ℝ) := by
  have hh := hN.h_pos; have hr := hN.w879364; have hβ := hN.w751549; have hβ' := hN.w496059
  have hη := hN.w890138
  have ha := w597998.w787894 hh
  have hρ := w597998.w358467 (β := β) hr
  have hD : 0 < 3 * w841399 h * (w288658 β r : ℝ) := mul_pos (mul_pos (by norm_num) ha) hρ
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 (by omega)
  have w221876 : (0 : ℝ) ≤ w021946 β r := Nat.cast_nonneg _
  have w308160 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have w754444 : w185362 h η β k :=
    ⟨le_trans (mul_le_mul_of_nonneg_left (by linarith) ha.le) hk,
      le_trans hk' (mul_le_mul_of_nonneg_left (by linarith) ha.le)⟩
  have w031484 : w841399 h * (1 - β / 20) ≤ w716089 h η k :=
    le_trans hk (by unfold w716089; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hh.le)
  have w935400 : (ν : ℝ) / r ≤ β / 20 := by rw [div_le_iff₀ hr0]; linarith
  have hb1 : max 0 (1 - (ν : ℝ) / r) ≤ 1 :=
    max_le zero_le_one (by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) ν) hr0.le])
  have w647979 : 1 - β / 20 ≤ max 0 (1 - (ν : ℝ) / r) := le_max_of_le_right (by linarith)
  have w961299 : w536569 β r * (3 * w841399 h * w288658 β r) = (2 - β / 2) * w021946 β r * w841399 h := by
    unfold w536569
    rw [div_mul_eq_mul_div, div_eq_iff (ne_of_gt (by linarith))]
    ring
  simp only [w719490, ite_eq_left w754444, Real.coe_toNNReal']
  refine le_trans ?_ (le_max_left _ _)
  rw [le_sub_iff_add_le]
  unfold w614566
  rw [le_div_iff₀ hD]
  generalize max 0 (1 - (ν : ℝ) / r) = b at hb1 w647979 ⊢
  have w812807 : w841399 h * (1 - β / 20) ≤ w841399 h * b := mul_le_mul_of_nonneg_left w647979 ha.le
  have w388925 : w841399 h * b ≤ w841399 h := mul_le_of_le_one_right ha.le hb1
  have w645343 := mul_pos ha hβ
  have w352372 : w841399 h * (1 - β / 4) ≤
      max 0 (6 * min (w841399 h * b) (w716089 h η k) - 3 * w841399 h * b - 2 * w716089 h η k) := by
    refine le_trans ?_ (le_max_right _ _)
    rcases le_total (w841399 h * b) (w716089 h η k) with hm | hm
    · rw [min_eq_left hm]; linarith
    · rw [min_eq_right hm]; linarith
  generalize max 0 (6 * min (w841399 h * b) (w716089 h η k) - 3 * w841399 h * b - 2 * w716089 h η k) = T at w352372 ⊢
  have hs : 0 ≤ (w021946 β r : ℝ) / 2 - l := by nlinarith [mul_le_mul_of_nonneg_right hβ' w221876]
  have e1 : w841399 h * (1 - β / 4) * ((w021946 β r : ℝ) / 2 - l) ≤ T * ((w021946 β r : ℝ) / 2 - l) :=
    mul_le_mul_of_nonneg_right w352372 hs
  have e2 : 0 ≤ w841399 h * w021946 β r * (b - (1 - β / 20)) := mul_nonneg (mul_nonneg ha.le w221876) (by linarith)
  have w694113 : 0 ≤ w841399 h * r * (b - (1 - β / 20)) := mul_nonneg (mul_nonneg ha.le hr0.le) (by linarith)
  have w033666 : w841399 h * l ≤ w841399 h * (β * w021946 β r / 20) := mul_le_mul_of_nonneg_left hl ha.le
  have w574061 : 0 ≤ w841399 h * β * l := mul_nonneg (mul_nonneg ha.le hβ.le) w308160
  have w727708 : w841399 h * r * β ≤ w841399 h * r * (1 / 20) := mul_le_mul_of_nonneg_left hβ' (mul_nonneg ha.le hr0.le)
  have w586233 : 0 ≤ w841399 h * β * w021946 β r := mul_nonneg (mul_nonneg ha.le hβ.le) w221876
  have w734877 : 0 ≤ w841399 h * r := mul_nonneg ha.le hr0.le
  have w194284 : (w288658 β r : ℝ) = w021946 β r + 2 * r := by unfold w288658; push_cast; ring
  rw [w194284] at w961299 ⊢
  linarith

theorem w534470 (hN : v037641 h η β r k₀) (i : ℕ) (l : Fin (w021946 β r + 1)) (j : ℕ) (k : ℤ) :
    w398373 β r l * v599355.w929785 r η k₀ i j k ≤ w137839 h η β r k₀ (v599355.w929785 r η k₀ i) l j k := by
  have hω := w597998.w872220 hN i
  rw [w398373, div_mul_eq_mul_div]
  simp only [w137839, w858668, w593578]
  refine div_le_div_of_nonneg_right ?_ zero_le
  by_cases h1 : w185362 h η β k
  · simp only [ite_eq_left h1, Nat.cast_add, add_mul, le_refl]
  · by_cases h2 : w492065 η k₀ k
    · simp only [ite_eq_right h1, ite_eq_left h2]
      by_cases hj : j < r
      · simp only [ite_eq_left hj, mul_one]
        calc ((w021946 β r - (l : ℕ) + r : ℕ) : ℝ≥0) * v599355.w929785 r η k₀ i j k ≤ ((w021946 β r - (l : ℕ) + r : ℕ) : ℝ≥0) :=
              mul_le_of_le_one_right zero_le (hω.2.1 j k)
          _ ≤ _ := by
              rw [← Nat.cast_add]
              exact_mod_cast (by omega : w021946 β r - (l : ℕ) + r ≤ w021946 β r - (l : ℕ) + (2 * r - j))
      · simp only [ite_eq_right hj, hω.2.2.1 j k (by omega), mul_zero, add_zero, le_refl]
    · have hz : v599355.w929785 r η k₀ i j k = 0 := by
        by_contra h0
        exact h2 (hω.2.2.2 j k h0)
      simp only [ite_eq_right h1, ite_eq_right h2, hz, mul_zero, add_zero, le_refl]

end w920300.v468098

