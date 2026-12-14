module
public import P.M22951
import P.M19705

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module w387988.w445438

section w569116

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
private theorem w915331 (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    w420111 W - 1728 = W.c₆ ^ 2 / W.Δ := by
  rw [w420111, eq_div_iff hΔ, sub_mul, div_mul_cancel₀ _ hΔ]
  linear_combination -W.c_relation

private theorem w330486 {p : ℕ} (h5 : 5 ≤ p) :
    log 6 ≤ 2 * log p ∧ log 1728 ≤ 5 * log p ∧ log 2 ≤ log p ∧ 0 ≤ log p := by
  have hp : (5 : ℝ) ≤ p := by exact_mod_cast h5
  have hp0 : (0 : ℝ) < p := by linarith
  refine ⟨?_, ?_, ?_, Real.log_nonneg (by linarith)⟩
  · have h := Real.log_le_log (by norm_num) (show (6 : ℝ) ≤ (p : ℝ) ^ 2 by nlinarith)
    rw [Real.log_pow] at h; push_cast at h; exact h
  · have w095809 : (5 : ℝ) ^ 5 ≤ (p : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hp 5
    have h := Real.log_le_log (by norm_num) (show (1728 : ℝ) ≤ (p : ℝ) ^ 5 by linarith)
    rw [Real.log_pow] at h; push_cast at h; exact h
  · exact Real.log_le_log (by norm_num) (by linarith)

private theorem w001821 (W : WeierstrassCurve F) (p : ℕ) (hΔ : W.Δ ≠ 0) (w148024 : W.c₄ ≠ 0)
    (w833170 : W.c₆ ≠ 0) (hp : p.Prime) (h5 : 5 ≤ p) :
    w647290 (w420111 W / 1728) ≤ 5 / 6 * ht (w420111 W) + w280357 (w420111 W) + w299201 W p 2 +
      w299201 W p 3 + 20 * log p := by
  classical
  have hj : w420111 W ≠ 0 := div_ne_zero (pow_ne_zero 3 w148024) hΔ
  have hj1 : w420111 W - 1728 ≠ 0 := by
    rw [w915331 W hΔ]; exact div_ne_zero (pow_ne_zero 2 w833170) hΔ
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have w258551 : (6 * p : F) ≠ 0 := mul_ne_zero (by norm_num) hp0
  have hx : w420111 W / 1728 ≠ 0 := div_ne_zero hj h1728
  have w539525 : w420111 W / 1728 - 1 = (w420111 W - 1728) / 1728 := by field_simp
  have hx1 : w420111 W / 1728 - 1 ≠ 0 := by rw [w539525]; exact div_ne_zero hj1 h1728
  set T := w241348 (w420111 W) ∪ w241348 (w420111 W - 1728) ∪ w241348 (6 * p : F) ∪
    w241348 W.Δ ∪ w241348 (1728 : F) with hT
  have w510844 : ∀ v, (w698702 v (w420111 W) ≠ 0 ∨ w698702 v (w420111 W - 1728) ≠ 0 ∨
      w698702 v (6 * p : F) ≠ 0 ∨ w698702 v W.Δ ≠ 0 ∨ w698702 v (1728 : F) ≠ 0) → v ∈ T := by
    intro v h
    simp only [hT, Finset.mem_union, w172054 hj, w172054 hj1,
      w172054 w258551, w172054 hΔ, w172054 h1728, ne_eq,
      v491841 v hj, v491841 v hj1, v491841 v w258551,
      v491841 v hΔ, v491841 v h1728]
    tauto
  have w476852 : ∀ v, w698702 v (w420111 W) = 3 * w698702 v W.c₄ - w698702 v W.Δ := fun v => by
    rw [w420111, w028879 v (pow_ne_zero 3 w148024) hΔ, w978745 v w148024]; push_cast; ring
  have w132365 : ∀ v, w698702 v (w420111 W - 1728) = 2 * w698702 v W.c₆ - w698702 v W.Δ := fun v => by
    rw [w915331 W hΔ, w028879 v (pow_ne_zero 2 w833170) hΔ, w978745 v w833170]; push_cast; ring
  set l : HeightOneSpectrum (𝓞 F) → ℝ := fun v => log (Ideal.absNorm v.asIdeal : ℝ) with hl
  have w308160 : ∀ v, 0 ≤ l v := fun v => (w841836 v).le
  have key : ∀ v ∈ T,
      (if v.valuation F (w420111 W / 1728) ≠ 1 ∨ v.valuation F (w420111 W / 1728 - 1) ≠ 1
        then l v else 0) ≤
      (if v.valuation F (6 * p : F) ≠ 1 then l v else 0) +
      (if 1 < v.valuation F (w420111 W) then l v else 0) +
      (if v.valuation F (6 * p : F) = 1 ∧ 0 ≤ w698702 v (w420111 W) ∧ ¬ ((2 : ℕ) : ℤ) ∣ w698702 v W.Δ
        then l v else 0) +
      (if v.valuation F (6 * p : F) = 1 ∧ 0 ≤ w698702 v (w420111 W) ∧ ¬ ((3 : ℕ) : ℤ) ∣ w698702 v W.Δ
        then l v else 0) +
      (1 / 3 * (max 0 (w698702 v (w420111 W) : ℝ) * l v) +
        1 / 2 * (max 0 (w698702 v (w420111 W - 1728) : ℝ) * l v)) := by
    intro v _
    have hl := w308160 v
    have w760360 : 0 ≤ 1 / 3 * (max 0 (w698702 v (w420111 W) : ℝ) * l v) +
        1 / 2 * (max 0 (w698702 v (w420111 W - 1728) : ℝ) * l v) := by positivity
    have fin : v.valuation F (w420111 W / 1728) ≠ 1 ∨ v.valuation F (w420111 W / 1728 - 1) ≠ 1 →
        ¬ v.valuation F (6 * p : F) ≠ 1 → ¬ 1 < v.valuation F (w420111 W) →
        ¬ (v.valuation F (6 * p : F) = 1 ∧ 0 ≤ w698702 v (w420111 W) ∧ ¬ ((2 : ℕ) : ℤ) ∣ w698702 v W.Δ) →
        ¬ (v.valuation F (6 * p : F) = 1 ∧ 0 ≤ w698702 v (w420111 W) ∧ ¬ ((3 : ℕ) : ℤ) ∣ w698702 v W.Δ) →
        l v ≤ 1 / 3 * (max 0 (w698702 v (w420111 W) : ℝ) * l v) +
          1 / 2 * (max 0 (w698702 v (w420111 W - 1728) : ℝ) * l v) := by
      intro hN hA hB w221389 w234689
      have hA' : v.valuation F (6 * p : F) = 1 := not_not.mp hA
      have w813125 : 0 ≤ w698702 v (w420111 W) := by
        rw [← v559863 v hj]; exact not_lt.mp hB
      have w633129 : ((2 : ℕ) : ℤ) ∣ w698702 v W.Δ := by by_contra h; exact w221389 ⟨hA', w813125, h⟩
      have w932776 : ((3 : ℕ) : ℤ) ∣ w698702 v W.Δ := by by_contra h; exact w234689 ⟨hA', w813125, h⟩
      have w939991 := (v491841 v w258551).mp hA'
      obtain ⟨w322000, -⟩ := w264418 v hp.ne_zero w939991
      have hs := w655787 v hj h1728 hj1
      rw [w322000] at hs
      have hN' : w698702 v (w420111 W) ≠ 0 ∨ w698702 v (w420111 W - 1728) ≠ 0 := by
        rw [ne_eq, v491841 v hx, w028879 v hj h1728, w322000, ne_eq,
          v491841 v hx1, w539525, w028879 v hj1 h1728, w322000] at hN
        omega
      have w911673 : (6 : ℤ) ≤ 2 * w698702 v (w420111 W) + 3 * w698702 v (w420111 W - 1728) := by
        have := w476852 v; have := w132365 v
        push_cast at w633129 w932776
        omega
      have w428180 : (6 : ℝ) ≤ 2 * max 0 (w698702 v (w420111 W) : ℝ) +
          3 * max 0 (w698702 v (w420111 W - 1728) : ℝ) := by
        have m1 : (w698702 v (w420111 W) : ℝ) ≤ max 0 (w698702 v (w420111 W) : ℝ) := le_max_right _ _
        have w066881 : (w698702 v (w420111 W - 1728) : ℝ) ≤ max 0 (w698702 v (w420111 W - 1728) : ℝ) :=
          le_max_right _ _
        have : (6 : ℝ) ≤ 2 * (w698702 v (w420111 W) : ℝ) + 3 * (w698702 v (w420111 W - 1728) : ℝ) := by
          exact_mod_cast w911673
        linarith
      nlinarith [mul_le_mul_of_nonneg_right w428180 hl]
    split_ifs <;> first
      | linarith
      | linarith [fin (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption)]
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have w114542 : w647290 (w420111 W / 1728) * finrank ℚ F = ∑ v ∈ T,
      (if v.valuation F (w420111 W / 1728) ≠ 1 ∨ v.valuation F (w420111 W / 1728 - 1) ≠ 1
        then l v else 0) := by
    rw [w647290, div_mul_cancel₀ _ hd.ne']
    refine w964889 _ T fun v h => w510844 v ?_
    rw [ne_eq, v491841 v hx, w028879 v hj h1728, ne_eq,
      v491841 v hx1, w539525, w028879 v hj1 h1728] at h
    omega
  have w785456 : w280357 (w420111 W) * finrank ℚ F =
      ∑ v ∈ T, (if 1 < v.valuation F (w420111 W) then l v else 0) := by
    rw [w280357, div_mul_cancel₀ _ hd.ne']
    refine w964889 _ T fun v h => w510844 v (Or.inl ?_)
    rw [w635048 v hj] at h; omega
  have w392112 : ∀ e : ℕ, 0 < e → w299201 W p e * finrank ℚ F = ∑ v ∈ T,
      (if v.valuation F (6 * p : F) = 1 ∧ 0 ≤ w698702 v (w420111 W) ∧ ¬ (e : ℤ) ∣ w698702 v W.Δ
        then l v else 0) := by
    intro e _
    rw [w299201, div_mul_cancel₀ _ hd.ne']
    refine w964889 _ T fun v h => w510844 v (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
    rintro h0; exact h.2.2 (h0 ▸ dvd_zero _)
  have w975141 : ∑ v ∈ T, (if v.valuation F (6 * p : F) ≠ 1 then l v else 0) ≤
      finrank ℚ F * log (6 * p) := by
    have hz := w259763 w258551 T fun v h => w510844 v (Or.inr (Or.inr (Or.inl
      (by rwa [ne_eq, v491841 v w258551] at h))))
    have w272993 : ht (6 * p : F) = log (6 * p) := by
      have := w644862 (K := F) (6 * p) (by positivity)
      push_cast at this; exact this
    rw [w272993] at hz
    refine le_trans (Finset.sum_le_sum fun v _ => ?_) hz
    split_ifs with h
    · rw [ne_eq, v491841 v w258551] at h
      have := w092171 v (K := F) (n := 6 * p) (by positivity)
      push_cast at this
      have h1 : (1 : ℝ) ≤ max 0 (w698702 v (6 * p : F) : ℝ) :=
        le_max_of_le_right (by exact_mod_cast (by omega : (1 : ℤ) ≤ w698702 v (6 * p : F)))
      have := w308160 v; nlinarith
    · have := w308160 v; positivity
  have w527557 := w259763 hj T fun v h => w510844 v (Or.inl
    (by rwa [ne_eq, v491841 v hj] at h))
  have w923654 := w259763 hj1 T fun v h => w510844 v (Or.inr (Or.inl
    (by rwa [ne_eq, v491841 v hj1] at h)))
  have hsub := w727055 (w420111 W) (1728 : F)
  have w554984 : ht (1728 : F) = log 1728 := by
    have := w644862 (K := F) 1728 (by norm_num); push_cast at this; exact this
  have hsum := Finset.sum_le_sum key
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [← w114542, ← w785456, ← w392112 2 (by norm_num), ← w392112 3 (by norm_num)] at hsum
  obtain ⟨c1, c2, w915672, w905775⟩ := w330486 h5
  have w657198 : log (6 * p) = log 6 + log p := Real.log_mul (by norm_num) (by
    exact_mod_cast hp.ne_zero)
  have hh := w552000 (w420111 W)
  rw [← mul_le_mul_iff_of_pos_right hd]
  nlinarith [hsum, w975141, w527557, w923654, hsub, w554984]


end w569116

section Theta

variable {F : Type} [Field F] [NumberField F]

private theorem w905045 (W : WeierstrassCurve F) (p k : ℕ) (hk : k = 2 ∨ k = 10)
    (hΔ : W.Δ ≠ 0) (w148024 : W.c₄ ≠ 0) (w833170 : W.c₆ ≠ 0) (hp : p.Prime) (h5 : 5 ≤ p)
    (hθ : w954865 W p k) :
    w647290 (w420111 W / 1728) ≤ 23 / 24 * ht (w420111 W) + w280357 (w420111 W) +
      (if k = 10 then w299201 W p 3 else 0) + 40 * log p := by
  classical
  obtain ⟨L, iL, w375374, iA, y, hcyc, hy, hfin, w075085⟩ := hθ
  have : Fact p.Prime := ⟨hp⟩
  have hj : w420111 W ≠ 0 := div_ne_zero (pow_ne_zero 3 w148024) hΔ
  have hj1 : w420111 W - 1728 ≠ 0 := by
    rw [w915331 W hΔ]; exact div_ne_zero (pow_ne_zero 2 w833170) hΔ
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have w258551 : (6 * p : F) ≠ 0 := mul_ne_zero (by norm_num) hp0
  have hx : w420111 W / 1728 ≠ 0 := div_ne_zero hj h1728
  have w539525 : w420111 W / 1728 - 1 = (w420111 W - 1728) / 1728 := by field_simp
  have hx1 : w420111 W / 1728 - 1 ≠ 0 := by rw [w539525]; exact div_ne_zero hj1 h1728
  set T := w241348 (w420111 W) ∪ w241348 (w420111 W - 1728) ∪ w241348 (6 * p : F) ∪
    w241348 W.Δ ∪ w241348 (1728 : F) with hT
  have w510844 : ∀ v, (w698702 v (w420111 W) ≠ 0 ∨ w698702 v (w420111 W - 1728) ≠ 0 ∨
      w698702 v (6 * p : F) ≠ 0 ∨ w698702 v W.Δ ≠ 0 ∨ w698702 v (1728 : F) ≠ 0) → v ∈ T := by
    intro v h
    simp only [hT, Finset.mem_union, w172054 hj, w172054 hj1,
      w172054 w258551, w172054 hΔ, w172054 h1728, ne_eq,
      v491841 v hj, v491841 v hj1, v491841 v w258551,
      v491841 v hΔ, v491841 v h1728]
    tauto
  set l : HeightOneSpectrum (𝓞 F) → ℝ := fun v => log (Ideal.absNorm v.asIdeal : ℝ) with hl
  have w308160 : ∀ v, 0 ≤ l v := fun v => (w841836 v).le
  set E : HeightOneSpectrum (𝓞 F) → Prop := fun v => v.valuation F (6 * p : F) = 1 ∧
    0 ≤ w698702 v (w420111 W) ∧ (w698702 v (w420111 W) ≠ 0 ∨ w698702 v (w420111 W - 1728) ≠ 0) ∧
    (k = 10 → (3 : ℤ) ∣ w698702 v W.Δ) with hE
  have key : ∀ v ∈ T,
      (if v.valuation F (w420111 W / 1728) ≠ 1 ∨ v.valuation F (w420111 W / 1728 - 1) ≠ 1
        then l v else 0) ≤
      (if v.valuation F (6 * p : F) ≠ 1 then l v else 0) +
      (if 1 < v.valuation F (w420111 W) then l v else 0) +
      (if k = 10 ∧ (v.valuation F (6 * p : F) = 1 ∧ 0 ≤ w698702 v (w420111 W) ∧
        ¬ ((3 : ℕ) : ℤ) ∣ w698702 v W.Δ) then l v else 0) +
      (if E v then l v else 0) := by
    intro v _
    have hl' := w308160 v
    have fin : v.valuation F (w420111 W / 1728) ≠ 1 ∨ v.valuation F (w420111 W / 1728 - 1) ≠ 1 →
        ¬ v.valuation F (6 * p : F) ≠ 1 → ¬ 1 < v.valuation F (w420111 W) →
        ¬ (k = 10 ∧ (v.valuation F (6 * p : F) = 1 ∧ 0 ≤ w698702 v (w420111 W) ∧
          ¬ ((3 : ℕ) : ℤ) ∣ w698702 v W.Δ)) → E v := by
      intro hN hA hB w234689
      have hA' : v.valuation F (6 * p : F) = 1 := not_not.mp hA
      have w813125 : 0 ≤ w698702 v (w420111 W) := by
        rw [← v559863 v hj]; exact not_lt.mp hB
      have w939991 := (v491841 v w258551).mp hA'
      obtain ⟨w322000, -⟩ := w264418 v hp.ne_zero w939991
      refine ⟨hA', w813125, ?_, fun w754179 => ?_⟩
      · rw [ne_eq, v491841 v hx, w028879 v hj h1728, w322000, ne_eq,
          v491841 v hx1, w539525, w028879 v hj1 h1728, w322000] at hN
        omega
      · by_contra h3
        exact w234689 ⟨w754179, hA', w813125, by exact_mod_cast h3⟩
    split_ifs <;> first
      | linarith
      | (exfalso; (expose_names; exact (by assumption : ¬ E v) (fin (by assumption)
          (by assumption) (by assumption) (by assumption))))
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have w114542 : w647290 (w420111 W / 1728) * finrank ℚ F = ∑ v ∈ T,
      (if v.valuation F (w420111 W / 1728) ≠ 1 ∨ v.valuation F (w420111 W / 1728 - 1) ≠ 1
        then l v else 0) := by
    rw [w647290, div_mul_cancel₀ _ hd.ne']
    refine w964889 _ T fun v h => w510844 v ?_
    rw [ne_eq, v491841 v hx, w028879 v hj h1728, ne_eq,
      v491841 v hx1, w539525, w028879 v hj1 h1728] at h
    omega
  have w785456 : w280357 (w420111 W) * finrank ℚ F =
      ∑ v ∈ T, (if 1 < v.valuation F (w420111 W) then l v else 0) := by
    rw [w280357, div_mul_cancel₀ _ hd.ne']
    refine w964889 _ T fun v h => w510844 v (Or.inl ?_)
    rw [w635048 v hj] at h; omega
  have w938242 : (if k = 10 then w299201 W p 3 else 0) * finrank ℚ F = ∑ v ∈ T,
      (if k = 10 ∧ (v.valuation F (6 * p : F) = 1 ∧ 0 ≤ w698702 v (w420111 W) ∧
        ¬ ((3 : ℕ) : ℤ) ∣ w698702 v W.Δ) then l v else 0) := by
    by_cases w754179 : k = 10
    · simp only [w754179, true_and, ↓reduceIte]
      rw [w299201, div_mul_cancel₀ _ hd.ne']
      refine w964889 _ T fun v h => w510844 v (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
      rintro h0; exact h.2.2 (h0 ▸ dvd_zero _)
    · simp [w754179]
  have w975141 : ∑ v ∈ T, (if v.valuation F (6 * p : F) ≠ 1 then l v else 0) ≤
      finrank ℚ F * log (6 * p) := by
    have hz := w259763 w258551 T fun v h => w510844 v (Or.inr (Or.inr (Or.inl
      (by rwa [ne_eq, v491841 v w258551] at h))))
    have w272993 : ht (6 * p : F) = log (6 * p) := by
      have := w644862 (K := F) (6 * p) (by positivity)
      push_cast at this; exact this
    rw [w272993] at hz
    refine le_trans (Finset.sum_le_sum fun v _ => ?_) hz
    split_ifs with h
    · rw [ne_eq, v491841 v w258551] at h
      have := w092171 v (K := F) (n := 6 * p) (by positivity)
      push_cast at this
      have h1 : (1 : ℝ) ≤ max 0 (w698702 v (6 * p : F) : ℝ) :=
        le_max_of_le_right (by exact_mod_cast (by omega : (1 : ℤ) ≤ w698702 v (6 * p : F)))
      have := w308160 v; nlinarith
    · have := w308160 v; positivity
  set S := T.filter E with hS
  have hSp : ∀ v ∈ S, v.valuation F (p : F) = 1 := by
    intro v w573381
    have w911673 := (v491841 v w258551).mp (Finset.mem_filter.mp w573381).2.1
    exact (v491841 v hp0).mpr (w264418 v hp.ne_zero w911673).2
  have w423081 : ∑ w ∈ w222682 L S, log (Ideal.absNorm w.asIdeal : ℝ) =
      (finrank F L : ℝ) * ∑ v ∈ S, l v := by
    rw [w438924, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v w573381 => w023157 (p := p) v (hSp v w573381)
  have w513829 : algebraMap F L (w420111 W) = algebraMap F L W.c₄ ^ 3 / algebraMap F L W.Δ := by
    rw [w420111, map_div₀, map_pow]
  have hJ1 : algebraMap F L (w420111 W) - 1728 = algebraMap F L W.c₆ ^ 2 / algebraMap F L W.Δ := by
    rw [← map_ofNat (algebraMap F L) 1728, ← map_sub, w915331 W hΔ, map_div₀, map_pow]
  have w169087 := w470306 (algebraMap F L W.c₄) (algebraMap F L W.c₆) (algebraMap F L W.Δ) y
    (algebraMap F L (w420111 W)) k p hp hk ((map_ne_zero _).mpr hΔ) ((map_ne_zero _).mpr w148024)
    ((map_ne_zero _).mpr w833170) hy w513829 hJ1 (fun w => hfin w) (fun σ => w075085 σ)
    (w222682 L S) (by
      intro w hw
      obtain ⟨v, w573381, hwv⟩ := w306327.mp hw
      obtain ⟨-, w960514⟩ := Finset.mem_filter.mp w573381
      obtain ⟨w549150, w173450, w883238, w762764⟩ := w960514
      have he := v689454 v w hwv
      have w681963 : (v.asIdeal.ramificationIdx' w.asIdeal : ℤ) ≠ 0 := by exact_mod_cast he
      have w727708 : (6 * p : L) = algebraMap F L (6 * p : F) := by
        rw [map_mul, map_natCast, map_ofNat]
      have e1 : algebraMap F L (w420111 W) - 1728 = algebraMap F L (w420111 W - 1728) := by
        rw [map_sub, map_ofNat]
      rw [w727708, w134930 v w hwv w258551, (v491841 v w258551).mp w549150, mul_zero,
        w134930 v w hwv hj, e1, w134930 v w hwv hj1,
        w134930 v w hwv hΔ]
      refine ⟨rfl, mul_nonneg (by positivity) w173450, ?_, fun w754179 => dvd_mul_of_dvd_right (w762764 w754179) _⟩
      rcases w883238 with h | h
      · exact Or.inl (mul_ne_zero w681963 h)
      · exact Or.inr (mul_ne_zero w681963 h))
  rw [w423081, w428660, ← Module.finrank_mul_finrank ℚ F L] at w169087
  have hn : (0 : ℝ) < finrank F L := by exact_mod_cast finrank_pos
  have w956764 : ∑ v ∈ S, l v = ∑ v ∈ T, (if E v then l v else 0) := by
    rw [hS, Finset.sum_filter]
  have w619573 : 24 * ∑ v ∈ T, (if E v then l v else 0) ≤
      finrank ℚ F * (23 * ht (w420111 W) + 12 * (log 1728 + log 2) + 444 * log p) := by
    rw [← w956764]
    push_cast at w169087
    have := w169087
    nlinarith [hn]
  have hsum := Finset.sum_le_sum key
  simp only [Finset.sum_add_distrib] at hsum
  rw [← w114542, ← w785456, ← w938242] at hsum
  obtain ⟨c1, c2, w915672, w905775⟩ := w330486 h5
  have w657198 : log (6 * p) = log 6 + log p := Real.log_mul (by norm_num) (by
    exact_mod_cast hp.ne_zero)
  have hh := w552000 (w420111 W)
  rw [← mul_le_mul_iff_of_pos_right hd]
  nlinarith [hsum, w975141, w619573]

end Theta

theorem w153988 : w017667 := by
  intro F _ _ W p hΔ w148024 w833170 hp h5
  refine ⟨w001821 W p hΔ w148024 w833170 hp h5, fun hθ => ?_, fun hθ => ?_⟩
  · have := w905045 W p 2 (Or.inl rfl) hΔ w148024 w833170 hp h5 hθ
    simpa using this
  · have := w905045 W p 10 (Or.inr rfl) hΔ w148024 w833170 hp h5 hθ
    simpa using this

end w387988
