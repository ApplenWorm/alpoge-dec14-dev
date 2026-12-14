module

public import P.M88766
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

noncomputable section

open scoped BigOperators

namespace w920300.w117248


theorem w268847 {η' : ℝ} (hη : 0 < η') (k : ℤ) : ⌊(k : ℝ) * η' / η'⌋ = k := by
  rw [mul_div_cancel_right₀ _ hη.ne', Int.floor_intCast]

theorem w000130 {η' : ℝ} (hη : 0 < η') (u : ℝ) : ⌊η' * ⌊u / η'⌋ / η'⌋ = ⌊u / η'⌋ := by
  rw [mul_div_cancel_left₀ _ hη.ne', Int.floor_intCast]

theorem w138201 {η' : ℝ} (hη : 0 < η') (u : ℝ) :
    (⌊u / η'⌋ : ℝ) * η' ≤ u ∧ u < ((⌊u / η'⌋ : ℝ) + 1) * η' := by
  constructor
  · have h := mul_le_mul_of_nonneg_right (Int.floor_le (u / η')) hη.le
    rwa [div_mul_cancel₀ u hη.ne'] at h
  · have h := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (u / η')) hη
    rwa [div_mul_cancel₀ u hη.ne'] at h

theorem w175772 {η' : ℝ} (hη : 0 < η') {f : ℝ → ℝ} (hst : w425501 η' f) {a u : ℝ}
    (h1 : a ≤ u) (h2 : u < a + η') : f u = f a ∨ f u = f (a + η') := by
  have he : ⌊(a + η') / η'⌋ = ⌊a / η'⌋ + 1 := by
    rw [add_div, div_self hη.ne', Int.floor_add_one]
  have lo : ⌊a / η'⌋ ≤ ⌊u / η'⌋ := Int.floor_mono (div_le_div_of_nonneg_right h1 hη.le)
  have hi : ⌊u / η'⌋ ≤ ⌊(a + η') / η'⌋ := Int.floor_mono (div_le_div_of_nonneg_right h2.le hη.le)
  rw [he] at hi
  rw [hst u, hst a, hst (a + η'), he]
  rcases (by omega : ⌊u / η'⌋ = ⌊a / η'⌋ ∨ ⌊u / η'⌋ = ⌊a / η'⌋ + 1) with h | h
  · left; rw [h]
  · right; rw [h]

theorem w268786 {η' : ℝ} (hη : 0 < η') (L : ℝ) (k : ℤ) :
    ⌊((k : ℝ) * η' - L) / η'⌋ = k + ⌊-L / η'⌋ := by
  rw [sub_div, mul_div_cancel_right₀ _ hη.ne', sub_eq_add_neg, ← neg_div, Int.floor_intCast_add]

theorem w921823 {η' : ℝ} (hη : 0 < η') {f : ℝ → ℝ} (hst : w425501 η' f) (L : ℝ) (k : ℤ) :
    f ((k : ℝ) * η' - L) = f (((k + ⌊-L / η'⌋ : ℤ) : ℝ) * η') := by
  rw [hst ((k : ℝ) * η' - L), w268786 hη L k, mul_comm]

theorem w878716 {η' : ℝ} (hη : 0 < η') {f : ℝ → ℝ} (hst : w425501 η' f) (L : ℝ) (k : ℤ) :
    f (((k : ℝ) + 1) * η' - L) = f ((((k + ⌊-L / η'⌋ : ℤ) : ℝ) + 1) * η') := by
  have h := w921823 hη hst L (k + 1)
  push_cast at h ⊢
  rw [h]
  congr 1
  ring

theorem w901428 {η' : ℝ} (hη : 0 < η') {f : ℝ → ℝ} (hst : w425501 η' f) (L : ℝ) (k : ℤ)
    (h : f ((k : ℝ) * η' - L) ≠ f (((k : ℝ) + 1) * η' - L)) :
    f (((k + ⌊-L / η'⌋ : ℤ) : ℝ) * η') ≠ f ((((k + ⌊-L / η'⌋ : ℤ) : ℝ) + 1) * η') := by
  rwa [← w921823 hη hst L k, ← w878716 hη hst L k]

theorem w626400 {η' : ℝ} {f : ℝ → ℝ} (hf : w425501 η' f) : Measurable f := by
  have h : f = (fun k : ℤ => f (η' * k)) ∘ (fun u => ⌊u / η'⌋) := funext hf
  rw [h]
  exact (measurable_of_countable _).comp (Int.measurable_floor.comp (measurable_id.div_const η'))

theorem w718148 {f : ℝ → ℝ} (hf : Measurable f) (M : ℝ) (hM : ∀ u, |f u| ≤ M) (a b : ℝ) :
    IntervalIntegrable f MeasureTheory.volume a b := by
  refine (intervalIntegrable_const (c := M)).mono_fun hf.aestronglyMeasurable
    (MeasureTheory.ae_of_all _ fun u => ?_)
  simp only [Real.norm_eq_abs]
  exact (hM u).trans (le_abs_self M)

theorem w191111 {η' : ℝ} (hη : 0 < η') {a b : ℝ} (hab : a ≤ b) (k : ℤ) :
    ∫ u in a..b, (if ⌊u / η'⌋ = k then (1 : ℝ) else 0) ≤ η' := by
  have he : (fun u : ℝ => if ⌊u / η'⌋ = k then (1 : ℝ) else 0) =
      (Set.Ico ((k : ℝ) * η') (((k : ℝ) + 1) * η')).indicator 1 := by
    funext u
    simp only [Set.indicator, Set.mem_Ico, Pi.one_apply]
    congr 1
    rw [Int.floor_eq_iff, le_div_iff₀ hη, div_lt_iff₀ hη]
  rw [he, intervalIntegral.integral_of_le hab, MeasureTheory.setIntegral_indicator measurableSet_Ico]
  simp only [Pi.one_apply, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
  calc MeasureTheory.volume.real (Set.Ioc a b ∩ Set.Ico ((k : ℝ) * η') (((k : ℝ) + 1) * η'))
      ≤ MeasureTheory.volume.real (Set.Ico ((k : ℝ) * η') (((k : ℝ) + 1) * η')) :=
        MeasureTheory.measureReal_mono Set.inter_subset_right
          (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
    _ = η' := by rw [Real.volume_real_Ico_of_le (by nlinarith)]; ring

open Classical in
theorem w095290 {G : Type*} {η' l : ℝ} {F : G → ℝ → ℝ} (hη : 0 < η')
    (hFs : ∀ τ u, u < 0 ∨ l ≤ u → F τ u = 0) (τ : G) {j : ℤ}
    (hj : F τ (j * η') ≠ F τ ((j + 1) * η')) :
    j ∈ (Finset.Ico (-1 : ℤ) (⌈l / η'⌉ + 1)).filter
      (fun k : ℤ => F τ (k * η') ≠ F τ ((k + 1) * η')) := by
  rw [Finset.mem_filter, Finset.mem_Ico]
  refine ⟨⟨?_, ?_⟩, hj⟩
  · by_contra hc
    have hc' : (j : ℝ) + 1 ≤ -1 := by exact_mod_cast (by omega : j + 1 ≤ -1)
    have h1 : (j : ℝ) * η' < 0 := by nlinarith
    have h2 : ((j : ℝ) + 1) * η' < 0 := by nlinarith
    exact hj (by rw [hFs τ _ (Or.inl h1), hFs τ _ (Or.inl h2)])
  · by_contra hc
    have hc' : (⌈l / η'⌉ : ℝ) + 1 ≤ j := by exact_mod_cast (by omega : ⌈l / η'⌉ + 1 ≤ j)
    have hl' : l / η' ≤ (j : ℝ) := by linarith [Int.le_ceil (l / η')]
    have h1 : l ≤ (j : ℝ) * η' := (div_le_iff₀ hη).1 hl'
    have h2 : l ≤ ((j : ℝ) + 1) * η' := by nlinarith
    exact hj (by rw [hFs τ _ (Or.inr h1), hFs τ _ (Or.inr h2)])

theorem w738436 {η' l L M : ℝ} {f : ℝ → ℝ} (hst : w425501 η' f) (hM : ∀ u, |f u| ≤ M)
    (hz : ∀ u, l ≤ u → f u = 0) (w717807 : l ≤ L) :
    ∫ u in L..2 * L, f (u - L) = ∫ u in (0 : ℝ)..l, f u := by
  have w768789 : ∀ a b, IntervalIntegrable f MeasureTheory.volume a b :=
    w718148 (w626400 hst) M hM
  have h0 : ∫ u in l..L, f u = 0 := by
    have : Set.EqOn f (fun _ => (0 : ℝ)) (Set.uIcc l L) := by
      intro u hu
      rw [Set.uIcc_of_le w717807] at hu
      exact hz u hu.1
    rw [intervalIntegral.integral_congr this]
    simp
  rw [intervalIntegral.integral_comp_sub_right f L, sub_self, show 2 * L - L = L by ring,
    ← intervalIntegral.integral_add_adjacent_intervals (w768789 0 l) (w768789 l L), h0, add_zero]

theorem w259480 {η' a b : ℝ} (hη : 0 < η') (hab : a ≤ b) (B : Finset ℤ) :
    ∫ u in a..b, (if ⌊u / η'⌋ ∈ B then (1 : ℝ) else 0) ≤ η' * B.card := by
  have w140793 : ∀ k : ℤ, IntervalIntegrable (fun u => if ⌊u / η'⌋ = k then (1 : ℝ) else 0)
      MeasureTheory.volume a b := fun k =>
    w718148 (w626400 (η' := η') (f := fun u => if ⌊u / η'⌋ = k then (1 : ℝ) else 0)
      (fun u => by simp only [w000130 hη])) 1 (fun u => by split_ifs <;> norm_num) _ _
  have w285511 : ∀ u : ℝ, (if ⌊u / η'⌋ ∈ B then (1 : ℝ) else 0) =
      ∑ k ∈ B, (if ⌊u / η'⌋ = k then (1 : ℝ) else 0) := fun u => by
    rw [Finset.sum_ite_eq]
  rw [intervalIntegral.integral_congr (fun u _ => w285511 u),
    intervalIntegral.integral_finsetSum (fun k _ => w140793 k)]
  calc ∑ k ∈ B, ∫ u in a..b, (if ⌊u / η'⌋ = k then (1 : ℝ) else 0) ≤ ∑ _k ∈ B, η' :=
        Finset.sum_le_sum (fun k _ => w191111 hη hab k)
    _ = η' * B.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem w966599 (x y s : ℤ) (w442744 : Finset ℤ) :
    (insert x (insert y (w442744.image (· - s)))).card ≤ w442744.card + 2 := by
  have := Finset.card_insert_le x (insert y (w442744.image (· - s)))
  have := Finset.card_insert_le y (w442744.image (· - s))
  have := Finset.card_image_le (s := w442744) (f := (· - s))
  omega

theorem w198703 {η' L : ℝ} (hη : 0 < η') {k : ℤ} (lo : ⌊L / η'⌋ + 1 ≤ k)
    (hi : k + 1 ≤ ⌊2 * L / η'⌋) : L ≤ (k : ℝ) * η' ∧ ((k : ℝ) + 1) * η' ≤ 2 * L := by
  constructor
  · have h' : (⌊L / η'⌋ : ℝ) + 1 ≤ k := by exact_mod_cast lo
    have : L / η' ≤ k := by linarith [Int.lt_floor_add_one (L / η')]
    exact (div_le_iff₀ hη).1 this
  · have h' : (k : ℝ) + 1 ≤ ⌊2 * L / η'⌋ := by exact_mod_cast hi
    exact (le_div_iff₀ hη).1 (by linarith [Int.floor_le (2 * L / η')])

theorem w471378 {η' L : ℝ} (hη : 0 < η') {k : ℤ}
    (h1 : L ≤ (k : ℝ) * η' ∧ ((k : ℝ) + 1) * η' ≤ 2 * L)
    (h2 : ¬(L ≤ ((k : ℝ) + 1) * η' ∧ ((k : ℝ) + 1 + 1) * η' ≤ 2 * L)) : ⌊2 * L / η'⌋ = k + 1 := by
  rw [Int.floor_eq_iff]
  push_cast
  constructor
  · rw [le_div_iff₀ hη]; exact h1.2
  · rw [div_lt_iff₀ hη]
    by_contra hc
    push_neg at hc
    exact h2 ⟨by linarith [h1.1], hc⟩

theorem w784183 {η' L : ℝ} (hη : 0 < η') {k : ℤ}
    (h1 : ¬(L ≤ (k : ℝ) * η' ∧ ((k : ℝ) + 1) * η' ≤ 2 * L))
    (h2 : L ≤ ((k : ℝ) + 1) * η' ∧ ((k : ℝ) + 1 + 1) * η' ≤ 2 * L) : ⌈L / η'⌉ = k + 1 := by
  rw [Int.ceil_eq_iff]
  push_cast
  constructor
  · rw [lt_div_iff₀ hη]
    by_contra hc
    push_neg at hc
    exact h1 ⟨by linarith, by linarith [h2.2]⟩
  · rw [div_le_iff₀ hη]; exact h2.1

end w920300.w117248
