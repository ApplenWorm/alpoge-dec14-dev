module
public import P.M39936

@[expose] public section

noncomputable section
namespace w883580.v088177

open w883580.w825613

def w678774 (γ e : ℝ) : ℕ := ⌊γ / (4 * e) + 1 / 2⌋₊

def w659044 (γ e : ℝ) : ℝ := Int.fract (γ / (4 * e) + 1 / 2)

def w388960 (e : ℝ) (b i : ℕ) : ℝ := 2 * e * (max ((b : ℝ) - (i + 1)) 0) ^ 2

def w385179 (γ e : ℝ) (i : ℕ) : ℝ :=
  (1 - w659044 γ e) * w388960 e (w678774 γ e) i + w659044 γ e * w388960 e (w678774 γ e + 1) i

theorem w526863 {γ e : ℝ} : 0 ≤ w659044 γ e ∧ w659044 γ e < 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem w795078 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) :
    (w678774 γ e : ℝ) + w659044 γ e = γ / (4 * e) + 1 / 2 := by
  have hx : 0 ≤ γ / (4 * e) + 1 / 2 := by positivity
  unfold w678774 w659044
  rw [natCast_floor_eq_intCast_floor hx, Int.floor_add_fract]

theorem w272113 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) :
    γ = 4 * e * ((w678774 γ e : ℝ) + w659044 γ e) - 2 * e := by
  have w681963 : e ≠ 0 := he.ne'
  have h4 : 4 * e * (γ / (4 * e)) = γ := by field_simp
  rw [w795078 hγ he, mul_add, h4]
  ring

theorem w638682 {γ e : ℝ} {i : ℕ} (hi : w678774 γ e ≤ i) : w385179 γ e i = 0 := by
  unfold w385179 w388960
  have hb : (w678774 γ e : ℝ) ≤ i := by exact_mod_cast hi
  have h1 : max ((w678774 γ e : ℝ) - ((i : ℝ) + 1)) 0 = 0 := max_eq_right (by linarith)
  have h2 : max (((w678774 γ e + 1 : ℕ) : ℝ) - ((i : ℝ) + 1)) 0 = 0 :=
    max_eq_right (by push_cast; linarith)
  rw [h1, h2]
  ring

theorem w386548 {γ e : ℝ} {j s : ℕ} (h : w678774 γ e = j + s + 1) :
    w385179 γ e j =
      2 * e * ((1 - w659044 γ e) * (s : ℝ) ^ 2 + w659044 γ e * ((s : ℝ) + 1) ^ 2) := by
  unfold w385179 w388960
  rw [h]
  have h1 : ((j + s + 1 : ℕ) : ℝ) - ((j : ℝ) + 1) = s := by push_cast; ring
  have h2 : ((j + s + 1 + 1 : ℕ) : ℝ) - ((j : ℝ) + 1) = s + 1 := by push_cast; ring
  rw [h1, h2, max_eq_left (by positivity), max_eq_left (by positivity)]
  ring

theorem w394947 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) {i s : ℕ}
    (hs : w678774 γ e = i + s + 1) :
    w742702 γ (w385179 γ e) i =
      2 * e * ((1 - w659044 γ e) * ((s : ℝ) + 1) ^ 2 + w659044 γ e * ((s : ℝ) + 2) ^ 2) := by
  rcases i with _ | k
  · have hg := w272113 hγ he
    have hb : (w678774 γ e : ℝ) = s + 1 := by rw [hs]; push_cast; ring
    rw [hb] at hg
    show w385179 γ e 0 + max γ 0 = _
    rw [max_eq_left hγ, w386548 hs]
    linear_combination hg
  · show w385179 γ e k = _
    rw [w386548 (j := k) (s := s + 1) (by omega)]
    push_cast
    ring

theorem w813148 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) {i : ℕ} (hi : w678774 γ e ≤ i) :
    w742702 γ (w385179 γ e) i ≤ 2 * e * w659044 γ e := by
  obtain ⟨hy0, hy1⟩ := w526863 (γ := γ) (e := e)
  rcases i with _ | k
  · have w055743 : w678774 γ e = 0 := by omega
    have hg := w272113                    hγ he
    rw [w055743] at hg
    push_cast at hg
    show w385179 γ e 0 + max γ 0 ≤        _
    rw [w638682 hi, max_eq_left           hγ]
    nlinarith [mul_lt_mul_of_pos_left     hy1 he]
  · show w385179 γ e k ≤ _
    by_cases hk : w678774 γ e ≤ k
    · rw [w638682 hk]
      exact mul_nonneg (by linarith) hy0
    · rw [w386548 (j := k) (s := 0) (by omega)]
      push_cast
      apply le_of_eq
      ring

theorem w016290 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) {i s : ℕ}
    (hs : w678774 γ e = i + s + 1) :
    max ((w742702 γ (w385179 γ e) i + w385179 γ e i) / 2 - e) 0 =
      2 * e * ((1 - w659044 γ e) * ((s : ℝ) * (s + 1)) + w659044 γ e * (((s : ℝ) + 1) * (s + 2))) := by
  obtain ⟨hy0, hy1⟩ := w526863 (γ := γ) (e := e)
  have w443835 : 0 ≤ 1 - w659044 γ e := by linarith
  rw [w394947 hγ he hs, w386548 hs, max_eq_left]
  · ring
  · nlinarith [mul_nonneg (mul_nonneg he.le w443835) (by positivity : (0 : ℝ) ≤ (s : ℝ) * (s + 1)),
      mul_nonneg (mul_nonneg he.le hy0) (by positivity : (0 : ℝ) ≤ ((s : ℝ) + 1) * (s + 2))]

theorem w187745 {γ e : ℝ} (he : 0 < e) {i s : ℕ} (hs : w678774 γ e = i + s + 1) :
    max ((w385179 γ e i + w385179 γ e (i + 1)) / 2 - e) 0 =
      2 * e * ((1 - w659044 γ e) * (((s : ℝ) - 1) * s) + w659044 γ e * ((s : ℝ) * (s + 1))) := by
  obtain ⟨hy0, hy1⟩ := w526863 (γ := γ) (e := e)
  have w443835 : 0 ≤ 1 - w659044 γ e := by linarith
  rcases s with _ | t
  · rw [w386548 (s := 0) hs, w638682 (by omega : w678774 γ e ≤ i + 1),
      max_eq_right]
    · push_cast
      ring
    · push_cast
      nlinarith [mul_lt_mul_of_pos_left hy1 he]
  · rw [w386548 hs,
      w386548 (j := i + 1) (s := t) (by omega), max_eq_left]
    · push_cast
      ring
    · push_cast
      nlinarith [mul_nonneg (mul_nonneg he.le w443835) (by positivity : (0 : ℝ) ≤ (t : ℝ) * (t + 1)),
        mul_nonneg (mul_nonneg he.le hy0) (by positivity : (0 : ℝ) ≤ ((t : ℝ) + 1) * (t + 2))]

theorem w165548 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) :
    v384309 γ e (w385179 γ e) = w385179 γ e := by
  funext i
  obtain ⟨hy0, hy1⟩ := w526863 (γ := γ) (e := e)
  show (max ((w742702 γ (w385179 γ e) i + w385179 γ e i) / 2 - e) 0 +
      max ((w385179 γ e i + w385179 γ e (i + 1)) / 2 - e) 0) / 2 = w385179 γ e i
  rcases le_or_gt (w678774 γ e) i with hib | hib
  · have hP := w813148 hγ he hib
    have w681325 : e * w659044 γ e < e := by nlinarith [mul_lt_mul_of_pos_left hy1 he]
    rw [w638682 hib, w638682 (by omega : w678774 γ e ≤ i + 1)]
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · obtain ⟨s, hs⟩ : ∃ s, w678774 γ e = i + s + 1 := ⟨w678774 γ e - i - 1, by omega⟩
    rw [w016290 hγ he hs, w187745 he hs, w386548 hs]
    ring

theorem w595290 {γ e : ℝ} (he : 0 < e) (i : ℕ) : 0 ≤ w385179 γ e i := by
  obtain ⟨hy0, hy1⟩ := w526863 (γ := γ) (e := e)
  have w443835 : 0 ≤ 1 - w659044 γ e := by linarith
  unfold w385179 w388960
  exact add_nonneg (mul_nonneg w443835 (by positivity)) (mul_nonneg hy0 (by positivity))

theorem w539751 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) (i : ℕ) :
    (max (γ - 4 * e * (i + 1 / 2)) 0) ^ 2 ≤ 8 * e * w385179 γ e i := by
  obtain ⟨hy0, hy1⟩ := w526863 (γ := γ) (e := e)
  have w443835 : 0 ≤ 1 - w659044 γ e := by linarith
  have hg := w272113 hγ he
  rcases le_or_gt (w678774 γ e) i with hib | hib
  · have hb : (w678774 γ e : ℝ) ≤ i := by exact_mod_cast hib
    have hneg : γ - 4 * e * ((i : ℝ) + 1 / 2) ≤ 0 := by
      nlinarith [mul_le_mul_of_nonneg_left hb he.le, mul_lt_mul_of_pos_left hy1 he]
    rw [w638682 hib, max_eq_right          hneg]
    norm_num
  · obtain ⟨s, hs⟩ : ∃ s, w678774 γ e = i + s + 1 := ⟨w678774 γ e - i - 1, by omega⟩
    rw [hs] at hg
    push_cast at hg
    have hpos : γ - 4 * e * ((i : ℝ) + 1 / 2) = 4 * e * ((s : ℝ) + w659044 γ e) := by
      linear_combination hg
    rw [w386548 hs, hpos,
      max_eq_left (mul_nonneg (by linarith) (add_nonneg (Nat.cast_nonneg s) hy0))]
    nlinarith [mul_nonneg (mul_nonneg he.le he.le) (mul_nonneg hy0 w443835)]

theorem w684386 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) (i : ℕ) :
    8 * e * w385179 γ e i ≤ (max (γ - 4 * e * i) 0) ^ 2 := by
  obtain ⟨hy0, hy1⟩ := w526863 (γ := γ) (e := e)
  have hg := w272113 hγ he
  rcases le_or_gt (w678774 γ e) i with hib | hib
  · rw [w638682 hib, mul_zero]
    positivity
  · obtain ⟨s, hs⟩ : ∃ s, w678774 γ e = i + s + 1 := ⟨w678774 γ e - i - 1, by omega⟩
    rw [hs] at hg
    push_cast at hg
    have hpos : γ - 4 * e * (i : ℝ) = 4 * e * ((s : ℝ) + w659044 γ e) + 2 * e := by
      linear_combination hg
    rw [w386548 hs, hpos,
      max_eq_left (add_nonneg (mul_nonneg (by linarith) (add_nonneg (Nat.cast_nonneg s) hy0))
        (by linarith))]
    nlinarith [mul_nonneg (mul_self_nonneg e) (sq_nonneg (w659044 γ e)),
      mul_nonneg (mul_self_nonneg e) (Nat.cast_nonneg (α := ℝ) s), mul_self_nonneg e]

theorem w654089 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) (N : ℕ) : v872073 γ e N ≤ w385179 γ e := by
  induction N with
  | zero => exact fun i => w595290 he i
  | succ n ih =>
    have hs : v872073 γ e (n + 1) = v384309 γ e (v872073 γ e n) := Function.iterate_succ_apply' _ _ _
    rw [hs]
    calc v384309 γ e (v872073 γ e n) ≤ v384309 γ e (w385179 γ e) := v797504 le_rfl ih
      _ = w385179 γ e := w165548 hγ he

theorem w130083 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) (N : ℕ) {i : ℕ}
    (hi : w678774 γ e ≤ i) : v872073 γ e N i = 0 :=
  le_antisymm ((w654089 hγ he N i).trans (w638682 hi).le) (w808940 γ e N i)

theorem w088863 {γ e : ℝ} (he : 0 < e) (N : ℕ) {i : ℕ} (hi : γ / (4 * e) + 1 / 2 ≤ i) :
    v872073 γ e N i = 0 := by
  rcases le_or_gt γ 0 with hγ | hγ
  · simp [w266053 hγ he.le N]
  · exact w130083 hγ.le he N (Nat.floor_le_of_le hi)

end w883580.v088177
