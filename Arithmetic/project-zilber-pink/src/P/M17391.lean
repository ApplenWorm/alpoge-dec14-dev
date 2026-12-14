module
public import P.M18546
public import P.M61043

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w883580.v088177

def w592532 (m : ℕ) : ℕ := m / 4 - 1

def w112677 (m A k a : ℕ) : ℕ := v538031 (w592532 m) (w070083 (w592532 m) A a) (1 / (2 * k))

def w651953 (g : w566519) (L m A k : ℕ) (wd r : ℝ) (w563421 a i : ℕ) : ℕ :=
  if i < L then w112677 m A k a
  else if i < w563421 then
    v538031 (w592532 m) (w070083 (w592532 m) A (a + 1)) (g.β * Real.exp (i * g.η) / (r * wd))
  else 0

def w173933 (m A : ℕ) (wd r : ℝ) (a : ℕ) (μ : ℝ) : ℝ :=
  depth (w985889 (w592532 m)) (w070083 (w592532 m) A (a + 1)) (μ / (r * wd)) / (μ / (r * wd))

structure w760944 (g : w566519) (L m A k : ℕ) (wd : ℝ) (r : ℕ → ℝ) (iA w563421 : ℕ → ℕ) : Prop where
  m_ge : 12 ≤ m
  w722946 : 1 ≤ A
  w893016 : m ≤ A
  w848826 : 1 ≤ L
  w464978 : (m : ℝ) * g.η ≤ 1
  k_pos : 1 ≤ k
  w529570 : 0 < wd
  w058798 : ∀ α < A, r α ∈ Set.Icc (3 / 4 : ℝ) 2
  tiles : ∀ α < A, L ≤ iA α ∧ iA α ≤ w563421 α ∧ w563421 α ≤ g.K
  w114673 : ∀ α < A, 1 / (2 * (k : ℝ)) ≤ g.w274817 L / (r α * wd)
  top_eq : ∀ α < A, r α * ((m : ℝ) ^ 2 * wd) = g.β * Real.exp (w563421 α * g.η)
  w671802 : ∀ α < A, 2 * (m * wd) / 3 ≤ g.β * Real.exp (iA α * g.η)

private lemma w479552 {m : ℕ} (hm : 12 ≤ m) : 2 ≤ w592532 m := by
  unfold w592532; omega

private lemma w925939 {m : ℕ} (hm : 12 ≤ m) : (w985889 (w592532 m) : ℝ) ≤ m := by
  have : w985889 (w592532 m) ≤ m := by unfold w985889 w592532; omega
  exact_mod_cast this

private lemma w323889 (B₁ : ℕ) : (1 : ℝ) ≤ w985889 B₁ := by
  have : 1 ≤ w985889 B₁ := by unfold w985889; omega
  exact_mod_cast this

private lemma w462194 (B₁ : ℕ) : 0 ≤ w039292 B₁ := by
  unfold w039292
  exact mul_nonneg (by norm_num) (Real.log_nonneg (w323889 B₁))

private lemma w758796 (B₁ A a : ℕ) : 0 ≤ w070083 B₁ A a := by
  unfold w070083
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (w462194 B₁)) (Nat.cast_nonneg _)

private lemma w655965 (B₁ A : ℕ) {a b : ℕ} (hab : a ≤ b) :
    w070083 B₁ A a ≤ w070083 B₁ A b := by
  unfold w070083
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hab) (w462194 B₁)

private lemma w020770 (B₁ : ℕ) {c c' : ℝ} (hc : c ≤ c') (μ : ℝ) :
    v538031 B₁ c' μ ≤ v538031 B₁ c μ := by
  unfold v538031 w990651
  apply max_le_max (le_refl 1)
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, lt_of_le_of_lt hc hi.2⟩

private lemma w939981 (g : w566519) {s t : ℝ} (hst : s ≤ t) :
    g.β * Real.exp (s * g.η) ≤ g.β * Real.exp (t * g.η) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hst g.w890138.le)) g.w751549.le

private lemma w177415 (g : w566519) (L : ℕ) : g.w274817 L = g.β * Real.exp (L * g.η) := rfl

private lemma w748743 (m A k a : ℕ) {y : ℝ} (hy : 1 / (2 * (k : ℝ)) ≤ y) :
    v538031 (w592532 m) (w070083 (w592532 m) A (a + 1)) y ≤ w112677 m A k a := by
  unfold w112677
  exact (w020770 _ (w655965 _ _ (Nat.le_succ a)) y).trans
    (w852689 _ _ hy)

theorem w295481.w415023 {g : w566519} {L m A k : ℕ} {wd : ℝ} {r : ℕ → ℝ} {iA w563421 : ℕ → ℕ}
    (h : w760944 g L m A k wd r iA w563421) {α : ℕ} (hα : α < A) (a : ℕ) :
    Antitone (w651953 g L m A k wd (r α) (w563421 α) a) := by
  have hr : 0 < r α * wd := mul_pos (by linarith [(h.w058798 α hα).1]) h.w529570
  intro i j hij
  simp only [w651953]
  by_cases hj : j < L
  · simp only [hj, lt_of_le_of_lt hij hj, ↓reduceIte, le_refl]
  · by_cases w268762 : j < w563421 α
    · simp only [hj, w268762, ↓reduceIte]
      by_cases hi : i < L
      · simp only [hi, ↓reduceIte]
        apply w748743
        refine (h.w114673 α hα).trans (div_le_div_of_nonneg_right ?_ hr.le)
        rw [w177415]
        exact w939981 g (by exact_mod_cast (not_lt.mp hj))
      · simp only [hi, lt_of_le_of_lt hij w268762, ↓reduceIte]
        exact w852689 _ _
          (div_le_div_of_nonneg_right (w939981 g (by exact_mod_cast hij)) hr.le)
    · simp only [hj, w268762, ↓reduceIte]
      exact Nat.zero_le _

private lemma w747930 {m : ℕ} (hm : 12 ≤ m) (A a : ℕ) {y : ℝ} (hy : 0 < y) :
    depth (w985889 (w592532 m) : ℝ) (w070083 (w592532 m) A (a + 1)) y / y ≤
        v538031 (w592532 m) (w070083 (w592532 m) A (a + 1)) y ∧
      (v538031 (w592532 m) (w070083 (w592532 m) A (a + 1)) y : ℝ) ≤
        depth (w985889 (w592532 m) : ℝ) (w070083 (w592532 m) A (a + 1)) y / y + 6 := by
  have hB := w479552 hm
  have h1 := w232335 hB (w758796 (w592532 m) A (a + 1)) hy
  have h2 := w065045 hB (w758796 (w592532 m) A (a + 1)) hy
  constructor
  · rw [div_le_iff₀ hy]
    linarith
  · rw [show depth (w985889 (w592532 m) : ℝ) (w070083 (w592532 m) A (a + 1)) y / y + 6 =
        (depth (w985889 (w592532 m) : ℝ) (w070083 (w592532 m) A (a + 1)) y + 6 * y) / y by
        rw [add_div, mul_div_assoc, div_self hy.ne', mul_one], le_div_iff₀ hy]
    linarith

def w347701 {g : w566519} {L m A k : ℕ} {wd : ℝ} {r : ℕ → ℝ} {iA w563421 : ℕ → ℕ}
    (h : w760944 g L m A k wd r iA w563421) (α a : ℕ) (hα : α < A) : v298554 g L where
  w785716 := w651953 g L m A k wd (r α) (w563421 α) a
  anti := w295481.w415023 h hα a
  flat := by
    intro i hi
    have := h.w848826
    unfold w651953
    split_ifs <;> first | rfl | omega
  zero := by
    intro i hi
    have := h.tiles α hα
    unfold w651953
    split_ifs <;> first | rfl | omega

variable {g : w566519} {L m A k : ℕ} {wd : ℝ} {r : ℕ → ℝ} {iA w563421 : ℕ → ℕ} (h : w760944 g L m A k wd r iA w563421)
include h

private lemma w627796 {α : ℕ} (hα : α < A) {μ : ℝ} (hμ : g.w274817 L ≤ μ) :
    0 < r α * wd ∧ 0 < μ ∧ 1 / (2 * (k : ℝ)) ≤ μ / (r α * wd) := by
  have hr0 : 0 < r α := by linarith [(h.w058798 α hα).1]
  have hrw := mul_pos hr0 h.w529570
  have hj : 0 < g.w274817 L := by
    rw [w177415]
    exact mul_pos g.w751549 (Real.exp_pos _)
  exact ⟨hrw, hj.trans_le hμ, (h.w114673 α hα).trans (div_le_div_of_nonneg_right hμ hrw.le)⟩

theorem w689377 {α : ℕ} (hα : α < A) (a : ℕ) : (w347701 h α a hα).n = w112677 m A k a := by
  have := h.w848826
  show w651953 g L m A k wd (r α) (w563421 α) a 0 = _
  unfold w651953
  split_ifs <;> first | rfl | omega

theorem w416446 {α : ℕ} (hα : α < A) (a : ℕ) {i : ℕ} (hi : iA α ≤ i) (hi' : i < w563421 α) :
    w651953 g L m A k wd (r α) (w563421 α) a i = 1 := by
  obtain ⟨w467514, -, -⟩ := h.tiles α hα
  have w367731 := (h.w058798 α hα).2
  have hr0 : 0 < r α := by linarith [(h.w058798 α hα).1]
  have w721472 := h.w529570
  have hmw := w925939 h.m_ge
  have w800715 := (h.w671802 α hα).trans (w939981 g (by exact_mod_cast hi : (iA α : ℝ) ≤ i))
  have w935669 : ¬ i < L := by omega
  unfold w651953
  simp only [w935669, hi', ↓reduceIte]
  apply w672209 (w758796 _ _ _)
  rw [le_div_iff₀ (mul_pos hr0 w721472)]
  nlinarith [mul_nonneg (sub_nonneg.2 hmw) (mul_nonneg hr0.le w721472.le),
    mul_nonneg (sub_nonneg.2 w367731) (mul_nonneg w721472.le (Nat.cast_nonneg (α := ℝ) m))]

theorem w058764 (a : ℕ) (ha : a < A) : w112677 m A k a ≤ 2 * m := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (by have := h.k_pos; omega)
  have hμ : (0 : ℝ) < 1 / (2 * (k : ℝ)) := div_pos one_pos (by linarith)
  have hle := w991492 (B₁ := w592532 m) (w758796 (w592532 m) A a) hμ
  have hmw := w925939 h.m_ge
  have hm : (12 : ℝ) ≤ m := by exact_mod_cast h.m_ge
  have : (w112677 m A k a : ℝ) ≤ 2 * m := by
    unfold w112677
    linarith
  exact_mod_cast this

theorem w901340 (α a : ℕ) : Measurable (w173933 m A wd (r α) a) := by
  have hmono : Monotone (depth (w985889 (w592532 m) : ℝ) (w070083 (w592532 m) A (a + 1))) :=
    w584586 (by linarith [w323889 (w592532 m)]) (w758796 _ _ _)
  have w745081 : Measurable fun μ : ℝ => μ / (r α * wd) := measurable_id.div_const _
  exact (hmono.measurable.comp w745081).div w745081

theorem w475577 {α a : ℕ} (hα : α < A) (ha : a < A) {μ : ℝ} (hμ : g.w274817 L ≤ μ) :
    0 ≤ w173933 m A wd (r α) a μ ∧ w173933 m A wd (r α) a μ ≤ min (m : ℝ) (m * wd / μ) := by
  obtain ⟨hrw, hμ0, -⟩ := w627796 h hα hμ
  have w367731 := (h.w058798 α hα).2
  have w721472 := h.w529570
  have hy : 0 < μ / (r α * wd) := div_pos hμ0 hrw
  have hmw := w925939 h.m_ge
  have w402998 := w323889 (w592532 m)
  have w579870 : 0 ≤ depth (w985889 (w592532 m) : ℝ) (w070083 (w592532 m) A (a + 1))
      (μ / (r α * wd)) := ENNReal.toReal_nonneg
  have w484462 := v468783 (m := (w985889 (w592532 m) : ℝ)) (c := w070083 (w592532 m) A (a + 1))
    (by linarith) hy
  have w159613 := mul_le_mul_of_nonneg_left (min_le_left (μ / (r α * wd)) 1)
    (by linarith : (0 : ℝ) ≤ w985889 (w592532 m))
  have w855199 := mul_le_mul_of_nonneg_left (min_le_right (μ / (r α * wd)) 1)
    (by linarith : (0 : ℝ) ≤ w985889 (w592532 m))
  unfold w173933
  generalize depth (w985889 (w592532 m) : ℝ) (w070083 (w592532 m) A (a + 1))
    (μ / (r α * wd)) = D at w579870 w484462 ⊢
  have w714929 : D ≤ m / 8 := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨div_nonneg w579870 hy.le, le_min ?_ ?_⟩
  · rw [div_le_iff₀ hy]
    nlinarith [mul_le_mul_of_nonneg_right hmw hy.le, mul_nonneg hm0 hy.le]
  · rw [div_div_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hμ0.le
    nlinarith [mul_le_mul w714929 (mul_le_mul_of_nonneg_right w367731 w721472.le) hrw.le
      (by positivity : (0 : ℝ) ≤ m / 8), mul_nonneg hm0 w721472.le]

theorem w922912 {α a : ℕ} (hα : α < A) (ha : a < A) {μ μ' : ℝ} (hμ : g.w274817 L ≤ μ)
    (hμμ' : μ ≤ μ') : w173933 m A wd (r α) a μ' ≤ w173933 m A wd (r α) a μ + 10 := by
  obtain ⟨hrw, hμ0, -⟩ := w627796 h hα hμ
  have hy : 0 < μ / (r α * wd) := div_pos hμ0 hrw
  have hy' : 0 < μ' / (r α * wd) := div_pos (hμ0.trans_le hμμ') hrw
  have h1 := (w747930 h.m_ge A a hy').1
  have h2 := (w747930 h.m_ge A a hy).2
  have h3 : (v538031 (w592532 m) (w070083 (w592532 m) A (a + 1)) (μ' / (r α * wd)) : ℝ) ≤
      v538031 (w592532 m) (w070083 (w592532 m) A (a + 1)) (μ / (r α * wd)) := by
    exact_mod_cast w852689 _ _ (div_le_div_of_nonneg_right hμμ' hrw.le)
  unfold w173933
  linarith

theorem w547811 {α a : ℕ} (hα : α < A) (ha : a < A) {μ μ' : ℝ} (hμ : g.w274817 L ≤ μ)
    (hμμ' : μ ≤ μ') : μ * w173933 m A wd (r α) a μ ≤ μ' * w173933 m A wd (r α) a μ' := by
  obtain ⟨hrw, hμ0, -⟩ := w627796 h hα hμ
  have key : ∀ ν : ℝ, 0 < ν → ν * w173933 m A wd (r α) a ν =
      r α * wd * depth (w985889 (w592532 m) : ℝ) (w070083 (w592532 m) A (a + 1)) (ν / (r α * wd)) := by
    intro ν hν
    have := hν.ne'
    have := hrw.ne'
    unfold w173933
    field_simp
  rw [key μ hμ0, key μ' (hμ0.trans_le hμμ')]
  exact mul_le_mul_of_nonneg_left (w584586 (by linarith [w323889 (w592532 m)])
    (w758796 _ _ _) (div_le_div_of_nonneg_right hμμ' hrw.le)) hrw.le

theorem w290119 {α a : ℕ} (hα : α < A) (ha : a < A) {μ : ℝ} (hμ : g.w274817 L ≤ μ)
    (hμ' : μ ≤ r α * ((m : ℝ) ^ 2 * wd)) :
    w173933 m A wd (r α) a μ ≤ (w347701 h α a hα).w024352 μ := by
  classical
  obtain ⟨hrw, hμ0, w254445⟩ := w627796 h hα hμ
  obtain ⟨-, w941877, hTK⟩ := h.tiles α hα
  have hL := h.w848826
  have hy : 0 < μ / (r α * wd) := div_pos hμ0 hrw
  have hF := (w747930 h.m_ge A a hy).1
  have htop : μ ≤ g.β * Real.exp (w563421 α * g.η) := hμ'.trans_eq (h.top_eq α hα)
  have w484200 : g.β < μ := by
    have w218792 : 0 < (L : ℝ) * g.η := mul_pos (by exact_mod_cast hL) g.w890138
    rw [w177415] at hμ
    nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((L : ℝ) * g.η)) g.w751549.le,
      mul_pos g.w751549 w218792]
  have hex : ∃ n : ℕ, μ ≤ g.β * Real.exp (n * g.η) := ⟨w563421 α, htop⟩
  have hspec := Nat.find_spec hex
  have w517172 := Nat.find_min' hex htop
  have w159613 : ∀ j < Nat.find hex, ¬ μ ≤ g.β * Real.exp (j * g.η) := fun j hj => Nat.find_min hex hj
  generalize Nat.find hex = n₀ at hspec w517172 w159613
  have hn1 : n₀ ≠ 0 := by
    rintro rfl
    simp only [Nat.cast_zero, zero_mul, Real.exp_zero, mul_one] at hspec
    linarith
  obtain ⟨i₀, rfl⟩ : ∃ i₀, n₀ = i₀ + 1 := ⟨n₀ - 1, by omega⟩
  have w800715 : g.β * Real.exp (i₀ * g.η) < μ := not_le.mp (w159613 i₀ (by omega))
  have w974735 : μ ≤ g.β * Real.exp ((i₀ + 1 : ℝ) * g.η) := by exact_mod_cast hspec
  have w838541 : i₀ < g.K := by omega
  have hft : (w347701 h α a hα).w024352 μ = (w651953 g L m A k wd (r α) (w563421 α) a i₀ : ℝ) := by
    simp only [v298554.w024352, w347701, not_le.mpr w484200, ↓reduceIte]
    rw [Finset.sum_eq_single i₀]
    · have hmem : μ ∈ g.w158275 i₀ := by
        simp only [w566519.w158275, Set.mem_Ioc]
        exact ⟨w800715, w974735⟩
      rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
    · intro j _ hj
      have hnot : μ ∉ g.w158275 j := by
        intro hm
        simp only [w566519.w158275, Set.mem_Ioc] at hm
        rcases lt_or_gt_of_ne hj with hlt | hgt
        · have := w939981 g (by exact_mod_cast (show j + 1 ≤ i₀ by omega) : (j : ℝ) + 1 ≤ i₀)
          linarith [hm.2]
        · have := w939981 g (by exact_mod_cast (show i₀ + 1 ≤ j by omega) : (i₀ : ℝ) + 1 ≤ j)
          linarith [hm.1]
      rw [Set.indicator_of_notMem hnot, mul_zero]
    · intro hn
      exact absurd (Finset.mem_range.mpr w838541) hn
  rw [hft]
  unfold w173933
  refine hF.trans ?_
  have hle : v538031 (w592532 m) (w070083 (w592532 m) A (a + 1)) (μ / (r α * wd)) ≤
      w651953 g L m A k wd (r α) (w563421 α) a i₀ := by
    have w571671 : i₀ < w563421 α := by omega
    unfold w651953
    by_cases hi : i₀ < L
    · simp only [hi, ↓reduceIte]
      exact w748743 m A k a w254445
    · simp only [hi, w571671, ↓reduceIte]
      exact w852689 _ _ (div_le_div_of_nonneg_right w800715.le hrw.le)
  exact_mod_cast hle

end w883580
