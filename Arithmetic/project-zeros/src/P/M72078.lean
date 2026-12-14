module
public import P.M52628
public import P.M48164

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.Base

open w883580 w357961 w357961.w080701 w903466 w920300.Filter w920300.v193216 w920300.v359527 w920300.v599355

variable {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (w018422 : η ≤ 1 / 50) (kl w202795 : ℕ)

private theorem w042747 {i : ℕ} {μ : ℝ} :
    μ ∈ (w539914 h η hh hη w018422 kl w202795).w158275 i ↔ 0 < μ ∧ ⌈Real.log (μ / h) / η⌉ - 1 + kl = i := by
  have e1 : h * Real.exp (-(kl * η)) * Real.exp (i * η) = h * Real.exp (((i : ℝ) - kl) * η) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have e2 : h * Real.exp (-(kl * η)) * Real.exp ((i + 1) * η) = h * Real.exp (((i : ℝ) - kl + 1) * η) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp only [w566519.w158275, w539914, Set.mem_Ioc, e1, e2]
  constructor
  · rintro ⟨h1, h2⟩
    have hμ : 0 < μ := lt_trans (by positivity) h1
    refine ⟨hμ, ?_⟩
    have hq : 0 < μ / h := div_pos hμ hh
    have l1 : ((i : ℝ) - kl) * η < Real.log (μ / h) := by
      rw [Real.lt_log_iff_exp_lt hq, lt_div_iff₀ hh]
      linarith
    have w079641 : Real.log (μ / h) ≤ ((i : ℝ) - kl + 1) * η := by
      rw [Real.log_le_iff_le_exp hq, div_le_iff₀ hh]
      linarith
    have hc : ⌈Real.log (μ / h) / η⌉ = (i : ℤ) - kl + 1 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor
      · rw [lt_div_iff₀ hη]
        linarith
      · rw [div_le_iff₀ hη]
        linarith
    omega
  · rintro ⟨hμ, hc⟩
    have hc' : ⌈Real.log (μ / h) / η⌉ = (i : ℤ) - kl + 1 := by omega
    rw [Int.ceil_eq_iff] at hc'
    push_cast at hc'
    obtain ⟨c1, c2⟩ := hc'
    rw [lt_div_iff₀ hη] at c1
    rw [div_le_iff₀ hη] at c2
    have hq : 0 < μ / h := div_pos hμ hh
    have l1 := (Real.lt_log_iff_exp_lt hq).1 (by linarith : ((i : ℝ) - kl) * η < Real.log (μ / h))
    have w079641 := (Real.log_le_iff_le_exp hq).1 (by linarith : Real.log (μ / h) ≤ ((i : ℝ) - kl + 1) * η)
    rw [lt_div_iff₀ hh] at l1
    rw [div_le_iff₀ hh] at w079641
    constructor <;> linarith

private theorem w904493 (S : Finset ℕ) (F : ℕ → ℝ≥0) {μ : ℝ}
    (h0 : ∀ i ∈ S, μ ∉ (w539914 h η hh hη w018422 kl w202795).w158275 i) :
    ∑ i ∈ S, F i * ((w539914 h η hh hη w018422 kl w202795).w158275 i).indicator 1 μ = 0 := by
  classical
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Set.indicator_apply, if_neg (h0 i hi), mul_zero]

private theorem w453124 (S : Finset ℕ) (F : ℕ → ℝ≥0) {μ : ℝ} (hμ : 0 < μ) (n : ℕ)
    (hn : ⌈Real.log (μ / h) / η⌉ - 1 + kl = n) :
    ∑ i ∈ S, F i * ((w539914 h η hh hη w018422 kl w202795).w158275 i).indicator 1 μ = if n ∈ S then F n else 0 := by
  classical
  by_cases hnS : n ∈ S
  · rw [if_pos hnS, Finset.sum_eq_single n]
    · rw [Set.indicator_apply, if_pos ((w042747 hh hη w018422 kl w202795).2 ⟨hμ, hn⟩), Pi.one_apply, mul_one]
    · intro i _ w660186
      rw [Set.indicator_apply, if_neg, mul_zero]
      intro hm
      have := ((w042747 hh hη w018422 kl w202795).1 hm).2
      exact w660186 (by omega)
    · intro h
      exact absurd hnS h
  · rw [if_neg hnS]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Set.indicator_apply, if_neg, mul_zero]
    intro hm
    have := ((w042747 hh hη w018422 kl w202795).1 hm).2
    have w660186 : i = n := by omega
    exact hnS (w660186 ▸ hi)

def w716736 (f : ℕ → ℕ) : w189047 := fun j k =>
  if 0 ≤ k + kl ∧ k + kl < kl + w202795 ∧ j < f (k + kl).toNat then 1 else 0

def w101658 (U : Finset ℕ) (r l : ℕ) : w189047 := fun j k =>
  if 0 ≤ k + kl ∧ k + kl < kl + w202795 ∧ (k + kl).toNat ∈ U then ((r - (l + j) : ℕ) : ℝ≥0) / (r : ℝ≥0) else 0

def w144721 (m i : ℕ) : w189047 := fun j k =>
  if 0 ≤ k ∧ k < w202795 then ((m - i - j : ℕ) : ℝ≥0) / (5 * m : ℝ≥0)
  else if -(kl : ℤ) ≤ k ∧ k < 0 then (if j < m then 1 else 0) else 0

theorem w996055 (f : ℕ → ℕ) :
    w501028 (w539914 h η hh hη w018422 kl w202795) f = w189047.w321324 (w716736 kl w202795 f) h η := by
  funext j μ
  have hF : ∀ i, (if j < f i then ((w539914 h η hh hη w018422 kl w202795).w158275 i).indicator 1 μ else 0 : ℝ≥0) =
      (if j < f i then 1 else 0) * ((w539914 h η hh hη w018422 kl w202795).w158275 i).indicator 1 μ := by
    intro i
    split_ifs <;> simp
  have hK : (w539914 h η hh hη w018422 kl w202795).K = kl + w202795 := rfl
  simp only [w501028, w189047.w321324, w716736]
  rw [Finset.sum_congr rfl fun i _ => hF i, hK]
  by_cases hμ : 0 < μ
  · rw [if_pos hμ]
    rcases lt_or_ge (⌈Real.log (μ / h) / η⌉ - 1 + kl) 0 with hz | hz
    · rw [w904493 hh hη w018422 kl w202795 _ _ fun i _ hm => by
        have := ((w042747 hh hη w018422 kl w202795).1 hm).2
        omega]
      rw [if_neg (by omega)]
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hz
      rw [w453124 hh hη w018422 kl w202795 _ _ hμ n hn, hn]
      simp only [Finset.mem_range, Int.toNat_natCast]
      by_cases h1 : n < kl + w202795
      · rw [if_pos h1]
        by_cases h2 : j < f n
        · rw [if_pos h2, if_pos ⟨by omega, by omega, h2⟩]
        · rw [if_neg h2, if_neg fun h => h2 h.2.2]
      · rw [if_neg h1, if_neg fun h => h1 (by omega)]
  · rw [if_neg hμ]
    exact w904493 hh hη w018422 kl w202795 _ _ fun i _ hm => hμ ((w042747 hh hη w018422 kl w202795).1 hm).1

theorem w293231 (U : Finset ℕ) (r l : ℕ) :
    w176730 (w539914 h η hh hη w018422 kl w202795) U r l = w189047.w321324 (w101658 kl w202795 U r l) h η := by
  funext j μ
  have hK : (w539914 h η hh hη w018422 kl w202795).K = kl + w202795 := rfl
  have hF : ∀ i, (((r - (l + j) : ℕ) : ℝ≥0) / ((r : ℝ≥0) * ((w539914 h η hh hη w018422 kl w202795).w158275 i).indicator 1 μ) :
      ℝ≥0) = ((r - (l + j) : ℕ) : ℝ≥0) / (r : ℝ≥0) * ((w539914 h η hh hη w018422 kl w202795).w158275 i).indicator 1 μ := by
    intro i
    classical
    rw [Set.indicator_apply]
    split_ifs <;> simp
  simp only [w176730, w189047.w321324, w101658, smul_eq_mul, hK]
  rw [Finset.sum_congr rfl fun i _ => hF i]
  by_cases hμ : 0 < μ
  · rw [if_pos hμ]
    rcases lt_or_ge (⌈Real.log (μ / h) / η⌉ - 1 + kl) 0 with hz | hz
    · rw [w904493 hh hη w018422 kl w202795 _ _ fun i _ hm => by
        have := ((w042747 hh hη w018422 kl w202795).1 hm).2
        omega]
      rw [if_neg (by omega)]
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hz
      rw [w453124 hh hη w018422 kl w202795 _ (fun _ => ((r - (l + j) : ℕ) : ℝ≥0) / (r : ℝ≥0)) hμ n hn, hn]
      simp only [Finset.mem_filter, Int.toNat_natCast]
      by_cases h1 : n ∈ U ∧ n < kl + w202795
      · rw [if_pos h1, if_pos ⟨by omega, by omega, h1.1⟩]
      · rw [if_neg h1, if_neg fun h => h1 ⟨h.2.2, by omega⟩]
  · rw [if_neg hμ]
    exact w904493 hh hη w018422 kl w202795 _ _ fun i _ hm => hμ ((w042747 hh hη w018422 kl w202795).1 hm).1

theorem w474271 {κ m : ℕ} (α : w536022 κ m) :
    w715442 (w539914 h η hh hη w018422 kl w202795) kl kl w202795 α = w189047.w321324 (w144721 kl w202795 m α.2) h η := by
  funext j μ
  simp only [w715442, w189047.w321324, w144721, Nat.sub_self]
  by_cases hμ : 0 < μ
  · rw [if_pos hμ]
    rcases lt_or_ge (⌈Real.log (μ / h) / η⌉ - 1 + kl) 0 with hz | hz
    · rw [w904493 hh hη w018422 kl w202795 _ _ fun i _ hm => by
        have := ((w042747 hh hη w018422 kl w202795).1 hm).2
        omega]
      rw [if_neg (by omega), if_neg (by omega)]
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hz
      rw [w453124 hh hη w018422 kl w202795 _ _ hμ n hn]
      generalize ⌈Real.log (μ / h) / η⌉ - 1 = c at hn ⊢
      simp only [Finset.mem_Ico]
      split_ifs <;> first | rfl | (exfalso; omega)
  · rw [if_neg hμ]
    exact w904493 hh hη w018422 kl w202795 _ _ fun i _ hm => hμ ((w042747 hh hη w018422 kl w202795).1 hm).1

theorem w450600 {r : ℕ} (hr : 1 ≤ r) (l j : ℕ) (k : ℤ) :
    ((r - (l + j) : ℕ) : ℝ≥0) / (r : ℝ≥0) = v407895 r l j k := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  simp only [v407895]
  rw [← NNReal.coe_inj, NNReal.coe_div, Real.coe_toNNReal', NNReal.coe_natCast, NNReal.coe_natCast]
  rcases le_or_gt (l + j) r with h | h
  · rw [Nat.cast_sub h, max_eq_left]
    · push_cast
      rw [sub_div, div_self hr'.ne']
    · rw [sub_nonneg, div_le_one hr']
      exact_mod_cast h
  · rw [show r - (l + j) = 0 by omega, Nat.cast_zero, zero_div, max_eq_right]
    rw [sub_nonpos, le_div_iff₀ hr', one_mul]
    exact_mod_cast h.le

theorem w461116 {m : ℕ} (hm : 1 ≤ m) (w407437 : w202795 = ⌈Real.log 2 / η⌉₊) (i j : ℕ) (k : ℤ) :
    (0 ≤ k → k < w202795 → w144721 kl w202795 m i j k = v407895 m i j k / 5) ∧
      min 1 (5 * w144721 kl w202795 m i j k) = w929785 m η (-(kl : ℤ)) i j k := by
  have w157548 : ((m - i - j : ℕ) : ℝ≥0) / (5 * m : ℝ≥0) = v407895 m i j k / 5 := by
    rw [← w450600 hm i j k, Nat.sub_sub, div_div, mul_comm (5 : ℝ≥0)]
  have hK : (0 ≤ k ∧ k < (w202795 : ℤ)) ↔ (0 ≤ k ∧ k < ⌈Real.log 2 / η⌉) := by
    constructor
    · rintro ⟨h0, h1⟩
      lift k to ℕ using h0
      refine ⟨by omega, ?_⟩
      rw [Int.lt_ceil]
      have : k < ⌈Real.log 2 / η⌉₊ := by rw [← w407437]; exact_mod_cast h1
      exact_mod_cast Nat.lt_ceil.1 this
    · rintro ⟨h0, h1⟩
      lift k to ℕ using h0
      refine ⟨by omega, ?_⟩
      rw [Int.lt_ceil] at h1
      have : k < ⌈Real.log 2 / η⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast h1)
      rw [← w407437] at this
      exact_mod_cast this
  have hom : v407895 m i j k ≤ 1 := by
    simp only [v407895]
    rw [Real.toNNReal_le_one]
    have : 0 ≤ ((i : ℝ) + j) / m := by positivity
    linarith
  refine ⟨fun h0 h1 => ?_, ?_⟩
  · simp only [w144721]
    rw [if_pos ⟨h0, h1⟩, w157548]
  · simp only [w144721, w929785]
    by_cases hA : 0 ≤ k ∧ k < (w202795 : ℤ)
    · rw [if_pos hA, if_pos (hK.1 hA), w157548, mul_div_cancel₀ _ (by norm_num : (5 : ℝ≥0) ≠ 0)]
      exact min_eq_right hom
    · rw [if_neg hA, if_neg fun h => hA (hK.2 h)]
      split_ifs <;> simp

end w920300.Base
