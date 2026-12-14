module
public import P.M29757

public section

namespace w387988

open w351061

private theorem w820889 (h : w443720) (x y : ℤ) :
    w325333 (x * y) ≤ w325333 x * w325333 y := by
  unfold w325333
  rw [Int.natAbs_mul]
  exact h.1 _ _

private theorem w827949 (h : w443720) {x y : ℤ} (hxy : x ∣ y) (hy : y ≠ 0) :
    w325333 x ≤ w325333 y :=
  h.2.2.2 _ _ (Int.natAbs_dvd_natAbs.mpr hxy) (Int.natAbs_ne_zero.mpr hy)

private theorem w917946 (h : w443720) {x : ℤ} (hx : x ≠ 0) : w325333 x ≤ x.natAbs :=
  h.2.2.1 _ (Int.natAbs_pos.mpr hx)

private theorem w979715 (h : w443720) {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    w325333 ((a : ℤ) ^ n) ≤ a := by
  unfold w325333
  rw [Int.natAbs_pow, Int.natAbs_natCast]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using (h.2.2.1 1 one_pos).trans ha
  · rw [h.2.1 _ _ hn]
    exact h.2.2.1 _ ha

private theorem w091726 {x g : ℤ} (hg : g ∣ x) : x / g ∣ x :=
  ⟨g, (Int.ediv_mul_cancel hg).symm⟩

theorem w749156 : w233130 := by
  intro w062432 ε K hε hK a b n ha hb hsum
  set c : ℤ := -((a : ℤ) ^ n + b)
  set g : ℕ := Int.gcd ((a : ℤ) ^ n) b
  have w462571 : (a : ℤ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : a ≠ 0))
  have hc : c ≠ 0 := neg_ne_zero.mpr hsum
  have key := hK ((a : ℤ) ^ n) b c (by ring) w462571 hb hc
  have hga : (g : ℤ) ∣ (a : ℤ) ^ n := Int.gcd_dvd_left _ _
  have hgb : (g : ℤ) ∣ b := Int.gcd_dvd_right _ _
  have w783857 : (g : ℤ) ∣ c := (dvd_add hga hgb).neg_right
  have w017678 : g ≤ b.natAbs := Nat.gcd_le_right _ (Int.natAbs_pos.mpr hb)
  have hR : w325333 ((a : ℤ) ^ n / g * (b / g) * (c / g)) ≤
      a * b.natAbs * w325333 ((a : ℤ) ^ n + b) := by
    refine (w820889 w062432 _ _).trans (Nat.mul_le_mul ((w820889 w062432 _ _).trans
      (Nat.mul_le_mul ?_ ?_)) ?_)
    · exact (w827949 w062432 (w091726 hga) w462571).trans (w979715 w062432 (by omega) n)
    · refine (w917946 w062432 ?_).trans
        (Nat.le_of_dvd (Int.natAbs_pos.mpr hb) (Int.natAbs_dvd_natAbs.mpr (w091726 hgb)))
      exact fun h0 ↦ hb (by rw [← Int.ediv_mul_cancel hgb, h0, zero_mul])
    · refine (w827949 w062432 (w091726 w783857) hc).trans_eq ?_
      simp only [w325333, c, Int.natAbs_neg]
  have w457901 : ((b.natAbs : ℕ) : ℝ) = |(b : ℝ)| := by simp
  have hmax : (a : ℝ) ^ n ≤ ((max |(a : ℤ) ^ n| (max |b| |c|) : ℤ) : ℝ) := by
    have h : (a : ℤ) ^ n ≤ max |(a : ℤ) ^ n| (max |b| |c|) := le_max_of_le_left (le_abs_self _)
    exact_mod_cast h
  have hg' : (g : ℝ) ≤ |(b : ℝ)| := by rw [← w457901]; exact_mod_cast w017678
  have hR' : (w325333 ((a : ℤ) ^ n / g * (b / g) * (c / g)) : ℝ) ≤
      (a : ℝ) * |(b : ℝ)| * w325333 ((a : ℤ) ^ n + b) := by
    rw [← w457901]; exact_mod_cast hR
  have w541066 : 0 < K := by
    by_contra hK0
    have : K * g * (w325333 ((a : ℤ) ^ n / g * (b / g) * (c / g)) : ℝ) ^ (1 + ε) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hK0)
        (Nat.cast_nonneg _)) (by positivity)
    have : (0 : ℝ) < a ^ n := by positivity
    linarith
  refine hmax.trans (key.trans ?_)
  gcongr

end w387988
