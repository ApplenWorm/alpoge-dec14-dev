import P.M87777
import P.M19127
import P.M88990

open scoped NNReal
noncomputable section
namespace w439130.E.v307400
open w357961 w357961.v746865 w903466

theorem w112090 {L : Type*} [w694147 L] (u v : w560912 L) : u.w219048 ⊞₂ v.w219048 = (u ⊞₂ v).w219048 := by
  rw [w560912.w219048, w560912.w219048, w560912.w219048, w560912.w861523, w903466.w661912, w560912.w861523, w903466.w661912,
    w560912.w028171, w560912.w115079, neg_add_rev]

theorem w284519 {W B I T N : ℝ} (hN : 0 < N)
    (h : B ^ 2 = (N * W) ^ 2 + T ^ 2 + 2 * (N * I)) :
    W * B ≤ N * W ^ 2 + I + T ^ 2 / (2 * N) := by
  have key : N * (W * B) ≤ N * (N * W ^ 2 + I + T ^ 2 / (2 * N)) := by
    have e : N * (T ^ 2 / (2 * N)) = T ^ 2 / 2 := by field_simp
    rw [mul_add, mul_add, e]
    nlinarith [sq_nonneg (N * W - B)]
  exact le_of_mul_le_mul_left key hN

theorem w836795 : v511044 := by
  intro A d q w Θ R N m w665339 w257789 hw hΘ hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hvol : (A.pl q).w907786 ((A.pl q).v885041 (m • w)) = 0 := ((A.pl q).w453492 (m • w) (m • w)).2.1
  have w383109 : w510657 ((N : ℝ≥0) • w) 1 ((N * R : ℕ) : ℝ) := w438137.2 (by simpa using hw.smul N)
  have mΘ : w510657 Θ 1 ((N * R : ℕ) : ℝ) :=
    (w438137.2 hΘ).w336688 (by exact_mod_cast Nat.le_mul_of_pos_left R hN)
  have hcol := d.w456809 one_pos (w665339.smul _) w257789 w383109 mΘ q _ hvol
  have h1 := ((A.pl q).w429547 ((N : ℝ≥0) • w) (m • w)).1
  rw [w560912.w500733, w560912.w500733, w335579, w206583] at h1
  have h2 := (abs_le.1 ((A.pl q).w459121 ((N : ℝ≥0) • w ⊞₂ Θ) ((A.pl q).v885041 (m • w)))).2
  rw [(A.pl q).w128974, w560912.w500733, w889675] at h2
  have h3 := (A.pl q).w110835 m 0 Θ ((A.pl q).v885041 (m • w))
  rw [w560912.w352774] at h3
  have hsq := w909958 ((N : ℝ≥0) • w.w219048) Θ.w219048
  rw [← w560912.w500733, w112090, w560912.w500733, w889675, w126598] at hsq
  simp only [NNReal.coe_natCast] at h1 hsq
  have w284907 := w284519 (W := w225675 w.w219048) (B := w225675 ((N : ℝ≥0) • w ⊞₂ Θ).w219048)
      (I := w530770 w.w219048 Θ.w219048)
    (T := w225675 Θ.w219048) hN' hsq
  unfold v811181
  rw [h3, w560912.w500733, w560912.w500733, w335579]
  have hm : (0 : ℝ) ≤ m := m.2
  have hb : (A.pl q).b Θ ((A.pl q).v885041 (m • w)) ≤ A.v345744 q ((N : ℝ≥0) • w) Θ
      + m * w225675 w.w219048 * w225675 ((N : ℝ≥0) • w ⊞₂ Θ).w219048 - N * m * w225675 w.w219048 ^ 2 := by
    nlinarith
  have w304552 := mul_le_mul_of_nonneg_left w284907 (mul_nonneg hm hm)
  have := mul_le_mul_of_nonneg_left hb hm
  have e : (m : ℝ) * (m * w225675 Θ.w219048 ^ 2 / (2 * N)) = m * m * (w225675 Θ.w219048 ^ 2 / (2 * N)) := by ring
  rw [mul_add, e]
  linarith

end w439130.E.v307400
