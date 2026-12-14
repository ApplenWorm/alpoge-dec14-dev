module
public import P.M44073

public section

namespace w387988

open w351061

private lemma w274144 {ε K : ℝ} (h : w481361 ε K) {x y z : ℤ} (hx : x ≠ 0)
    (hy : y ≠ 0) (hz : z ≠ 0) (hxyz : x + y = z) (hcop : Int.gcd x y = 1) :
    ((max (max |x| |y|) |z| : ℤ) : ℝ) ≤ K * (w856042 (x * y * z).natAbs : ℝ) ^ (1 + ε) := by
  have hu : 0 < x.natAbs := Int.natAbs_pos.mpr hx
  have w573381 : 0 < y.natAbs := Int.natAbs_pos.mpr hy
  have hw : 0 < z.natAbs := Int.natAbs_pos.mpr hz
  have huv : Nat.Coprime x.natAbs y.natAbs := hcop
  have hsum : x.natAbs + y.natAbs = z.natAbs ∨ y.natAbs + z.natAbs = x.natAbs ∨
      x.natAbs + z.natAbs = y.natAbs := by omega
  rw [Int.natAbs_mul, Int.natAbs_mul, ← Int.natCast_natAbs x, ← Int.natCast_natAbs y,
    ← Int.natCast_natAbs z]
  generalize x.natAbs = u at *
  generalize y.natAbs = v at *
  generalize z.natAbs = w at *
  rcases hsum with rfl | rfl | rfl
  · have hm : max (max (u : ℤ) v) ((u + v : ℕ) : ℤ) = ((u + v : ℕ) : ℤ) := by omega
    rw [hm, Int.cast_natCast]
    exact h u v (u + v) hu w573381 huv rfl
  · have hm : max (max ((v + w : ℕ) : ℤ) v) (w : ℤ) = ((v + w : ℕ) : ℤ) := by omega
    rw [hm, Int.cast_natCast, show (v + w) * v * w = v * w * (v + w) by ring]
    exact h v w (v + w) w573381 hw (by simpa using huv.symm) rfl
  · have hm : max (max (u : ℤ) ((u + w : ℕ) : ℤ)) (w : ℤ) = ((u + w : ℕ) : ℤ) := by
      omega
    rw [hm, Int.cast_natCast, show u * (u + w) * w = u * w * (u + w) by ring]
    exact h u w (u + w) hu hw (by simpa using huv) rfl

theorem w751923 : w129370 := by
  intro ε K h a b c ha hb hc habc
  have w453817 : 0 < Int.gcd a b := Int.gcd_pos_of_ne_zero_left b ha
  have hcop := Int.gcd_div_gcd_div_gcd w453817
  have hga : (Int.gcd a b : ℤ) ∣ a := Int.gcd_dvd_left a b
  have hgb : (Int.gcd a b : ℤ) ∣ b := Int.gcd_dvd_right a b
  generalize Int.gcd a b = g at *
  obtain ⟨a', rfl⟩ := hga
  obtain ⟨b', rfl⟩ := hgb
  subst habc
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast w453817.ne'
  rw [← mul_add] at hc ⊢
  simp only [Int.mul_ediv_cancel_left _ hg0] at hcop ⊢
  have key := w274144 h (right_ne_zero_of_mul ha) (right_ne_zero_of_mul hb)
    (right_ne_zero_of_mul hc) rfl hcop
  have hm : max (max |(g : ℤ) * a'| |(g : ℤ) * b'|) |(g : ℤ) * (a' + b')| =
      (g : ℤ) * max (max |a'| |b'|) |a' + b'| := by
    simp only [abs_mul, Nat.abs_cast, mul_max_of_nonneg _ _ (Nat.cast_nonneg (α := ℤ) g)]
  rw [hm, Int.cast_mul, Int.cast_natCast, mul_assoc]
  exact mul_le_mul_of_nonneg_left key (Nat.cast_nonneg g) |>.trans_eq (by ring)

end w387988
