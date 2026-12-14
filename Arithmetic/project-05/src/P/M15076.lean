import P.M42110

namespace w439130.v262029.w451509.w139836.w042895
open w439130.w000119

namespace w788431

theorem w471548 {y : ℕ} (hy : 20 ≤ y) : (y ^ 2 + 10) * (y + 1) + 1 ≤ 2 ^ y := by
  induction y, hy using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have h3 : 20 * n ^ 2 ≤ n ^ 3 := by
      have := Nat.mul_le_mul_right (n ^ 2) hn
      nlinarith [this]
    rw [h2]
    nlinarith [ih, hn, h3]

theorem w067068 (q t : ℕ) : w596753 q t = 6 * (t + 1) * (q + 1) * (7 * q + 41) := by
  simp only [w596753, w246861, v692232.w697493, v692232.w606390, v692232.w030278, v692232.w521774]
  ring

theorem w408968 (d : ℕ) {q : ℕ} (t : ℕ) (hq : 3 ≤ q) :
    w265872 q t ≤ w413758 d q t ∧ 20 ≤ w413758 d q t := by
  have hl := w067068 q t
  have h1 : 6 * q * (t + 1) ≤ 6 * (t + 1) * (q + 1) * (7 * q + 41) := by
    nlinarith [Nat.zero_le t, Nat.zero_le q]
  have h2 : 6 * 1 * 4 * 62 ≤ 6 * (t + 1) * (q + 1) * (7 * q + 41) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) (by omega)) (by omega)
  simp only [w265872, w413758, hl]
  omega

end w788431

theorem w317616 : w788431 := by
  intro d q t hq hm
  obtain ⟨hr, hy⟩ := w788431.w408968 d t hq
  set y := w413758 d q t with w198322
  have hd : d ≤ y := by simp only [w198322, w413758]; omega
  have hm' : w697623 q t ≤ 2 ^ (y + 5) := by
    rw [pow_succ] at hm
    omega
  have w117693 := w788431.w471548 hy
  have hsq : w265872 q t ^ 2 + 10 ≤ y ^ 2 + 10 := by
    have := Nat.pow_le_pow_left hr 2
    omega
  have w728137 : (w265872 q t ^ 2 + 10) * (d + 1) ≤ (y ^ 2 + 10) * (y + 1) :=
    Nat.mul_le_mul hsq (by omega)
  have w353262 : w244532 d q t ≤ 2 ^ (y + 6) := by
    have h5 : 2 ^ (y + 5) = 2 ^ y * 32 := by rw [pow_add]; norm_num
    have w911673 : 2 ^ (y + 6) = 2 ^ y * 64 := by rw [pow_add]; norm_num
    simp only [w244532]
    omega
  calc w244532 d q t ^ 4 ≤ (2 ^ (y + 6)) ^ 4 := Nat.pow_le_pow_left w353262 4
    _ = 2 ^ (4 * y + 24) := by rw [← pow_mul]; ring_nf
    _ ≤ 2 ^ (4 * y + 40) := Nat.pow_le_pow_right (by norm_num) (by omega)

end w439130.v262029.w451509.w139836.w042895
