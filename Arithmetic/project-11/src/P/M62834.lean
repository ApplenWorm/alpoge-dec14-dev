import P.M81583

section

namespace w403962.w179356.v298554
open w439130 _root_.w351061 w439130.v262029.w451509.v502029 w179356.w915357

namespace w552317

theorem w124848 (h : ℕ) {y y' : ℕ} (hy : y ≤ y') : w719260 h y ≤ w719260 h y' := by
  induction h with
  | zero => exact hy
  | succ h ih => exact Nat.pow_le_pow_right two_pos ih

theorem w169452 {y : ℕ} (hy : 0 < y) (c : ℕ) : y + c ≤ 2 ^ c * y := by
  have h : c + 1 ≤ 2 ^ c := Nat.lt_two_pow_self
  nlinarith

theorem w808776 (h y c : ℕ) : w719260 h y + c ≤ w719260 h (y + c) := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    refine (w169452 (Nat.two_pow_pos _) c).trans ?_
    rw [← pow_add, Nat.add_comm]
    exact Nat.pow_le_pow_right two_pos ih

theorem w062792 (h y c : ℕ) : 2 ^ c * w719260 (h + 1) y ≤ w719260 (h + 1) (y + c) := by
  rw [w719260, w719260, ← pow_add, Nat.add_comm]
  exact Nat.pow_le_pow_right two_pos (w808776 h y c)

theorem w531932 (N x : ℕ) : 2 ^ N * 3 ^ (w719260 4 x + 1) ≤ w719260 5 (x + 1 + (N + 2)) := by
  have h₁ := w062792 3 x 1
  have h₂ := w808776 4 (x + 1) (N + 2)
  calc 2 ^ N * 3 ^ (w719260 4 x + 1) ≤ 2 ^ N * (2 ^ 2) ^ (w719260 4 x + 1) := by gcongr; norm_num
    _ = 2 ^ (2 ^ 1 * w719260 4 x + (N + 2)) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    _ ≤ 2 ^ w719260 4 (x + 1 + (N + 2)) :=
        Nat.pow_le_pow_right two_pos ((Nat.add_le_add_right h₁ _).trans h₂)

theorem v498324 (d : ℕ) : w915357.w487323 (d - 1) + d ^ d * (d ^ 2 + 1) + 3 ≤
    2 ^ (2 * (d + 4) ^ 2) := by
  have h₁ : w915357.w487323 (d - 1) + 3 ≤ (d + 4) ^ (d + 6) := by
    have h : d - 1 + 1 + 1 ≤ d + 4 := by omega
    have h₃ : 4 ^ 3 ≤ (d + 4) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h₄ : d + 4 ≤ (d + 4) ^ 3 := Nat.le_self_pow (by norm_num) _
    have h₅ := Nat.pow_le_pow_left h 3
    calc w915357.w487323 (d - 1) + 3 ≤ 4 ^ 3 * (d + 4) ^ 3 :=
        by rw [w915357.w487323, w693281.w153122]; omega
      _ ≤ (d + 4) ^ 3 * (d + 4) ^ 3 := Nat.mul_le_mul_right _ h₃
      _ ≤ (d + 4) ^ (d + 6) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have h₂ : d ^ d * (d ^ 2 + 1) ≤ (d + 4) ^ (d + 6) :=
    calc d ^ d * (d ^ 2 + 1) ≤ (d + 4) ^ d * (d + 4) ^ 2 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) d)
            (by rw [show (d + 4) ^ 2 = d ^ 2 + 8 * d + 16 by ring]; omega)
      _ ≤ (d + 4) ^ (d + 6) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
  calc _ ≤ (d + 4) ^ (d + 6) * 2 := by omega
    _ ≤ (d + 4) ^ (d + 6) * (d + 4) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ (d + 4) ^ (2 * (d + 4)) := by rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega)
                                        (by omega)
    _ ≤ (2 ^ (d + 4)) ^ (2 * (d + 4)) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ (2 * (d + 4) ^ 2) := by rw [← pow_mul]; congr 1; ring

theorem v930255 {E F a N t : ℕ} (hE : 25 + 6 * F ≤ E) (ht : 0 < t) (ha : a ≤ 2 ^ E * (2 ^ F * t))
    (hN : N ≤ 2 ^ F) :
    10 ^ 7 * a ^ 6 + N ≤ 2 ^ (7 * E) * t ^ 6 := by
  have h₁ : 10 ^ 7 * a ^ 6 ≤ 2 ^ (24 + 6 * E + 6 * F) * t ^ 6 :=
    calc 10 ^ 7 * a ^ 6 ≤ 2 ^ 24 * (2 ^ E * (2 ^ F * t)) ^ 6 :=
          Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left ha 6)
      _ = 2 ^ (24 + 6 * E + 6 * F) * t ^ 6 := by ring
  have h₂ : N ≤ 2 ^ (24 + 6 * E + 6 * F) * t ^ 6 :=
    (hN.trans (Nat.pow_le_pow_right two_pos (by omega))).trans
        (Nat.le_mul_of_pos_right _ (pow_pos ht 6))
  calc _ ≤ 2 * (2 ^ (24 + 6 * E + 6 * F) * t ^ 6) := by omega
    _ = 2 ^ (24 + 6 * E + 6 * F + 1) * t ^ 6 := by rw [pow_succ 2]; ring
    _ ≤ 2 ^ (7 * E) * t ^ 6 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (by omega))

theorem w270761 (d g : ℕ) : w981089 (w915357.w124661 w915357.w487323
    w663581) d g ≤
    w792482 d g := by
  have hd := v498324 d
  have h₀ : (d ^ 2 + 1) * (g + 1) - 1 + 1 = (d ^ 2 + 1) * (g + 1) :=
    Nat.sub_add_cancel (Nat.mul_pos (d ^ 2).succ_pos g.succ_pos)
  have h₁ : d ^ d ≤ d ^ d * (d ^ 2 + 1) := Nat.le_mul_of_pos_right _ (by positivity)
  rw [w981089, w915357.w124661, w663581, w792482, h₀]
  refine (w531932 _ _).trans (w124848 5 ?_)
  rw [Nat.add_assoc]
  refine v930255 (F := 2 * (d + 4) ^ 2) ?_ g.succ_pos (Nat.mul_le_mul ?_ ?_) (by omega)
  · have h : 4 ^ 2 ≤ (d + 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    rw [show (d + 4) ^ 4 = (d + 4) ^ 2 * (d + 4) ^ 2 by ring]
    nlinarith
  · exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left (by omega) 4)
  · refine le_trans ?_ (Nat.mul_le_mul_right (g + 1) hd)
    rw [← Nat.mul_assoc]
    generalize d ^ d * (d ^ 2 + 1) = A
    generalize w915357.w487323 (d - 1) = c
    have h : A * (g + 1) - 1 ≤ A * (g + 1) := Nat.sub_le _ _
    nlinarith [Nat.zero_le (c * g)]

theorem w637244 (d l g : ℕ) : w303549 w792482 d l g ≤
    w792482 ((d + 1) * l) g := by
  have mono : ∀ j ∈ Finset.range (l + 1), w792482 (d * j) g ≤ w792482 (d * l) g :=
      fun j hj => by
    have hj := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    exact w124848 5 (by gcongr)
  have hl : l + 1 ≤ 2 ^ l := Nat.lt_two_pow_self
  have h₁ : l ^ l * l * (l + 1) ≤ 2 ^ (l * (l + 2)) := by
    rw [pow_mul, pow_succ, pow_succ]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) l) (by omega)) hl
  have h₂ : l * (l + 2) + 7 * (d * l + 4) ^ 4 ≤ 7 * ((d + 1) * l + 4) ^ 4 := by
    have h : (d * l + 4) ^ 2 + l * (l + 2) ≤ ((d + 1) * l + 4) ^ 2 := by
      nlinarith [Nat.zero_le (d * l * l)]
    have h' := Nat.pow_le_pow_left h 2
    have h₀ : 1 ≤ (d * l + 4) ^ 2 := Nat.one_le_pow _ _ (by omega)
    rw [← pow_mul] at h'
    rw [show (d * l + 4) ^ 4 = ((d * l + 4) ^ 2) ^ 2 by ring]
    generalize (d * l + 4) ^ 2 = u at h' h₀
    generalize l * (l + 2) = t at h'
    have h₃ : t ≤ u * t := Nat.le_mul_of_pos_left t h₀
    rw [show (u + t) ^ 2 = u ^ 2 + 2 * (u * t) + t ^ 2 by ring, show 2 * 2 = 4 from rfl] at h'
    omega
  calc w303549 w792482 d l g ≤ l ^ l * l * ((l + 1) * w792482 (d * l) g) :=
        Nat.mul_le_mul_left _ ((Finset.sum_le_card_nsmul _ _ _ mono).trans (by simp))
    _ ≤ 2 ^ (l * (l + 2)) * w792482 (d * l) g := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ h₁
    _ ≤ w792482 ((d + 1) * l) g := by
        refine (w062792 4 _ _).trans
            (w124848 5 ((w169452 (by positivity) _).trans ?_))
        rw [← Nat.mul_assoc, ← pow_add]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos h₂)

end w552317

theorem w642273 : w552317 := ⟨w552317.w270761, w552317.w637244⟩

end w403962.w179356.v298554
