import P.M98170

namespace w439130.w611278

open w960567

private theorem w399815 (a b : ℕ) : Nat.lcm a b ≤ a * b := by
  rcases Nat.eq_zero_or_pos (a * b) with h | h
  · rcases Nat.mul_eq_zero.mp h with rfl | rfl <;> simp
  · exact Nat.le_of_dvd h (Nat.lcm_dvd (Nat.dvd_mul_right a b) (Nat.dvd_mul_left b a))

private theorem w774662 (A b b' f n o j : ℕ) (hA : 512 ≤ A) (hb : b ≤ A)
    (hb' : b' ≤ A) (hf : f ≤ A) (hn : n ≤ A) (ho : o ≤ A) (hj : j ≤ A) :
    4 * (2 * Nat.lcm 4 (Nat.lcm (f * (2 * max b 1) * (4 * max b' 1)) (Nat.lcm (2 * n) (2 * 2)))) *
        (2 * max b 1) * (2 * n * 4 * 12) * (4 * max b' 1 * (2 * n * 4)) *
        (f * (2 * max b 1) * (4 * max b' 1)) * o * j ≤ A ^ 19 := by
  have hmb : max b 1 ≤ A := max_le hb (by omega)
  have w816919 : max b' 1 ≤ A := max_le hb' (by omega)
  have w840206 : Nat.lcm 4 (Nat.lcm (f * (2 * max b 1) * (4 * max b' 1)) (Nat.lcm (2 * n) (2 * 2)))
      ≤ 4 * ((f * (2 * max b 1) * (4 * max b' 1)) * (2 * n * (2 * 2))) :=
    (w399815 _ _).trans (Nat.mul_le_mul_left _ ((w399815 _ _).trans
      (Nat.mul_le_mul_left _ (w399815 _ _))))
  have hc : 100663296 ≤ A ^ 6 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left hA 6)
  calc 4 * (2 * Nat.lcm 4 (Nat.lcm (f * (2 * max b 1) * (4 * max b' 1))
          (Nat.lcm (2 * n) (2 * 2)))) *
        (2 * max b 1) * (2 * n * 4 * 12) * (4 * max b' 1 * (2 * n * 4)) *
        (f * (2 * max b 1) * (4 * max b' 1)) * o * j
      ≤ 4 * (2 * (4 * ((f * (2 * max b 1) * (4 * max b' 1)) * (2 * n * (2 * 2))))) *
        (2 * max b 1) * (2 * n * 4 * 12) * (4 * max b' 1 * (2 * n * 4)) *
        (f * (2 * max b 1) * (4 * max b' 1)) * o * j := by gcongr
    _ ≤ 4 * (2 * (4 * ((A * (2 * A) * (4 * A)) * (2 * A * (2 * 2))))) *
        (2 * A) * (2 * A * 4 * 12) * (4 * A * (2 * A * 4)) *
        (A * (2 * A) * (4 * A)) * A * A := by gcongr
    _ = 100663296 * A ^ 13 := by ring
    _ ≤ A ^ 6 * A ^ 13 := Nat.mul_le_mul_right _ hc
    _ = A ^ 19 := by ring

theorem w592759 : w215417 := by
  intro w098009 w462571 hz w613870 hframe r k m w856118 w387013 hr hm w270582 w162880 g
  have w848249 : ack 4 (g + 5) ≤ w945811 r g := ack_mono_left (g + 5) hr
  have hA : 512 ≤ w945811 r g :=
    le_trans (by norm_num)
      ((w098009 0).trans ((ack_mono_right 4 (by omega : 0 + 5 ≤ g + 5)).trans w848249))
  calc w599278 k m w533921 w074033
          (fun g => w119285 g (w234762 g)) (fun _ => 4) (fun _ => 12) w856118 w387013 g
      ≤ w945811 r g ^ 19 :=
        w774662 _ _ _ _ _ _ _ hA ((hz g).trans w848249) ((w613870 g).trans w848249)
          ((hframe g).trans w848249) (hm g) (w270582 g) (w162880 g)
    _ ≤ w945811 r g ^ 2 ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    _ ≤ w945811 (r + 15) g := w462571 r (g + 5) (w945811 r g) 5 le_rfl

end w439130.w611278

