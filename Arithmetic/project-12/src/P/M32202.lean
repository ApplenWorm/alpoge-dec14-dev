import P.M76983
import P.M37524

noncomputable section
namespace w439130.w208215
open Classical w439130.w469703 w439130.w057554

theorem w936611 : w365633 := by
  rintro - K F _ _ _ _ _ _ D a la h2 hR ⟨u, c, hu, u0, u1, c1, w895170⟩ ⟨d1, d2⟩
  haveI := hR.w795022
  obtain ⟨C, hx, hz, -⟩ := hR.v627290 h2
  have w507285 := C.w507285
  have w858857 := C.w858857
  obtain ⟨m, cm, hm⟩ := (w915899.v284890 2 : w915899 (2 : w321541 K (a 1))).v485831 four_pos
  have nm : v836415 (1 / 4) = o153732 m := (pow_left_inj₀ (w833992 _).le (w267802 _) four_ne_zero).1 (by
    rw [w981861 _ 4 1 (by norm_num), ← w627039, hm, C.w570428, pow_one])
  obtain ⟨k, w568829, w183657⟩ := cm.val
  rw [nm, w183657, w233073, ← hz] at d1
  rw [nm, w183657, w776876, ← hx] at d2
  replace d1 : o153732 (C.z - 1) ≤ o153732 m := d1.v885041.trans w183657.ge
  replace d2 : o153732 (C.x - v594492 K (a 1)) ≤ o153732 m := d2.v885041.trans w183657.ge
  obtain ⟨s, hs, -, w648733⟩ := cm.v375454 d1
  obtain ⟨r, hr, -, w779923⟩ := cm.v375454 d2
  replace w648733 := w648733 1 (by gg)
  replace w779923 := w779923 1 (by gg)
  have N : w536022 C m 1 s (r - s) :=
    ⟨cm, w915899.v122109, w648733, by gg, by linear_combination hs, by linear_combination hr, by linear_combination -hm⟩
  have h1 := N.v395425 w779923
  have p0 : 0 < ‖k‖ := (w949011 N.w310890).trans_eq w183657
  have w450000 : algebraMap K F k ≠ 0 := (map_ne_zero _).2 (norm_pos_iff.1 p0)
  have w916319 : ∀ x : K, u (algebraMap K F x) ≤ 1 := fun x => by simpa using w176095.c (t := a 1) x u hu
  have e1 : a 0 - a 1 = algebraMap K F k * r := by rw [← hx, ← w568829]; exact congrArg Subtype.val hr
  have h3 : u (r - algebraMap K F (-c / k)) < 1 := by
    have := mul_lt_one_of_lt_of_le (u.map_sub_lt u0 u1) (w916319 k⁻¹)
    rw [← map_mul] at this
    convert this using 2
    rw [map_div₀, map_neg, map_inv₀]
    field_simp
    linear_combination -e1
  have h4 : u ((r : F) ^ 2 + r * a 1 - algebraMap K F (-c / k * (-c / k + c))) < 1 := by
    have w747348 : u (r : F) ≤ 1 := by simpa using u.map_add_le h3.le (w916319 (-c / k))
    have w583709 := mul_lt_one_of_lt_of_le h3 (u.map_add_le (u.map_add_le w747348 (w916319 (-c / k))) (w916319 c))
    have w462446 := mul_lt_one_of_lt_of_le u1 w747348
    rw [← map_mul] at w583709 w462446
    convert u.map_add_lt w583709 w462446 using 2
    rw [map_mul, map_add]; ring
  have g2 : w354531 2 (r ^ 2 + r * v594492 K (a 1)) := by gg
  have h5 := (C.spec.val 2 _ _ u c _ g2 (w267802 _) (w351345 le_rfl) hu u1 w895170 h4).trans_lt h1
  have w456038 : ‖k‖ < 1 := lt_of_pow_lt_pow_left₀ 4 zero_le_one (by rw [← w183657, ← w627039, hm, C.w570428]; norm_num)
  have w747348 : 1 ≤ ‖c / k‖ := by rw [norm_div, one_le_div p0, ← w183657, ← nm]; exact c1
  have w583709 : 1 ≤ ‖1 - k‖ := le_of_not_gt fun b => by
    have := IsUltrametricDist.norm_add_le_max (1 - k) k
    rw [sub_add_cancel, norm_one] at this
    exact this.not_gt (max_lt b w456038)
  rw [show -c / k * (-c / k + c) = c / k * (c / k * (1 - k)) by
    have := norm_pos_iff.1 p0
    field_simp; ring, norm_mul, norm_mul] at h5
  exact h5.not_ge (one_le_mul_of_one_le_of_one_le w747348 (one_le_mul_of_one_le_of_one_le w747348 w583709))

end w439130.w208215
