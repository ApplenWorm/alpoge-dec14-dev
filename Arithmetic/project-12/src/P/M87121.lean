import P.M95196
import P.M42853

noncomputable section
namespace w439130.w208215
open Classical w439130.w469703 w439130.w057554

theorem w611913 : v783589 fun K _ _ _ _ D a la => w131981 D a la → w728443 D a la → w623087 K a (v836415 (1 / 2)) →
    w623087 K a (v836415 (7 / 4)) := by
  rintro K F _ _ _ _ _ _ D a la h2 hR ⟨⟨v, v1, v2, v3⟩, ⟨s, hs⟩, ⟨k, k', hβ⟩, j, hj⟩ ⟨⟨k₁, x₁, w087246, w105579, w358612⟩, k₂, x₂, w862949, w343697, w330112⟩
  haveI := hR.w795022
  obtain ⟨C, hx, hz, hp, -⟩ := hR.v627290 h2
  have w507285 := C.w507285
  have w858857 := C.w858857
  obtain ⟨R₀, -⟩ := C.red [] trivial
  have le : ∀ {g : F} {q : ℝ}, Le K (a 1) g (v836415 q) → v885041 K (a 1) g ≤ v836415 q := fun h =>
    (h.w249270 h2).trans (max_le le_rfl (w833992 _).le)
  have l1 : ∀ q : ℝ, 0 ≤ q → v836415 q ≤ 1 := fun q h => Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 h)
  have lift : ∀ c : K, ‖c‖ ≤ 1 → ∃ g : w321541 K (a 1), w915899 g ∧ (g : F) = algebraMap K F c ∧ o153732 g = ‖c‖ :=
    fun c h => ⟨w484959 c h, w210522 _ _, rfl, w217305 _ _⟩
  have two : ((2 : w321541 K (a 1)) : F) = 2 := map_ofNat (w321541 K (a 1)).subtype 2
  have w022064 : ∀ (c : K) (n : ℕ), n ≠ 0 → ‖c ^ n - 2‖ < 1 / 2 → ∃ g : w321541 K (a 1), w915899 g ∧ (g : F) = algebraMap K F c ∧
      o153732 g = ‖c‖ ∧ o153732 (g ^ n - 2) < o153732 (2 : w321541 K (a 1)) := fun c n hn h => by
    have := IsUltrametricDist.norm_add_le_max (c ^ n - 2) 2
    rw [sub_add_cancel, norm_pow, h2] at this
    obtain ⟨g, a1, a2, a3⟩ := lift c ((pow_le_one_iff_of_nonneg (norm_nonneg _) hn).1
      (this.trans (max_le (h.le.trans (by norm_num)) (by norm_num))))
    refine ⟨g, a1, a2, a3, ?_⟩
    rw [← w458825 (t := a 1), map_sub, map_pow, map_ofNat, ← a2, ← two] at h
    rw [C.w570428]; exact h
  have un : ∀ c : K, ‖c - 1‖ < 1 → ∃ g : w321541 K (a 1), w915899 g ∧ (g : F) = algebraMap K F c ∧ o153732 (g - 1) < 1 := fun c h => by
    have := IsUltrametricDist.norm_add_le_max (c - 1) 1
    rw [sub_add_cancel, norm_one] at this
    obtain ⟨g, a1, a2, -⟩ := lift c (this.trans (max_le h.le le_rfl))
    rw [← w458825 (t := a 1), map_sub, map_one, ← a2] at h
    exact ⟨g, a1, a2, h⟩
  obtain ⟨ω, w923813, hω⟩ := (w915899.v284890 2 : w915899 (2 : w321541 K (a 1))).v485831 (n := 16) (by norm_num)
  have f1 : o153732 ω ^ 16 = 1 / 2 := by rw [← w627039, hω, C.w570428]
  obtain ⟨al, w789970⟩ : ∃ al, al = ω ^ 4 := ⟨_, rfl⟩
  have w032096 : w915899 al := w789970 ▸ w923813.pow 4
  have w560602 : al ^ 4 = 2 := by rw [w789970, ← hω]; ring
  have w601785 : ∀ (q : ℝ) (m : ℕ), q * (16 : ℕ) = (4 * m : ℕ) → v836415 q = o153732 (al ^ m) := fun q m e => by
    rw [w789970, ← pow_mul, w627039, w668241 (w267802 _) f1 q _ e]
  have a0 : al ≠ 0 := by rintro rfl; exact C.w185156 (by simpa using w560602.symm)
  have w425014 : ∀ (R : v035323 K (a 1)) w, R.ρ w al = 0 := fun R w => pow_eq_zero_iff four_ne_zero |>.1 (by
    rw [← map_pow, w560602, map_ofNat, (R.G w).two])
  have fr : ∀ {g : w321541 K (a 1)}, w915899 g → o153732 (g ^ 4 - 2) < o153732 (2 : w321541 K (a 1)) → ∃ p, w915899 p ∧ g = al * p ∧
      ∀ (R : v035323 K (a 1)) w, R.ρ w p = 1 := fun {g} cg h => by
    obtain ⟨p, rfl, cp, -⟩ := w032096.v375454 (w349968 four_ne_zero ((w369974 h).trans (congrArg o153732 w560602.symm)).le)
    refine ⟨p, cp cg, rfl, fun R w => v035323.v254319 (R.G w) 2 _ 1 ?_⟩
    have := R.z ((w915899.v284890 2).w815567 (g := p ^ 4 - 1) ((congrArg o153732 (by linear_combination -p ^ 4 * w560602)).trans_lt h)) w
    rw [map_sub, map_pow, map_one] at this
    linear_combination this
  obtain ⟨μ, w125023, w371007, w955580, w844132⟩ := w022064 v 8 (by norm_num) v1
  replace w844132 := w369974 w844132
  have hμ : o153732 μ < 1 := lt_of_pow_lt_pow_left₀ 8 zero_le_one (by rw [← w627039, w844132, C.w570428]; norm_num)
  have w310890 : μ ≠ 0 := by rintro rfl; exact (w949011 C.w185156).ne (by simpa [w652520] using w844132)
  rw [← w955580, ← w371007, w233073, ← hz] at v2
  rw [← w955580, ← w371007, w776876, ← hx] at v3
  replace v2 : o153732 (C.z - 1 - μ * (1 + v594492 K (a 1))) < o153732 μ := v2.v885041 h2 (w949011 w310890)
  replace v3 : o153732 (C.x - v594492 K (a 1) - μ * (1 + v594492 K (a 1))) < o153732 μ := v3.v885041 h2 (w949011 w310890)
  have m1 : o153732 (C.z - 1) ≤ o153732 μ := (congrArg o153732 (by ring)).trans_le (w317951 v2.le (w597236 μ (1 + v594492 K (a 1))))
  have w066881 : o153732 (C.x - v594492 K (a 1)) ≤ o153732 μ := (congrArg o153732 (by ring)).trans_le (w317951 v3.le (w597236 μ (1 + v594492 K (a 1))))
  have w894543 : o153732 (2 : w321541 K (a 1)) < o153732 (μ ^ 4) := w844132.symm.trans_lt ((congrArg o153732 (by ring)).trans_lt
    ((w125023.pow 4).v269580 (pow_ne_zero 4 w310890) ((w597236 μ (μ ^ 3)).trans_lt hμ)))
  obtain ⟨φ, b, δ, N⟩ := C.v558972 w125023 w894543.le m1 w066881
  have hφ : o153732 (φ ^ 4) < 1 := (w003788 (g := 1) (by
    rw [one_pow, w276962, ← pow_mul]; exact (w125023.pow 4).w815567 ((congrArg o153732 N.two.symm).trans_lt w894543))).trans_eq w276962
  have w949345 : ∀ (R : v035323 K (a 1)) w, R.ρ w C.x = R.T w := fun R w => by
    have := R.z (w066881.trans_lt hμ) w; rwa [map_sub, sub_eq_zero] at this
  have w744206 : ∀ (R : v035323 K (a 1)) w, R.ρ w C.z = 1 := fun R w => by
    have := R.z (m1.trans_lt hμ) w; rwa [map_sub, map_one, sub_eq_zero] at this
  have sep : ∀ (n : ℕ) (R : v035323 K (a 1)) w, ∀ x ∈ (R.G w).C, ∀ y ∈ (R.G w).C, x * R.T w ^ (n + 1) + y = 0 →
      x = 0 ∧ y = 0 := fun n R w x hx y hy e => by
    obtain ⟨w747348, w583709⟩ := w265480.zero' (R.w225942 w) hy ((w265480.H.v337716 hx).mul (w265480.H.v594492.pow n)) (by c2 (R.G w).two, e)
    exact ⟨(mul_eq_zero.1 w583709).resolve_right (pow_ne_zero n (w265480.w108912 (R.w225942 w))), w747348⟩
  rw [← hz] at hβ
  replace hβ := le hβ
  have w183657 : ∀ i, ‖![k, k'] i‖ ≤ 1 := fun i => (v010477 R₀ ![v594492 K (a 1) ^ 8, 1] R₀.root (fun c hc e => by
    rw [Fin.sum_univ_two] at e
    exact Fin.forall_fin_two.2 (sep 7 R₀ _ _ (hc 0) _ (hc 1) (by simpa using e))) ![k, k'] i).trans (by
      rw [Fin.sum_univ_two]
      refine (congrArg (v885041 K (a 1)) ?_).trans_le (w582664 (w240676 (C.z ^ 8)) (hβ.trans (l1 _ (by norm_num))))
      show algebraMap K F k * a 1 ^ 8 + algebraMap K F k' * 1 = (C.z : F) ^ 8 - _
      ring)
  obtain ⟨κ, w380176, w977435, -⟩ := lift k (w183657 0)
  obtain ⟨κ', w377770, w587968, -⟩ := lift k' (w183657 1)
  rw [← hp, ← hx, ← hz] at hj
  replace hj := le hj
  obtain ⟨j₀, w391106, w626790, -⟩ := lift j (by
    have w583709 := w582664 (w240676 C.p) (hj.trans (l1 _ (by norm_num)))
    have w462446 : v885041 K (a 1) ((C.x : F) * C.z) = 1 := ((congrArg o153732 (mul_one (C.x * C.z)).symm).trans (C.v959090 fun R v => by
      rw [map_mul, w949345, w744206, mul_one]; exact w265480.w108912 (R.w225942 v))).trans w276962
    rwa [sub_sub_cancel, mul_assoc, w504797, w462446, mul_one] at w583709)
  rw [← w977435, ← w587968] at hβ
  rw [← w626790] at hj
  have w211120 := C.v527420 w391106 w380176 w377770 hβ hj
  rw [w601785 (13 / 4) 13 (by norm_num)] at w211120
  replace hj : o153732 (C.p - j₀ * C.x * C.z) < o153732 (2 : w321541 K (a 1)) := (hj.trans_eq (w601785 _ 6 (by norm_num))).trans_lt
    ((congrArg o153732 (by linear_combination al ^ 2 * w560602)).trans_lt ((w915899.v284890 2).v269580 (g := al * al) C.w185156
      ((R₀.ker _).2 fun w => by rw [map_mul, w425014, zero_mul])))
  obtain ⟨K₁, c1, e1, u1⟩ := un k₁ w087246
  obtain ⟨K₂, w915672, e2, w780697⟩ := un k₂ w862949
  obtain ⟨X₁, w905775, w694113, -, w991243⟩ := w022064 x₁ 4 (by norm_num) w105579
  obtain ⟨X₂, w383179, w033666, -, u4⟩ := w022064 x₂ 4 (by norm_num) w343697
  obtain ⟨p, cp, rfl, w460362⟩ := fr w905775 w991243
  obtain ⟨q, w729349, rfl, w039537⟩ := fr w383179 u4
  rw [← hx, ← hz, ← e1, ← w694113] at w358612
  rw [← hx, ← hz, ← e2, ← w033666] at w330112
  replace w358612 : o153732 (C.x ^ 2 + K₁ * v594492 K (a 1) ^ 2 - al * p * C.z) ≤ o153732 (al ^ 2) :=
    (le w358612).trans_eq (w601785 _ 2 (by norm_num))
  replace w330112 : o153732 (C.z ^ 2 + K₂ * 1 ^ 2 - al * q * (C.x * v594492 K (a 1))) ≤ o153732 (al ^ 2) :=
    (le w330112).trans_eq (w601785 _ 2 (by norm_num))
  obtain ⟨r, hr, -, w779923⟩ := (w032096.pow 2).v375454 w358612
  obtain ⟨s', hs', -, w648733⟩ := (w032096.pow 2).v375454 w330112
  replace w779923 := w779923 2 (by gg)
  replace w648733 := w648733 2 (by gg)
  obtain ⟨d1, d2, w141647, w738066, -, -, w802905⟩ := C.w728362 (f := v594492 K (a 1) ^ 2) (f' := C.z) (by gg) (by gg)
    (fun R w x hx y hy e => sep 1 R w x hx y hy (by rwa [map_pow, w744206, mul_one] at e)) w779923
  obtain ⟨d3, w485701, w794062, w362223, -, -, w538570⟩ := C.w728362 (f := 1) (f' := C.x * v594492 K (a 1)) (by gg) (by gg)
    (fun R w x hx y hy e => (sep 1 R w y hy x hx (by
      rw [map_one, map_mul, w949345] at e; linear_combination e)).symm) w648733
  have r1 : ∀ {g : w321541 K (a 1)} (d : w321541 K (a 1)), o153732 (g - 1) < 1 → ∀ (R : v035323 K (a 1)) w, R.ρ w (g - al ^ 2 * d) = 1 :=
    fun d h R w => by
      have := R.z h w
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this ⊢
      rw [w425014]; linear_combination this
  have r2 : ∀ {g : w321541 K (a 1)} (d : w321541 K (a 1)), (∀ (R : v035323 K (a 1)) w, R.ρ w g = 1) →
      ∀ (R : v035323 K (a 1)) w, R.ρ w (g + al * d) = 1 := fun d h R w => by rw [map_add, map_mul, h, w425014, zero_mul, add_zero]
  have h7 := hs.v885041 h2 one_pos
  have M : w387038 C al (p + al * d2) (q + al * w485701) (K₁ - al ^ 2 * d1) (K₂ - al ^ 2 * d3)
      (r - (d1 * v594492 K (a 1) ^ 2 + d2 * C.z)) (s' - (d3 * 1 + w485701 * (C.x * v594492 K (a 1)))) j₀ :=
    ⟨w032096, by cn, by cn, by cn, by cn, w391106, w560602, fun R w => ⟨r2 _ w460362 R w, r2 _ w039537 R w, r1 _ u1 R w, r1 _ w780697 R w, (by
      have w747348 := R.z (hj.trans (by rw [C.w570428]; norm_num)) w
      have w583709 := R.z C.speed w
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at w747348 w583709
      rw [w949345, w744206] at w747348 w583709
      exact mul_right_cancel₀ (w265480.w108912 (R.w225942 w)) (by linear_combination w583709 - w747348)), w949345 R w, w744206 R w, w425014 R w⟩,
    by gg, by gg, by linear_combination hr, by linear_combination hs', w211120.1, w211120.2,
    fun L π S y₀ y₁ hL w283166 hπ w586492 g1 e => by
      have gp := C.gp
      refine C.w247121 L μ π _ (j₀ * y₀ - v594492 K (a 1) * C.p) (j₀ * y₁ + C.p) hL w283166 w894543.le m1 w066881
        (((w915899.v284890 2).v269580 C.w185156 ((congrArg o153732 (pow_two μ)).trans_lt ((w597236 _ _).trans_lt hμ))).trans_le hπ)
        (by gg) (by gg) (((congrArg o153732 (by rw [e]; ring)).trans_le (N.w998640 j₀)).trans_lt
        ((max_lt (((w125023.pow 8).v269580 (pow_ne_zero 8 w310890) hφ).trans_eq w844132) hj).trans_le hπ)),
    ⟨⟨s, (pow_le_one_iff_of_nonneg (w625462 _) two_ne_zero).1 (by rw [← w054214]; simpa using ad h7.le w746692)⟩, h7⟩,
    w802905, w538570⟩
  have fin : ∀ {k p x y z r : w321541 K (a 1)}, w915899 k → w915899 p → (∀ w, R₀.ρ w k = 1) → (∀ w, R₀.ρ w p = 1) →
      x ^ 2 + k * y ^ 2 - al * p * z = al ^ 2 * r → o153732 r ≤ o153732 (al ^ 5) → w483981 K (a 1) (x : F) y z (v836415 (7 / 4)) := by
    rintro k p x y z r ⟨k₀, w568829⟩ cp w747348 w583709 e w462446
    obtain ⟨c, w382967⟩ := w032096.mul cp
    refine ⟨k₀, c, ?_, ?_, w351345 ?_⟩
    · rw [← w458825 (t := a 1), map_sub, map_one, ← w568829]
      exact (R₀.ker (k - 1)).2 fun w => by rw [map_sub, w747348, map_one, sub_self]
    · rw [← w458825 (t := a 1), map_sub, map_pow, map_ofNat, ← w382967, ← two, ← C.w570428]
      exact (congrArg o153732 (show (al * p) ^ 4 - 2 = 2 * (p ^ 4 - 1) by linear_combination p ^ 4 * w560602)).trans_lt
        ((w915899.v284890 2).v269580 C.w185156 ((R₀.ker _).2 fun w => by rw [map_sub, map_pow, w583709, map_one, one_pow, sub_self]))
    · rw [← w568829, ← w382967, w601785 _ 7 (by norm_num), show al ^ 7 = al ^ 2 * al ^ 5 by ring, (w032096.pow 2).w922447]
      exact ((congrArg o153732 e).trans ((w032096.pow 2).w922447 r)).trans_le (mul_le_mul_of_nonneg_left w462446 (w267802 _))
  rw [w623087, ← hx, ← hz]
  exact ⟨fin M.w292559 M.cp (r1 _ u1 R₀) (r2 _ w460362 R₀) M.ha M.v957874.1, fin (x := C.z) (y := 1) (z := C.x * v594492 K (a 1)) M.cl M.w729349
    (r1 _ w780697 R₀) (r2 _ w039537 R₀) (by linear_combination M.hc) M.v957874.2⟩

theorem w580048 : w960669 := fun K F _ _ _ _ _ _ D a la h2 h c n =>
  ⟨_, Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num), w611913 K F D a la h2 h c n⟩
theorem w199785 : v849713 := fun K F _ _ _ _ _ _ D a la h2 h c _ hr ⟨⟨k, x, a1, a2, a3⟩, k', x', w747348, w583709, w462446⟩ =>
  w611913 K F D a la h2 h c ⟨⟨k, x, a1, a2, fun w hw c hc => a3 w hw c (hr.le.trans hc)⟩,
    k', x', w747348, w583709, fun w hw c hc => w462446 w hw c (hr.le.trans hc)⟩

end w439130.w208215
