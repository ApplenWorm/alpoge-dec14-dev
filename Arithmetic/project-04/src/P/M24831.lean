import P.M16617

noncomputable section

namespace w439130.w705092.v746865

open NumberField Height Module Polynomial

theorem w314345 : w625066 := by
  intro hsize w273139 w715134 d hd ε hε
  obtain ⟨w062432, w240261⟩ := hsize
  obtain ⟨cs, w521865, hcs⟩ := w240261 d
  obtain ⟨ch, w199896, hch⟩ := w273139 d
  have w579870 : (0 : ℝ) < 2 * d := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set e : ℝ := ε / (2 * d) with he
  have he0 : 0 < e := div_pos hε w579870
  obtain ⟨w809348, hBt⟩ := w715134 d hd e he0
  set K : ℝ := cs ^ 2 * ch ^ (2 * d - 1) * ((d : ℝ) + 1) ^ d with hK
  refine ⟨((d : ℝ) + 1) ^ (d - 2) * max w809348 0 * (√cs * ch ^ (2 * d - 3)) * K ^ e, ?_⟩
  intro G L hG hsq hL x y H hxy hV0 hH
  set V := MvPolynomial.eval ![x, y] G with w885043
  obtain ⟨f, t, ht, w029106, hfd, hD0, w596599, hfG⟩ := hch G L hG hsq hL
  have hcop : IsCoprime x (y - t * x) := by
    have := hxy.add_mul_left_right (-(t : ℤ))
    convert this using 1
    ring
  have w118556 : V = MvPolynomial.eval ![x, y - t * x] (f.homogenize d) := (hfG x y).symm
  have hT := hBt f hfd hD0 x (y - t * x) V hcop w118556 hV0
  obtain ⟨hS1, -, w826361, -, -, w245832⟩ := hcs f w029106 hfd
  set S := size f
  set D := f.discr
  set H1 : ℝ := max |(x : ℝ)| |((y - t * x : ℤ) : ℝ)| with w119855
  have ht' : (t : ℝ) ≤ d := by exact_mod_cast ht
  have w500833 : ((y - t * x : ℤ) : ℝ) = (y : ℝ) - t * x := by push_cast; ring
  have w725108 : |(x : ℝ)| ≤ H1 := le_max_left _ _
  have w606755 : |((y - t * x : ℤ) : ℝ)| ≤ H1 := le_max_right _ _
  have hxH : |(x : ℝ)| ≤ H := hH ▸ le_max_left _ _
  have w157985 : |(y : ℝ)| ≤ H := hH ▸ le_max_right _ _
  have w110325 : 0 ≤ H1 := (abs_nonneg _).trans w725108
  have w300801 : H ≤ ((d : ℝ) + 1) * H1 := by
    rw [hH]
    apply max_le
    · nlinarith [abs_nonneg (x : ℝ)]
    · have : (y : ℝ) = ((y - t * x : ℤ) : ℝ) + t * x := by rw [w500833]; ring
      rw [this]
      calc |((y - t * x : ℤ) : ℝ) + t * x|
          ≤ |((y - t * x : ℤ) : ℝ)| + |(t : ℝ) * x| := abs_add_le _ _
        _ = |((y - t * x : ℤ) : ℝ)| + t * |(x : ℝ)| := by
          rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ t from Nat.cast_nonneg t)]
        _ ≤ H1 + d * H1 := by gcongr
        _ = ((d : ℝ) + 1) * H1 := by ring
  have w296389 : H1 ≤ ((d : ℝ) + 1) * H := by
    have w152520 : 0 ≤ H := (abs_nonneg _).trans hxH
    apply max_le
    · nlinarith [abs_nonneg (x : ℝ)]
    · rw [w500833]
      calc |(y : ℝ) - t * x| ≤ |(y : ℝ)| + |(t : ℝ) * x| := abs_sub _ _
        _ = |(y : ℝ)| + t * |(x : ℝ)| := by
          rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ t from Nat.cast_nonneg t)]
        _ ≤ H + d * H := by gcongr
        _ = ((d : ℝ) + 1) * H := by ring
  have w813697 : 1 ≤ H := by
    by_cases hx : x = 0
    · subst hx
      have hu : IsUnit y := isCoprime_zero_left.mp hxy
      rcases Int.isUnit_iff.mp hu with h | h <;> subst h <;> simp at w157985 <;> linarith
    · have : (1 : ℝ) ≤ |(x : ℝ)| := by
        have := Int.one_le_abs hx
        exact_mod_cast this
      linarith
  have w736210 : G ≠ 0 := by
    rintro rfl
    exact hV0 (by simp [w885043])
  have w831488 : 1 ≤ L := by
    obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.mp w736210
    have : (1 : ℝ) ≤ |(G.coeff s : ℝ)| := by
      have := Int.one_le_abs hs
      exact_mod_cast this
    exact this.trans (hL s)
  have w862524 : S ≤ ch * L := w596599
  have hS0 : 0 ≤ S := by linarith
  have w351207 : min (w570589 D) √|(D : ℝ)| * S ^ (d - 2) ≤ √cs * ch ^ (2 * d - 3) * L ^ (2 * d - 3) := by
    have hsq : √|(D : ℝ)| ≤ √cs * S ^ (d - 1) := by
      calc √|(D : ℝ)| ≤ √(cs * S ^ (2 * d - 2)) := Real.sqrt_le_sqrt w826361
        _ = √cs * S ^ (d - 1) := by
          rw [Real.sqrt_mul (by linarith)]
          congr 1
          have : S ^ (2 * d - 2) = (S ^ (d - 1)) ^ 2 := by
            rw [← pow_mul]; congr 1; omega
          rw [this, Real.sqrt_sq (pow_nonneg hS0 _)]
    calc min (w570589 D) √|(D : ℝ)| * S ^ (d - 2) ≤ √cs * S ^ (d - 1) * S ^ (d - 2) := by
          gcongr
          exact (min_le_right _ _).trans hsq
      _ = √cs * S ^ (2 * d - 3) := by
          rw [mul_assoc, ← pow_add]; congr 2; omega
      _ ≤ √cs * (ch * L) ^ (2 * d - 3) := by gcongr
      _ = √cs * ch ^ (2 * d - 3) * L ^ (2 * d - 3) := by rw [mul_pow]; ring
  have hR : w570589 (V * D) ^ e ≤ K ^ e * (H * L) ^ ε := by
    have w415589 : w570589 (V * D) ≤ |(V : ℝ)| * |(D : ℝ)| := by
      have h1 := (w062432 V).2.2 D
      have h2 := (w062432 V).2.1 hV0
      have h3 := (w062432 D).2.1 hD0
      have h4 := (w062432 D).1
      calc w570589 (V * D) ≤ w570589 V * w570589 D := h1
        _ ≤ |(V : ℝ)| * |(D : ℝ)| := mul_le_mul h2 h3 (by linarith) (abs_nonneg _)
    have w595976 : |(V : ℝ)| ≤ cs * S * H1 ^ d := by
      have := w245832 x (y - t * x)
      rw [← w118556] at this
      simpa [w119855] using this
    have hbound : w570589 (V * D) ≤ K * (H * L) ^ (2 * d) := by
      have w262360 : 0 ≤ L := by linarith
      calc w570589 (V * D) ≤ |(V : ℝ)| * |(D : ℝ)| := w415589
        _ ≤ (cs * S * H1 ^ d) * (cs * S ^ (2 * d - 2)) := by
          apply mul_le_mul w595976 w826361 (abs_nonneg _); positivity
        _ = cs ^ 2 * S ^ (2 * d - 1) * H1 ^ d := by
          have : S ^ (2 * d - 1) = S * S ^ (2 * d - 2) := by
            rw [← pow_succ']; congr 1; omega
          rw [this]; ring
        _ ≤ cs ^ 2 * (ch * L) ^ (2 * d - 1) * (((d : ℝ) + 1) * H) ^ d := by gcongr
        _ = K * (L ^ (2 * d - 1) * H ^ d) := by rw [hK, mul_pow, mul_pow]; ring
        _ ≤ K * (L ^ (2 * d) * H ^ (2 * d)) := by
          have hK0 : 0 ≤ K := by positivity
          gcongr
          · omega
          · omega
        _ = K * (H * L) ^ (2 * d) := by rw [mul_pow]; ring
    have hr0 : 0 ≤ w570589 (V * D) := by linarith [(w062432 (V * D)).1]
    have hK0 : 0 ≤ K := by positivity
    have hHL : 0 ≤ H * L := by positivity
    calc w570589 (V * D) ^ e ≤ (K * (H * L) ^ (2 * d)) ^ e := Real.rpow_le_rpow hr0 hbound he0.le
      _ = K ^ e * (H * L) ^ ε := by
        rw [Real.mul_rpow hK0 (pow_nonneg hHL _), ← Real.rpow_natCast, ← Real.rpow_mul hHL]
        congr 2
        rw [he]; push_cast; field_simp
  have hB0 : 0 ≤ max w809348 0 := le_max_right _ _
  have w875415 : 0 ≤ w570589 V := by linarith [(w062432 V).1]
  have hm0 : 0 ≤ min (w570589 D) √|(D : ℝ)| * S ^ (d - 2) := by
    have : 0 ≤ min (w570589 D) √|(D : ℝ)| := le_min (by linarith [(w062432 D).1]) (Real.sqrt_nonneg _)
    positivity
  have w261063 : 0 ≤ w570589 (V * D) ^ e := Real.rpow_nonneg (by linarith [(w062432 (V * D)).1]) _
  have hT' : H1 ^ (d - 2) ≤ max w809348 0 * w570589 V * (min (w570589 D) √|(D : ℝ)| * S ^ (d - 2)) *
      w570589 (V * D) ^ e := by
    calc H1 ^ (d - 2) ≤ w809348 * w570589 V * min (w570589 D) √|(D : ℝ)| * S ^ (d - 2) * w570589 (V * D) ^ e := hT
      _ = w809348 * (w570589 V * (min (w570589 D) √|(D : ℝ)| * S ^ (d - 2)) * w570589 (V * D) ^ e) := by ring
      _ ≤ max w809348 0 * (w570589 V * (min (w570589 D) √|(D : ℝ)| * S ^ (d - 2)) * w570589 (V * D) ^ e) := by
        gcongr
        exact le_max_left _ _
      _ = _ := by ring
  have w152520 : 0 ≤ H := by linarith
  calc H ^ (d - 2) ≤ (((d : ℝ) + 1) * H1) ^ (d - 2) := pow_le_pow_left₀ w152520 w300801 _
    _ = ((d : ℝ) + 1) ^ (d - 2) * H1 ^ (d - 2) := mul_pow _ _ _
    _ ≤ ((d : ℝ) + 1) ^ (d - 2) * (max w809348 0 * w570589 V * (√cs * ch ^ (2 * d - 3) * L ^ (2 * d - 3)) *
        (K ^ e * (H * L) ^ ε)) := by
      gcongr ((d : ℝ) + 1) ^ (d - 2) * ?_
      exact hT'.trans (by gcongr)
    _ = ((d : ℝ) + 1) ^ (d - 2) * max w809348 0 * (√cs * ch ^ (2 * d - 3)) * K ^ e * w570589 V *
        L ^ (2 * d - 3) * (H * L) ^ ε := by ring

end w439130.w705092.v746865
