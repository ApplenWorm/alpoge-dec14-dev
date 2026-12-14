module
public import P.M62941

@[expose] public section

namespace w387988.w206840

open Polynomial w351061 w439130.V.w618655

private theorem w606443 {b m : ℕ} (hb : b ≠ 0) (hm : m ≠ 0) :
    w856042 (b * m ^ 2) ≤ b * m := by
  have h : (b * m ^ 2).primeFactors = (b * m).primeFactors := by
    rw [Nat.primeFactors_mul hb (pow_ne_zero 2 hm), Nat.primeFactors_pow _ two_ne_zero,
      Nat.primeFactors_mul hb hm]
  rw [w856042, h]
  exact Nat.le_of_dvd (by positivity) (Nat.prod_primeFactors_dvd _)

private theorem w817092 {g : ℤ[X]} (hg : g.natDegree = 6) (a : ℤ) {b : ℤ}
    (hb : b ≠ 0) :
    (w808530 g a b : ℚ) = b ^ 6 * (g.map (Int.castRingHom ℚ)).eval ((a : ℚ) / b) := by
  have hlt : (g.map (Int.castRingHom ℚ)).natDegree < 7 := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _), hg]
    norm_num
  rw [eval_eq_sum_range' hlt, w808530, hg, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ 6 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have w462571 : (b : ℚ) ^ 6 = b ^ (6 - i) * b ^ i := by rw [← pow_add, Nat.sub_add_cancel hi]
  have hb' : (b : ℚ) ≠ 0 := Int.cast_ne_zero.2 hb
  rw [w462571, coeff_map, eq_intCast, div_pow]
  field_simp

private theorem w142453 {g : ℤ[X]} (hg : g.natDegree = 6) (a b : ℤ) :
    |(w808530 g a b : ℝ)| ≤
      (∑ i ∈ Finset.range 7, |(g.coeff i : ℝ)|) * max |(a : ℝ)| |(b : ℝ)| ^ 6 := by
  rw [w808530, hg, Finset.sum_mul]
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hi : i ≤ 6 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  calc |(g.coeff i : ℝ) * a ^ i * b ^ (6 - i)|
      = |(g.coeff i : ℝ)| * (|(a : ℝ)| ^ i * |(b : ℝ)| ^ (6 - i)) := by
        rw [abs_mul, abs_mul, abs_pow, abs_pow, mul_assoc]
    _ ≤ |(g.coeff i : ℝ)| *
          (max |(a : ℝ)| |(b : ℝ)| ^ i * max |(a : ℝ)| |(b : ℝ)| ^ (6 - i)) := by
        gcongr
        exacts [le_max_left _ _, le_max_right _ _]
    _ = |(g.coeff i : ℝ)| * max |(a : ℝ)| |(b : ℝ)| ^ 6 := by
        rw [← pow_add, Nat.add_sub_cancel' hi]

private theorem w032888 {g : ℤ[X]} (hg : g.natDegree = 6) {c : ℝ} (hc : 0 < c) {a b m : ℤ}
    (hb : 0 < b) (hm : w808530 g a b = m * m) (hm0 : m ≠ 0)
    (w062432 : c * max |(a : ℝ)| |(b : ℝ)| ^ (9 / 2 : ℝ) ≤ w856042 (b * w808530 g a b).natAbs) :
    max |(a : ℝ)| |(b : ℝ)| ≤ (∑ i ∈ Finset.range 7, |(g.coeff i : ℝ)|) / c ^ 2 := by
  set H := max |(a : ℝ)| |(b : ℝ)|
  set S := ∑ i ∈ Finset.range 7, |(g.coeff i : ℝ)|
  have w657158 : |(b : ℝ)| ≤ H := le_max_right _ _
  have hH : 0 < H := lt_of_lt_of_le (abs_pos.2 (by exact_mod_cast hb.ne')) w657158
  have w207597 : (w856042 (b * w808530 g a b).natAbs : ℝ) ≤ |(b : ℝ)| * |(m : ℝ)| := by
    have h := w606443 (Int.natAbs_ne_zero.2 hb.ne') (Int.natAbs_ne_zero.2 hm0)
    rw [hm, Int.natAbs_mul, Int.natAbs_mul, ← sq]
    calc (w856042 (b.natAbs * m.natAbs ^ 2) : ℝ) ≤ ((b.natAbs * m.natAbs : ℕ) : ℝ) := by
          exact_mod_cast h
      _ = |(b : ℝ)| * |(m : ℝ)| := by push_cast [Nat.cast_natAbs, Int.cast_abs]; rfl
  have w351207 : (m : ℝ) ^ 2 ≤ S * H ^ 6 := by
    have h := w142453 hg a b
    rwa [hm, Int.cast_mul, abs_mul_self, ← sq] at h
  have w462571 : (H ^ (9 / 2 : ℝ)) ^ 2 = H ^ 9 := by
    rw [← Real.rpow_mul_natCast hH.le]
    norm_num
  have w004267 : c ^ 2 * H ^ 9 ≤ S * H ^ 8 := by
    calc c ^ 2 * H ^ 9 = (c * H ^ (9 / 2 : ℝ)) ^ 2 := by rw [mul_pow, w462571]
      _ ≤ (|(b : ℝ)| * |(m : ℝ)|) ^ 2 := by
          exact pow_le_pow_left₀ (by positivity) (w062432.trans w207597) 2
      _ = |(b : ℝ)| ^ 2 * (m : ℝ) ^ 2 := by simp only [mul_pow, sq_abs]
      _ ≤ H ^ 2 * (S * H ^ 6) := by gcongr
      _ = S * H ^ 8 := by ring
  rw [le_div_iff₀ (by positivity)]
  have w376869 : 0 < H ^ 8 := by positivity
  nlinarith

private theorem w483610 {g : ℕ} {f : ℚ[X]} (w795580 : f.natDegree ≤ 6)
    (hf : ∀ k, w684569 g (f.coeff k)) :
    ∃ (D : ℕ) (p : ℤ[X]), 0 < D ∧ p.map (Int.castRingHom ℚ) = C ((D : ℚ) ^ 2) * f ∧
      ∀ i, |p.coeff i| ≤ ((g ^ 15 : ℕ) : ℤ) := by
  obtain ⟨D, hD⟩ : ∃ D, D = ∏ k ∈ Finset.range 7, (f.coeff k).den := ⟨_, rfl⟩
  have hD0 : 0 < D := hD ▸ Finset.prod_pos fun k _ => (f.coeff k).den_pos
  have w105040 : D ≤ g ^ 7 := by
    simpa [hD] using Finset.prod_le_pow_card (Finset.range 7) (fun k => (f.coeff k).den) g
      fun k _ => (hf k).2
  have hint : ∀ i, ∃ z : ℤ, (z : ℚ) = (D : ℚ) ^ 2 * f.coeff i := by
    intro i
    by_cases hi : i < 7
    · obtain ⟨e, he⟩ : (f.coeff i).den ∣ D := hD ▸ Finset.dvd_prod_of_mem _ (Finset.mem_range.2 hi)
      refine ⟨D * e * (f.coeff i).num, ?_⟩
      have hden : ((f.coeff i).den : ℚ) ≠ 0 := by exact_mod_cast (f.coeff i).den_ne_zero
      conv_rhs => rw [← Rat.num_div_den (f.coeff i)]
      rw [he]
      push_cast
      field_simp
    · exact ⟨0, by rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp⟩
  have hlift : C ((D : ℚ) ^ 2) * f ∈ lifts (Int.castRingHom ℚ) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    obtain ⟨z, hz⟩ := hint i
    exact ⟨z, by rw [eq_intCast, coeff_C_mul, hz]⟩
  obtain ⟨p, hp⟩ := hlift
  rw [coe_mapRingHom] at hp
  refine ⟨D, p, hD0, hp, fun i => ?_⟩
  have hc : (p.coeff i : ℚ) = (D : ℚ) ^ 2 * f.coeff i := by
    have h : (p.map (Int.castRingHom ℚ)).coeff i = (C ((D : ℚ) ^ 2) * f).coeff i := by
      rw [hp]
    rwa [coeff_map, eq_intCast, coeff_C_mul] at h
  have habs : |f.coeff i| ≤ g := by
    calc |f.coeff i| = |((f.coeff i).num : ℚ)| / (f.coeff i).den := by
          conv_lhs => rw [← Rat.num_div_den (f.coeff i)]
          rw [abs_div, Nat.abs_cast]
      _ ≤ |((f.coeff i).num : ℚ)| :=
          div_le_self (abs_nonneg _) (by exact_mod_cast (f.coeff i).den_pos)
      _ ≤ g := by
          rw [← Int.cast_abs, ← Nat.cast_natAbs]
          exact_mod_cast (hf i).1
  have hq : |(p.coeff i : ℚ)| ≤ ((g ^ 15 : ℕ) : ℚ) := by
    have w221092 : (D : ℚ) ≤ (g : ℚ) ^ 7 := by exact_mod_cast w105040
    rw [hc, abs_mul, abs_pow, Nat.abs_cast]
    push_cast
    calc (D : ℚ) ^ 2 * |f.coeff i| ≤ ((g : ℚ) ^ 7) ^ 2 * g := by gcongr
      _ = (g : ℚ) ^ 15 := by ring
  exact_mod_cast hq

private theorem w643438 {G : ℕ → ℕ} (hG : w767388 G) (g : ℕ) : 3 ^ (14 * g + 1) ≤ G^[5] g := by
  have w850987 := hG.w397981 g
  have w428469 : 14 * g ≤ G^[3] g := hG.v904578 (by omega : 14 ≤ G^[2] g) (hG.w016201 2 g)
  have h1 : 1 ≤ G^[3] g := hG.up (by omega : 1 ≤ G^[2] g) (by norm_num)
  exact hG.v049081 (hG.up (by omega : 3 ≤ G^[2] g) (by norm_num : 2 ≤ 4)) (hG.v707039 w428469 h1)

private theorem w342708 {G : ℕ → ℕ} (hG : w767388 G) (g : ℕ) :
    7 * (g ^ 15 + 6) * G (g ^ 15 + 6) ^ 2 ≤ G^[7] g := by
  have w850987 := hG.w397981 g
  have w462571 : g ^ 15 ≤ G^[3] g := hG.v049081 (hG.w016201 2 g) (by omega : 15 ≤ G^[2] g)
  have hg₁ : g ^ 15 + 6 ≤ G^[4] g :=
    hG.v707039 w462571 (hG.up (by omega : 6 ≤ G^[2] g) (by norm_num))
  have hK : G (g ^ 15 + 6) ^ 2 ≤ G^[6] g :=
    hG.v049081 (hG.v073861 hg₁) (hG.up (by omega : 2 ≤ G^[2] g) (by norm_num))
  have h7 : 7 * (g ^ 15 + 6) ≤ G^[6] g :=
    hG.v904578 (hG.up (by omega : 7 ≤ G^[2] g) (by norm_num)) (hG.up hg₁ (by norm_num))
  exact hG.v904578 h7 hK

theorem w166619 : w745541 := by
  intro G G' hL hRoot w890316 w489504 g f hsep w795580 hf x y hxy
  have hG := hL.1
  by_cases hx : f.eval x = 0
  · have hcoeff : ∀ k, ht (f.coeff k) ≤ (g : ℝ) := fun k => by
      simpa using (w890316 ℚ (f.coeff k) g).1 (hf k)
    have w029106 : f ≠ 0 := fun h => by simp [h] at w795580
    have hxh := hRoot ℚ ℚ f 6 g x w029106 w795580.le hcoeff (by simpa using hx)
    have w700477 := (w890316 ℚ x (14 * g + 1)).2 (by rw [Rat.cast_id]; push_cast at hxh ⊢; linarith)
    have h3 := hL.le (w643438 hG g) (by norm_num)
    exact ⟨w700477.1.trans h3, w700477.2.trans h3⟩
  obtain ⟨D, p, hD, hp, hpc⟩ := w483610 w795580.le hf
  have w221092 : (D : ℚ) ^ 2 ≠ 0 := by positivity
  have hpdeg : p.natDegree = 6 := by
    rw [← natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)), hp,
      natDegree_C_mul w221092, w795580]
  have w524202 : (p.map (Int.castRingHom ℚ)).Separable := by
    rw [hp]
    exact Separable.unit_mul (isUnit_C.2 w221092.isUnit) hsep
  have hpb : w694128 (g ^ 15 + 6) p :=
    ⟨by omega, fun i => (hpc i).trans (by exact_mod_cast Nat.le_add_right (g ^ 15) 6)⟩
  have hb : (0 : ℤ) < x.den := by exact_mod_cast x.den_pos
  have w107972 : (w808530 p x.num x.den : ℚ) = x.den ^ 6 * ((D : ℚ) ^ 2 * f.eval x) := by
    rw [w817092 hpdeg _ hb.ne', hp, Int.cast_natCast, Rat.num_div_den, eval_mul, eval_C]
  have hF0 : w808530 p x.num x.den ≠ 0 := by
    rw [Ne, ← Int.cast_eq_zero (α := ℚ), w107972]
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 x.den_ne_zero)) (mul_ne_zero w221092 hx)
  have hsq : IsSquare (w808530 p x.num x.den : ℚ) :=
    ⟨x.den ^ 3 * D * y, by rw [w107972, hxy]; ring⟩
  obtain ⟨m, hm⟩ := Rat.isSquare_intCast_iff.1 hsq
  have hcop : IsCoprime x.num (x.den : ℤ) := Int.isCoprime_iff_gcd_eq_one.2 x.reduced
  have w062432 := w489504 _ p hpb w524202 _ _ hcop (mul_ne_zero hb.ne' hF0)
  rw [hpdeg] at w062432
  have hK : (0 : ℝ) < G (g ^ 15 + 6) := by exact_mod_cast (Nat.zero_le _).trans_lt (hG.v269580 _)
  have hH : 1 ≤ max |(x.num : ℝ)| |((x.den : ℤ) : ℝ)| := by
    refine le_max_of_le_right ?_
    rw [Int.cast_natCast, Nat.abs_cast]
    exact_mod_cast x.den_pos
  have w599647 : 1 / (G (g ^ 15 + 6) : ℝ) * max |(x.num : ℝ)| |((x.den : ℤ) : ℝ)| ^ (9 / 2 : ℝ) ≤
      w856042 (x.den * w808530 p x.num x.den).natAbs := by
    rw [one_div_mul_eq_div, div_le_iff₀' hK]
    refine le_trans (Real.rpow_le_rpow_of_exponent_le hH ?_) w062432
    have h7 : (7 : ℝ) ≤ (g : ℝ) ^ 15 + 6 + 1 := by
      have := pow_nonneg (Nat.cast_nonneg g : (0 : ℝ) ≤ g) 15
      linarith
    have := one_div_le_one_div_of_le (by norm_num) h7
    push_cast
    linarith
  have hmax := w032888 hpdeg (one_div_pos.2 hK) hb hm (by rintro rfl; simp [hm] at hF0) w599647
  have hS : ∑ i ∈ Finset.range 7, |(p.coeff i : ℝ)| ≤ 7 * ((g : ℝ) ^ 15 + 6) := by
    have hi : ∀ i ∈ Finset.range 7, |(p.coeff i : ℝ)| ≤ (g : ℝ) ^ 15 + 6 := fun i _ => by
      have h : ((|p.coeff i| : ℤ) : ℝ) ≤ ((g ^ 15 : ℕ) : ℤ) := by exact_mod_cast hpc i
      rw [Int.cast_abs] at h
      push_cast at h
      linarith
    calc _ ≤ ∑ _i ∈ Finset.range 7, ((g : ℝ) ^ 15 + 6) := Finset.sum_le_sum hi
      _ = 7 * ((g : ℝ) ^ 15 + 6) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          norm_num
  have hN : max |(x.num : ℝ)| |((x.den : ℤ) : ℝ)| ≤
      ((7 * (g ^ 15 + 6) * G (g ^ 15 + 6) ^ 2 : ℕ) : ℝ) := by
    refine hmax.trans ?_
    rw [one_div, inv_pow, div_inv_eq_mul]
    push_cast
    exact mul_le_mul_of_nonneg_right hS (by positivity)
  have w729139 := hL.le (w342708 hG g) (by norm_num)
  generalize 7 * (g ^ 15 + 6) * G (g ^ 15 + 6) ^ 2 = N at hN w729139
  have hnum : (x.num.natAbs : ℝ) ≤ N := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact (le_max_left _ _).trans hN
  have hden : (x.den : ℝ) ≤ N := by
    have h := (le_max_right _ _).trans hN
    rwa [Int.cast_natCast, Nat.abs_cast] at h
  exact ⟨(Nat.cast_le.1 hnum).trans w729139, (Nat.cast_le.1 hden).trans w729139⟩

end w387988.w206840
