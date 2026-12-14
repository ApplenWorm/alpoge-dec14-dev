module
public import P.M11679
public import P.M42965

@[expose] public section

namespace w000636

open w351061 w387988 Polynomial NumberField IsDedekindDomain Module

private lemma w480405 (q : ℚ) : ht q = Height.logHeight₁ q := by
  simp [ht, Module.finrank_self]

private lemma w556680 (m : ℤ) : ht (m : ℚ) = Real.log (max |(m : ℝ)| 1) := by
  rw [w480405, Rat.logHeight₁_eq_log_max, Rat.num_intCast, Rat.den_intCast, Nat.cast_max,
    Nat.cast_natAbs, Int.cast_abs, Nat.cast_one]

private lemma w510241 {a b : ℤ} (hb : b ≠ 0) (h : Int.gcd a b = 1) :
    ht ((a : ℚ) / b) = Real.log (max |(a : ℝ)| |(b : ℝ)|) := by
  wlog w055743 : 0 < b generalizing a b
  · have := this (a := -a) (b := -b) (by omega) (by simpa using h) (by omega)
    simpa [neg_div_neg_eq] using this
  have hc : Nat.Coprime a.natAbs b.natAbs := h
  have hden := Rat.den_div_eq_of_coprime w055743 hc
  have hd : ((((a : ℚ) / b).den : ℕ) : ℝ) = |(b : ℝ)| := by
    rw [abs_of_pos (by exact_mod_cast w055743)]; exact_mod_cast hden
  rw [w480405, Rat.logHeight₁_eq_log_max, Rat.num_div_eq_of_coprime w055743 hc, Nat.cast_max, hd,
    Nat.cast_natAbs, Int.cast_abs]

private lemma w422486 (n : ℕ) (f : ℤ[X]) :
    w081043 (AlgebraicClosure ℚ) n (f.map (Int.castRingHom ℚ)) = w081043 ℂ n f := by
  have w795580 : (f.map (Int.castRingHom ℚ)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) f
  have hsplit : ((f.map (Int.castRingHom ℚ)).map (algebraMap ℚ (AlgebraicClosure ℚ))).Splits :=
    IsAlgClosed.splits _
  have w102701 := hsplit.image_rootSet (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] ℂ)
  have hC : (f.map (Int.castRingHom ℚ)).rootSet ℂ = f.rootSet ℂ := by
    rw [← algebraMap_int_eq]; exact rootSet_map _ _ f
  unfold w081043
  rw [w795580, ← hC, ← w102701]
  congr 1
  exact (Set.ncard_image_of_injective _
    (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] ℂ).toRingHom.injective).symm

private lemma w784298 (n : ℕ) (f : ℤ[X]) (x y : ℤ) :
    w009707 n (f.map (Int.castRingHom ℚ)) (x : ℚ) (y : ℚ) = ((w009707 n f x y : ℤ) : ℚ) := by
  simp [w009707, coeff_map]

private lemma w392337 {R : Type} [CommRing R] (n : ℕ) (f : R[X]) (g a b : R) :
    w009707 n f (g * a) (g * b) = g ^ n * w009707 n f a b := by
  unfold w009707
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hg : g ^ n = g ^ i * g ^ (n - i) := by rw [← pow_add, Nat.add_sub_cancel' hi']
  rw [hg, mul_pow, mul_pow]
  ring

private lemma w617095 {R : Type} [CommRing R] (n : ℕ) (f : R[X]) (x : R) :
    w009707 n f x 0 = f.coeff n * x ^ n := by
  unfold w009707
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_eq_right]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hi)), mul_zero]

private lemma w604524 {d m : ℤ} {n : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) (h : d ^ n ∣ m) :
    |(d : ℝ)| ≤ |(m : ℝ)| := by
  have h1 : d.natAbs ^ n ∣ m.natAbs := by
    rw [← Int.natAbs_pow]; exact Int.natAbs_dvd_natAbs.mpr h
  have h2 : d.natAbs ≤ m.natAbs :=
    (Nat.le_self_pow hn _).trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hm) h1)
  have h3 : (d.natAbs : ℝ) ≤ m.natAbs := by exact_mod_cast h2
  simpa [Nat.cast_natAbs, Int.cast_abs] using h3

private lemma w719828 (S : Finset (HeightOneSpectrum (𝓞 ℚ))) (x : ℤ) :
    w894528 S (x : ℚ) := fun v _ => by
  simpa using v.valuation_le_one (K := ℚ) (x : 𝓞 ℚ)

def w971261 (c : ℕ → ℕ) (n : ℕ) : ℕ := 3 + c n * (n + 3)

theorem w515481 {c c' : ℕ → ℕ} (h : ∀ n, c n ≤ c' n) (n : ℕ) :
    w971261 c n ≤ w971261 c' n :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ (h n)) 3

theorem w143260 {c : ℕ → ℕ} (hc : Computable c) : Computable (w971261 c) :=
  Primrec.nat_add.to_comp.comp (Computable.const 3)
    (Primrec.nat_mul.to_comp.comp hc (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 3)))

theorem w997370 {c : ℕ → ℕ} (hc : ∀ n, 3 ≤ n → w344541 1 n 1 (c n)) :
    w713787 (w971261 c) := by
  intro n hn f w547617 hroots H m x y hH hm hxy
  have hcc := hc n hn
  have hc0 : (0 : ℝ) ≤ (c n : ℝ) := Nat.cast_nonneg _
  unfold w971261
  push_cast
  set L := Real.log (max (max H |(m : ℝ)|) 2) with hL
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (le_max_right _ _)
  have w203211 : (1 : ℝ) / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
  have w874352 : |(m : ℝ)| ≤ max (max H |(m : ℝ)|) 2 := (le_max_right _ _).trans (le_max_left _ _)
  have w496657 : Real.log |(m : ℝ)| ≤ L := Real.log_le_log (by linarith) w874352
  have w143865 : n ≠ 0 := by omega
  have w621878 : 0 ≤ (c n : ℝ) * ((n : ℝ) + 3) := by positivity
  by_cases hy : y = 0
  · subst hy
    rw [w617095] at hxy
    have hdvd : x ^ n ∣ m := ⟨f.coeff n, by rw [← hxy]; ring⟩
    have hx := w604524 w143865 hm hdvd
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [zero_pow w143865, mul_zero] at hxy
      exact hm hxy.symm
    have hxpos : 0 < |(x : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hx0)
    rw [Int.cast_zero, abs_zero, max_eq_left (abs_nonneg _)]
    calc Real.log |(x : ℝ)| ≤ Real.log |(m : ℝ)| := Real.log_le_log hxpos hx
      _ ≤ L := w496657
      _ ≤ (3 + (c n : ℝ) * (n + 3)) * L := by nlinarith
  · set g : ℕ := Int.gcd x y with hg
    have hg0 : 0 < g := Int.gcd_pos_of_ne_zero_right x hy
    obtain ⟨a, ha⟩ : (g : ℤ) ∣ x := Int.gcd_dvd_left x y
    obtain ⟨b, hb⟩ : (g : ℤ) ∣ y := Int.gcd_dvd_right x y
    have hab : Int.gcd a b = 1 := by
      have h1 : g = g * Int.gcd a b := by
        conv_lhs => rw [hg, ha, hb]
        rw [Int.gcd_mul_left]
        simp
      exact (Nat.eq_of_mul_eq_mul_left hg0 (h1.symm.trans (mul_one g).symm))
    have w055743 : b ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hb
      exact hy hb
    have hdvd : (g : ℤ) ^ n ∣ m := by
      rw [← hxy, ha, hb, w392337]
      exact dvd_mul_right _ _
    have hgm : (g : ℝ) ≤ |(m : ℝ)| := by simpa using w604524 w143865 hm hdvd
    have w453817 : (0 : ℝ) < g := by exact_mod_cast hg0
    have key := hcc ℚ (Module.finrank_self ℚ) (f.map (Int.castRingHom ℚ))
      (by rwa [natDegree_map_eq_of_injective (RingHom.injective_int _)])
      (by rw [w422486]; exact hroots)
      (fun i => by simpa [coeff_map] using isIntegral_algebraMap (R := ℤ) (A := ℚ) (x := f.coeff i))
      ∅ (m : ℚ) 1 (x : ℚ) (y : ℚ) (by exact_mod_cast hm) ⟨one_ne_zero, fun v _ => map_one _⟩
      (by exact_mod_cast hy) (w719828 _ x) (w719828 _ y)
      (by rw [w784298, hxy, mul_one])
    have w639332 : ∀ i, ht ((f.map (Int.castRingHom ℚ)).coeff i) =
        Real.log (max |(f.coeff i : ℝ)| 1) := fun i => by
      rw [coeff_map, eq_intCast, w556680]
    have w966046 : 0 ≤ w155489 (f.map (Int.castRingHom ℚ)) :=
      Finset.sum_nonneg fun i _ => by rw [w639332]; exact Real.log_nonneg (le_max_right _ _)
    have hX : w155489 (f.map (Int.castRingHom ℚ)) ≤ (n + 1) * L := by
      unfold w155489
      have hd : (f.map (Int.castRingHom ℚ)).natDegree ≤ n := by
        rwa [natDegree_map_eq_of_injective (RingHom.injective_int _)]
      calc _ ≤ ∑ i ∈ Finset.range ((f.map (Int.castRingHom ℚ)).natDegree + 1), L :=
            Finset.sum_le_sum fun i _ => by
              rw [w639332]
              refine Real.log_le_log (lt_max_of_lt_right one_pos) (max_le ?_ ?_)
              · exact (hH i).trans ((le_max_left _ _).trans (le_max_left _ _))
              · exact (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right _ _)
        _ = ((f.map (Int.castRingHom ℚ)).natDegree + 1) * L := by simp
        _ ≤ (n + 1) * L := by
          have h : (((f.map (Int.castRingHom ℚ)).natDegree : ℕ) : ℝ) ≤ n := by exact_mod_cast hd
          exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have w280032 : ht (m : ℚ) ≤ L := by
      rw [w556680]
      refine Real.log_le_log (lt_max_of_lt_right one_pos) (max_le w874352 ?_)
      exact (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right _ _)
    have hS : w698540 (∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) = 0 := by simp [w698540]
    rw [hS, NumberField.discr_rat] at key
    simp only [Int.cast_one, abs_one, Real.log_one, add_zero, zero_add] at key
    have hq : (x : ℚ) / y = (a : ℚ) / b := by
      rw [ha, hb]; push_cast
      exact mul_div_mul_left _ _ (by exact_mod_cast hg0.ne')
    rw [hq, w510241 w055743 hab] at key
    have w931902 : 0 < max |(a : ℝ)| |(b : ℝ)| :=
      lt_max_of_lt_right (abs_pos.mpr (Int.cast_ne_zero.mpr w055743))
    have hmax : max |(x : ℝ)| |(y : ℝ)| = g * max |(a : ℝ)| |(b : ℝ)| := by
      rw [ha, hb]; push_cast
      rw [abs_mul, abs_mul, abs_of_pos w453817]
      exact (mul_max_of_nonneg _ _ w453817.le).symm
    rw [hmax, Real.log_mul w453817.ne' w931902.ne']
    have w503084 : Real.log g ≤ L := (Real.log_le_log w453817 hgm).trans w496657
    have w562137 : (c n : ℝ) * (1 + w155489 (f.map (Int.castRingHom ℚ))) ≤ (c n : ℝ) * ((n + 3) * L) :=
      mul_le_mul_of_nonneg_left (by linarith) hc0
    nlinarith

end w000636
