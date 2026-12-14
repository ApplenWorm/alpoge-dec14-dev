module
public import P.M49596

@[expose] public section

noncomputable section

namespace w387988

open NumberField IsDedekindDomain Real Module Polynomial w351061

def w599519 (e H : ℕ) : ℕ := (2 * ((e + 1) ^ 2 * (H + 1)) ^ 2) ^ e

theorem w555693 {e e' H H' : ℕ} (he : e ≤ e') (hH : H ≤ H') :
    w599519 e H ≤ w599519 e' H' := by
  unfold w599519
  calc (2 * ((e + 1) ^ 2 * (H + 1)) ^ 2) ^ e ≤ (2 * ((e' + 1) ^ 2 * (H' + 1)) ^ 2) ^ e := by gcongr
    _ ≤ _ := Nat.pow_le_pow_right (by positivity) he

theorem w176198 : Primrec₂ w599519 := by
  have w462571 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have h2 : Primrec fun _ : ℕ × ℕ => 2 := Primrec.const 2
  exact w462571.comp (Primrec.nat_mul.comp h2 (w462571.comp (Primrec.nat_mul.comp
    (w462571.comp (Primrec.succ.comp Primrec.fst) h2) (Primrec.succ.comp Primrec.snd)) h2)) Primrec.fst

private lemma w439282 (p : ℚ[X]) (w : ℂ) :
    aeval w (resultant ((derivative p).map C) (C X - p.map C) (derivative p).natDegree p.natDegree) =
      ((derivative p).map (algebraMap ℚ ℂ)).leadingCoeff ^ p.natDegree *
        (((derivative p).map (algebraMap ℚ ℂ)).roots.map fun z => w - aeval z p).prod := by
  have h1 : ((derivative p).map C).map (aeval w).toRingHom = (derivative p).map (algebraMap ℚ ℂ) := by
    rw [Polynomial.map_map]
    congr 1
    exact RingHom.ext_rat _ _
  have h2 : (C X - p.map C).map (aeval w).toRingHom = C w - p.map (algebraMap ℚ ℂ) := by
    rw [Polynomial.map_sub, map_C, Polynomial.map_map]
    congr 1
    · simp
    · congr 1
      exact RingHom.ext_rat _ _
  have w795580 : (C w - p.map (algebraMap ℚ ℂ)).natDegree ≤ p.natDegree :=
    (natDegree_sub_le _ _).trans (by simp)
  have key := resultant_map_map ((derivative p).map C) (C X - p.map C)
    (derivative p).natDegree p.natDegree (aeval w).toRingHom
  have hr := resultant_eq_prod_eval ((derivative p).map (algebraMap ℚ ℂ)) _ _ w795580 (IsAlgClosed.splits _)
  rw [natDegree_map] at hr
  rw [h1, h2, hr] at key
  rw [show aeval w _ = (aeval w).toRingHom _ from rfl, ← key]
  congr 2
  refine Multiset.map_congr rfl fun z _ => ?_
  simp [eval_map_algebraMap]

private lemma w644810 {q : ℤ[X]} {n H : ℕ} (hn : q.natDegree ≤ n) (hH : ∀ i, |q.coeff i| ≤ (H : ℤ))
    (z : ℂ) : ‖(q.map (Int.castRingHom ℂ)).eval z‖ ≤ (n + 1) * H * max 1 ‖z‖ ^ n := by
  rw [eval_eq_sum_range' (natDegree_map_le.trans_lt (Nat.lt_succ_of_le hn)) z]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ Finset.range (n + 1), ‖(q.map (Int.castRingHom ℂ)).coeff i * z ^ i‖
      ≤ ∑ i ∈ Finset.range (n + 1), (H : ℝ) * max 1 ‖z‖ ^ n := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [norm_mul, norm_pow, coeff_map, eq_intCast, Complex.norm_intCast]
        gcongr
        · exact_mod_cast hH i
        · calc ‖z‖ ^ i ≤ max 1 ‖z‖ ^ i := by gcongr; exact le_max_right _ _
            _ ≤ max 1 ‖z‖ ^ n :=
              pow_le_pow_right₀ (le_max_left _ _) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
    _ = _ := by simp; ring_nf

theorem w690197 {p : ℚ[X]} {e H : ℕ} (hp1 : 1 ≤ p.natDegree) (hp : w196375 p e H) :
    ∃ χ : ℚ[X], χ ≠ 0 ∧ w196375 χ e (w599519 e H) ∧
      (∀ w : ℂ, aeval w χ = 0 → ∃ z : ℂ, aeval z (derivative p) = 0 ∧ w = aeval z p) ∧
      ∀ z : ℂ, aeval z (derivative p) = 0 → aeval (aeval z p) χ = 0 := by
  classical
  obtain ⟨hpe, hpc⟩ := hp
  obtain ⟨q, hq⟩ := (mem_lifts (f := Int.castRingHom ℚ) p).1 ((lifts_iff_coeff_lifts (f := Int.castRingHom ℚ) p).2 fun i => by
    obtain ⟨z, -, hz⟩ := hpc i
    exact ⟨z, by simpa using hz⟩)
  have w006533 : ∀ i, |q.coeff i| ≤ (H : ℤ) := fun i => by
    obtain ⟨z, hz, w100591⟩ := hpc i
    rw [← hq, coeff_map, eq_intCast, Int.cast_inj] at w100591
    rwa [w100591] at hz
  set n := p.natDegree with hn
  have w516914 : q.natDegree = n := by
    rw [hn, ← hq, natDegree_map_eq_of_injective (RingHom.injective_int _)]
  set Q : ℂ[X] := q.map (Int.castRingHom ℂ) with hQ
  have hpQ : p.map (algebraMap ℚ ℂ) = Q := by
    rw [← hq, Polynomial.map_map]
    congr 1
  set P' : ℂ[X] := (derivative p).map (algebraMap ℚ ℂ) with hP'
  have hP'Q : P' = derivative Q := by rw [hP', ← hpQ, derivative_map]
  have w543900 : derivative p ≠ 0 := fun h => by have := derivative_eq_zero.1 h; omega
  have w928189 : P' ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).2 w543900
  have hlc : P'.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 w928189
  have hpz : ∀ z : ℂ, aeval z p = Q.eval z := fun z => by rw [← eval_map_algebraMap, hpQ]
  set s := P'.roots.map fun z => aeval z p with hs
  set w939661 : ℂ[X] := C (P'.leadingCoeff ^ n) * (s.map fun a => X - C a).prod with w430986
  set w935686 : ℤ[X] := resultant ((derivative q).map C) (C X - q.map C) (derivative p).natDegree n
  set χ : ℚ[X] := resultant ((derivative p).map C) (C X - p.map C) (derivative p).natDegree n with hχ
  have w592917 : w935686.map (Int.castRingHom ℚ) = χ := by
    have hφ : (mapRingHom (Int.castRingHom ℚ)).comp (C : ℤ →+* ℤ[X]) =
        (C : ℚ →+* ℚ[X]).comp (Int.castRingHom ℚ) := RingHom.ext_int _ _
    rw [← coe_mapRingHom, ← resultant_map_map, Polynomial.map_map, Polynomial.map_sub,
      Polynomial.map_map, hφ, ← Polynomial.map_map, ← Polynomial.map_map, map_C, coe_mapRingHom, map_X,
      ← derivative_map, hq]
  have w428092 : χ.map (algebraMap ℚ ℂ) = w939661 := by
    refine Polynomial.funext fun w => ?_
    rw [eval_map_algebraMap, hχ, w439282, w430986, eval_mul, eval_C, eval_multiset_prod, hs,
      Multiset.map_map, Multiset.map_map]
    congr 2
    exact Multiset.map_congr rfl fun z _ => by simp
  have w419310 : w935686.map (Int.castRingHom ℂ) = w939661 := by
    rw [← w428092, ← w592917, Polynomial.map_map]
    congr 1
  have w227024 : w939661 ≠ 0 := mul_ne_zero (by simpa using pow_ne_zero _ hlc)
    (Multiset.prod_ne_zero fun h => by
      obtain ⟨a, -, ha⟩ := Multiset.mem_map.1 h
      exact X_sub_C_ne_zero a ha)
  have w549795 : χ ≠ 0 := fun h => w227024 (by rw [← w428092, h, Polynomial.map_zero])
  have hcard : Multiset.card s ≤ n - 1 := by
    rw [hs, Multiset.card_map]
    exact (card_roots' _).trans (by rw [hP', natDegree_map]; exact natDegree_derivative_le p)
  have w795580 : χ.natDegree ≤ n - 1 := by
    rw [← natDegree_map (algebraMap ℚ ℂ), w428092, w430986]
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_multiset_prod_X_sub_C_eq_card]; exact hcard)
  have w119855 : (1 : ℝ) ≤ H := by
    obtain ⟨z, hz, w100591⟩ := hpc n
    have : p.coeff n ≠ 0 := leadingCoeff_ne_zero.2 (fun h => by rw [hn, h, natDegree_zero] at hp1; omega)
    have w333658 : z ≠ 0 := fun h => this (by rw [← w100591, h, Int.cast_zero])
    exact_mod_cast (Int.one_le_abs w333658).trans hz
  set m : ℝ := (P'.roots.map fun z => max 1 ‖z‖).prod with hm
  have hM : w939661.mahlerMeasure ≤ ((n + 1) * H) ^ Multiset.card s * (n * (n * H)) ^ n := by
    have w107972 : w939661.mahlerMeasure = ‖P'.leadingCoeff‖ ^ n * (P'.roots.map fun z => max 1 ‖aeval z p‖).prod := by
      rw [w430986, mahlerMeasure_mul, mahlerMeasure_const, prod_mahlerMeasure_eq_mahlerMeasure_prod,
        Multiset.map_map, hs, Multiset.map_map, norm_pow]
      simp [Function.comp_def, mahlerMeasure_X_sub_C]
    have w432456 : (P'.roots.map fun z => max 1 ‖aeval z p‖).prod ≤ ((n + 1) * H) ^ Multiset.card s * m ^ n := by
      calc _ ≤ (P'.roots.map fun z => ((n + 1) * H : ℝ) * max 1 ‖z‖ ^ n).prod := by
            refine Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => by positivity) fun z _ => max_le ?_ ?_
            · exact one_le_mul_of_one_le_of_one_le (by nlinarith) (one_le_pow₀ (le_max_left _ _))
            · rw [hpz]; exact_mod_cast w644810 w516914.le w006533 z
        _ = _ := by rw [Multiset.prod_map_mul, Multiset.prod_map_pow, Multiset.map_const',
              Multiset.prod_replicate, hs, Multiset.card_map]
    have w432594 : P'.mahlerMeasure ≤ n * (n * H) := by
      refine (mahlerMeasure_le_sum_norm_coeff P').trans ?_
      rw [sum_over_range' P' (fun _ => norm_zero) n
        (by rw [hP', natDegree_map]; exact (natDegree_derivative_le p).trans_lt (by omega))]
      refine (Finset.sum_le_sum (g := fun _ => (n : ℝ) * H) fun i hi => ?_).trans
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
      rw [hP'Q, coeff_derivative, hQ, coeff_map, eq_intCast, norm_mul, Complex.norm_intCast]
      have hi : (i : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hi
      calc |(q.coeff (i + 1) : ℝ)| * ‖(i : ℂ) + 1‖ ≤ H * n := by
            gcongr
            · exact_mod_cast w006533 (i + 1)
            · exact (norm_add_le _ _).trans (by simpa using hi)
        _ = n * H := mul_comm _ _
    calc w939661.mahlerMeasure ≤ ‖P'.leadingCoeff‖ ^ n * (((n + 1) * H) ^ Multiset.card s * m ^ n) := by
          rw [w107972]; gcongr
      _ = ((n + 1) * H) ^ Multiset.card s * P'.mahlerMeasure ^ n := by
          rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, mul_pow, ← hm]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mahlerMeasure_nonneg _) w432594 n) (by positivity)
  refine ⟨χ, w549795, ⟨w795580.trans (by omega), fun i => ⟨w935686.coeff i, ?_, by rw [← w592917, coeff_map, eq_intCast]⟩⟩, ?_, ?_⟩
  ·
    have hc : |(w935686.coeff i : ℝ)| ≤ 2 ^ e * (((n + 1) * H) ^ Multiset.card s * (n * (n * H)) ^ n) := by
      rw [← Complex.norm_intCast, ← eq_intCast (Int.castRingHom ℂ), ← coeff_map, w419310]
      refine (norm_coeff_le_choose_mul_mahlerMeasure i w939661).trans (mul_le_mul ?_ hM
        (mahlerMeasure_nonneg _) (by positivity))
      exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos
        ((natDegree_C_mul_le _ _).trans (by rw [natDegree_multiset_prod_X_sub_C_eq_card]; omega)))
    obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = ((e : ℝ) + 1) ^ 2 * (H + 1) := ⟨_, rfl⟩
    have w713276 : (n : ℝ) ≤ e := by exact_mod_cast hpe
    have he0 : (0 : ℝ) ≤ e := by positivity
    have w143865 : (0 : ℝ) ≤ n := by positivity
    have hE : (n : ℝ) + 1 ≤ (e + 1) ^ 2 := by nlinarith
    have w745764 : (n : ℝ) * n ≤ (e + 1) ^ 2 := by nlinarith
    have w722820 : 1 ≤ Y := hY ▸ one_le_mul_of_one_le_of_one_le (by nlinarith) (by linarith)
    have hK : ((n : ℝ) + 1) * H ≤ Y := hY ▸ mul_le_mul hE (by linarith) (by positivity) (by positivity)
    have hK' : (n : ℝ) * (n * H) ≤ Y := by
      rw [← mul_assoc, hY]; exact mul_le_mul w745764 (by linarith) (by positivity) (by positivity)
    have hb : 2 ^ e * (((n + 1) * H) ^ Multiset.card s * (n * (n * H)) ^ n) ≤ (2 * Y ^ 2 : ℝ) ^ e := by
      calc _ ≤ (2 : ℝ) ^ e * (Y ^ e * Y ^ e) := by
            gcongr
            · exact (pow_le_pow_left₀ (by positivity) hK _).trans (pow_le_pow_right₀ w722820 (by omega))
            · exact (pow_le_pow_left₀ (by positivity) hK' _).trans (pow_le_pow_right₀ w722820 hpe)
        _ = _ := by ring
    have : |(w935686.coeff i : ℝ)| ≤ (w599519 e H : ℝ) := by
      unfold w599519; push_cast; exact hc.trans (hY ▸ hb)
    exact_mod_cast this
  · intro w hw
    rw [hχ, w439282, mul_eq_zero, or_iff_right (pow_ne_zero _ hlc), Multiset.prod_eq_zero_iff] at hw
    obtain ⟨z, hz, hwz⟩ := Multiset.mem_map.1 hw
    refine ⟨z, ?_, sub_eq_zero.1 hwz⟩
    rw [← eval_map_algebraMap]
    exact (mem_roots w928189).1 hz
  · intro z hz
    rw [hχ, w439282]
    refine mul_eq_zero_of_right _ (Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨z, ?_, sub_self _⟩))
    rw [mem_roots w928189, IsRoot, eval_map_algebraMap]
    exact hz

end w387988
