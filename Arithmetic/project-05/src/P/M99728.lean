module
public import P.M95185
public import P.M90300

@[expose] public section

namespace w387988.w514921

open Polynomial w351061 IntermediateField Module Real

private lemma w665090 {z : ℂ} (hz : IsAlgebraic ℚ z) :
    log⁺ ‖z‖ ≤ (minpoly ℚ z).natDegree * w636613 z := by
  have : FiniteDimensional ℚ ℚ⟮z⟯ := adjoin.finiteDimensional hz.isIntegral
  have : NumberField ℚ⟮z⟯ := ⟨⟩
  have h := w280157 ℚ⟮z⟯ ℚ⟮z⟯.val.toRingHom (AdjoinSimple.gen ℚ z)
  simp only [w636613, hz, ↓reduceDIte]
  rw [← adjoin.finrank hz.isIntegral, posLog_eq_log_max_one (norm_nonneg _)]
  simpa using h

private lemma w042845 {z : ℂ} (hz : IsAlgebraic ℚ z) :
    Algebra.natDenominator z ≠ 0 ∧
      log (Algebra.natDenominator z) ≤ (minpoly ℚ z).natDegree * w636613 z := by
  have : FiniteDimensional ℚ ℚ⟮z⟯ := adjoin.finiteDimensional hz.isIntegral
  have : NumberField ℚ⟮z⟯ := ⟨⟩
  set x := AdjoinSimple.gen ℚ z
  have hx : Algebra.natDenominator x ≠ 0 :=
    IsAlgebraic.natDenominator_ne_zero
      ((IsFractionRing.isAlgebraic_iff ℤ ℚ _).mpr (Algebra.IsAlgebraic.isAlgebraic x))
  have hdvd : Algebra.natDenominator z ∣ Algebra.natDenominator x := by
    rw [Algebra.natDenominator_dvd_iff]
    simpa [x] using (Algebra.isIntegral_natDenominator_smul x).algebraMap (B := ℂ)
  have w333658 := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hx hdvd)
  refine ⟨w333658.ne', ?_⟩
  simp only [w636613, hz, ↓reduceDIte]
  rw [← adjoin.finrank hz.isIntegral, ht,
    mul_div_cancel₀ _ (by exact_mod_cast finrank_pos.ne'), Height.logHeight₁_eq_log_mulHeight₁]
  gcongr
  exact (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hx) hdvd)).trans
    (NumberField.natDenominator_le_mulHeight₁ x)

private lemma w531509 {g : ℤ[X]} (hg : g.IsPrimitive) (hg0 : g ≠ 0)
    {b : ℕ} (hb : b ≠ 0)
    (hint : ∀ z ∈ (g.map (Int.castRingHom ℂ)).roots, IsIntegral ℤ ((b : ℂ) * z)) :
    g.leadingCoeff ∣ (b : ℤ) ^ g.natDegree := by
  set a := g.leadingCoeff
  have ha : (a : ℂ) ≠ 0 := by exact_mod_cast leadingCoeff_ne_zero.mpr hg0
  have w428092 : (g.scaleRoots (b : ℤ)).map (Int.castRingHom ℂ) =
      (g.map (Int.castRingHom ℂ)).scaleRoots (b : ℂ) := by
    simpa using map_scaleRoots g (b : ℤ) (Int.castRingHom ℂ) (by simpa using hg0)
  set m : ℂ[X] := C (a : ℂ)⁻¹ * (g.scaleRoots (b : ℤ)).map (Int.castRingHom ℂ)
  have hm : m.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, w428092, leadingCoeff_scaleRoots,
      leadingCoeff_map_of_injective (RingHom.injective_int _)]
    exact inv_mul_cancel₀ ha
  have hroots : m.roots = (g.map (Int.castRingHom ℂ)).roots.map ((b : ℂ) * ·) := by
    rw [roots_C_mul _ (inv_ne_zero ha), w428092,
      roots_scaleRoots _ (isUnit_iff_ne_zero.mpr (by exact_mod_cast hb))]
  have hlift : m ∈ lifts (algebraMap (integralClosure ℤ ℂ) ℂ) :=
    (IsAlgClosed.splits m).mem_lift_of_roots_mem_range hm _ fun w hw => by
      rw [hroots] at hw
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hw
      exact ⟨⟨_, hint z hz⟩, rfl⟩
  have hcoeff (k : ℕ) : a ∣ g.coeff k * (b : ℤ) ^ g.natDegree := by
    obtain ⟨y, hy⟩ := (lifts_iff_coeff_lifts _).mp hlift k
    have hq : IsIntegral ℤ ((g.coeff k * (b : ℤ) ^ (g.natDegree - k) : ℤ) / a : ℚ) := by
      have w062960 : IsIntegral ℤ (m.coeff k) := hy ▸ y.2
      rw [← isIntegral_algebraMap_iff (B := ℂ)]
      convert w062960 using 1
      simp [m, coeff_C_mul, coeff_scaleRoots, div_eq_inv_mul]
    obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
    have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast leadingCoeff_ne_zero.mpr hg0
    refine (Dvd.intro q ?_).trans (mul_dvd_mul_left _ (pow_dvd_pow _ (Nat.sub_le _ k)))
    rw [eq_div_iff ha', algebraMap_int_eq, eq_intCast] at hq
    exact_mod_cast (mul_comm _ _).trans hq
  have hC : C a ∣ C ((b : ℤ) ^ g.natDegree) * g := by
    rw [C_dvd_iff_dvd_coeff]
    intro k
    rw [coeff_C_mul, mul_comm]
    exact hcoeff k
  rw [← dvd_content_iff_C_dvd, content_C_mul, hg.content_eq_one, mul_one] at hC
  exact dvd_normalize_iff.mp hC

theorem w064194 : w864511 := by
  intro g hg hg0
  set P := g.map (Int.castRingHom ℂ)
  set H : ℂ → ℝ := fun z => ((minpoly ℚ z).natDegree : ℝ) * w636613 z
  have hP : P ≠ 0 := (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hg0
  have halg (z : ℂ) (hz : z ∈ P.roots) : IsAlgebraic ℚ z :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mp
      ⟨g, hg0, by rw [aeval_def, eval₂_eq_eval_map]; exact (mem_roots hP).mp hz⟩
  have hden (z : ℂ) (hz : z ∈ P.roots) := w042845 (halg z hz)
  set b := (P.roots.map Algebra.natDenominator).prod with w749989
  have hb : b ≠ 0 := by
    simpa [b, Multiset.prod_eq_zero_iff] using fun z hz => (hden z hz).1
  have hint (z : ℂ) (hz : z ∈ P.roots) : IsIntegral ℤ ((b : ℂ) * z) := by
    obtain ⟨c, hc⟩ : Algebra.natDenominator z ∣ b :=
      Multiset.dvd_prod (Multiset.mem_map_of_mem _ hz)
    have := (isIntegral_algebraMap (R := ℤ) (x := (c : ℤ))).mul
      (Algebra.isIntegral_natDenominator_smul z)
    rw [hc]
    convert this using 1
    simp [nsmul_eq_mul]
    ring
  have hdvd := w531509 hg hg0 hb hint
  have hlc : log ‖P.leadingCoeff‖ ≤ g.natDegree * (P.roots.map H).sum := by
    have ha : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg0
    have hle : |(g.leadingCoeff : ℝ)| ≤ (b : ℝ) ^ g.natDegree := by
      exact_mod_cast Int.le_of_dvd (by positivity) ((abs_dvd _ _).mpr hdvd)
    rw [leadingCoeff_map_of_injective (RingHom.injective_int _), eq_intCast, Complex.norm_intCast]
    calc log |(g.leadingCoeff : ℝ)| ≤ log ((b : ℝ) ^ g.natDegree) :=
          log_le_log (by positivity) hle
      _ = g.natDegree * (P.roots.map fun z => log (Algebra.natDenominator z)).sum := by
          rw [log_pow, w749989, Nat.cast_multiset_prod, log_multiset_prod, Multiset.map_map,
            Multiset.map_map]
          · rfl
          · intro x hx
            obtain ⟨n, hn, rfl⟩ := Multiset.mem_map.mp hx
            obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hn
            exact_mod_cast (hden z hz).1
      _ ≤ g.natDegree * (P.roots.map H).sum := by
          gcongr
          exact Multiset.sum_map_le_sum_map _ _ fun z hz => (hden z hz).2
  calc log P.mahlerMeasure = log ‖P.leadingCoeff‖ + (P.roots.map fun z => log⁺ ‖z‖).sum := by
        rw [← logMahlerMeasure_eq_log_MahlerMeasure,
          logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots]
    _ ≤ g.natDegree * (P.roots.map H).sum + (P.roots.map H).sum := by
        gcongr
        exact Multiset.sum_map_le_sum_map _ _ fun z hz =>
          w665090 (halg z hz)
    _ = ((g.natDegree : ℝ) + 1) * (P.roots.map H).sum := by ring

end w387988.w514921
