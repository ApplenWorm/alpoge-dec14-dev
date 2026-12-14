import P.M03184
import P.M66270
import P.M84576
import P.M31947
import P.M39189

noncomputable section
namespace w439130.w660845.w517469
open NumberField Polynomial w439130.w660845.v827334 w439130.w660845.w517469.v827334
open v896959 (w168457)
open w906888 (w697787)

theorem w534249 {F : Type} [Field F] [NumberField F] {j : ℕ}
    (hj : j ≤ Module.finrank ℚ F) : 2 * ((j : ℝ) + 1) ≤ Real.exp (2 * w697787 F) := by
  have w110546 : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have w627974 : (j : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast hj
  have w463900 := Real.log_nonneg w110546
  have hr := w906888.w904142 F
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have w441559 : (4 : ℝ) ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  calc 2 * ((j : ℝ) + 1) ≤ 4 * Module.finrank ℚ F := by linarith
    _ ≤ Real.exp 2 * Real.exp (Real.log (Module.finrank ℚ F)) := by
        rw [Real.exp_log (by linarith)]
        exact mul_le_mul_of_nonneg_right w441559 (by linarith)
    _ = Real.exp (2 + Real.log (Module.finrank ℚ F)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (2 * w697787 F) := by
        refine Real.exp_le_exp.2 ?_
        unfold w697787
        linarith

theorem w830226 : v827334 := by
  intro a N l F _ _ G s t hD hirr hat
  classical
  have w795580 := hD.shape.deg
  have hN2 := hD.N2
  have w350689 := hD.a1
  have hN1 : 1 ≤ N := by omega
  have hD1 : v999155 a N 0 (w381272 (l : F) G) := w197845 hD
  have w285868 : D.w672347 (w381272 (l : F) G) t (s + l * t) = 0 := by rw [w665519]; exact hat
  have w875608 := w034074 (algebraMap F (AlgebraicClosure F)) hirr (l : F)
  obtain ⟨j, w080892, -, hw⟩ := w439130.D.w502946.w083346 t (1 : F[X]) one_ne_zero
  have w959299 : j ≤ Module.finrank ℚ F := by simpa using w080892
  obtain ⟨m, y, hm0, hlm, hy⟩ := w906888.w823639 F ((_ : ℕ) × ℕ)
    (G.support.sigma fun i => (G.coeff i).support) (fun p => (G.coeff p.1).coeff p.2)
  have hsum : ∑ p ∈ G.support.sigma (fun i => (G.coeff i).support), w351061.ht ((G.coeff p.1).coeff p.2) =
      v605318 G := by
    rw [Finset.sum_sigma]
    rfl
  rw [hsum] at hlm hy
  have hfe := w906888.w602543 (F := F)
  have w398725 : ∀ f : F[X], 0 ≤ w439130.D.v074802 f := fun f => Finset.sum_nonneg fun _ _ => w439130.D.w991617.w091275 _
  have w306050 : 0 ≤ v605318 G := Finset.sum_nonneg fun i _ => w398725 _
  set w858269 : ℝ := v605318 G + 2 * w697787 F with w015746
  have hB0 : 0 ≤ w858269 := by rw [w015746]; linarith
  have h0 : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  set S := (algebraMap (𝓞 F) F).range with hS
  set c : F := (m : F) with w839225
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := FaithfulSMul.algebraMap_injective _ _
  have hc : c ≠ 0 := fun h => hm0 (hinj (by rw [map_zero]; exact h))
  have w351207 : c ∈ S := ⟨m, rfl⟩
  have w270960 : house c ≤ Real.exp w858269 := (w439130.D.w980936.w763970 m).trans (Real.exp_le_exp.2 hlm)
  have w568790 : ∀ i k, c * (G.coeff i).coeff k ∈ S ∧ house (c * (G.coeff i).coeff k) ≤ Real.exp w858269 := by
    intro i k
    by_cases hmem : (⟨i, k⟩ : (_ : ℕ) × ℕ) ∈ G.support.sigma fun i => (G.coeff i).support
    · obtain ⟨hy1, hy2⟩ := hy _ hmem
      have w367058 : (y ⟨i, k⟩ : F) = c * (G.coeff i).coeff k := hy1
      rw [← w367058]
      exact ⟨⟨y _, rfl⟩, (w439130.D.w980936.w763970 _).trans (Real.exp_le_exp.2 hy2)⟩
    · have hz : (G.coeff i).coeff k = 0 := by
        simp only [Finset.mem_sigma, Polynomial.mem_support_iff, not_and_or, not_not] at hmem
        rcases hmem with h | h
        · rw [h, coeff_zero]
        · exact h
      rw [hz, mul_zero, h0]
      exact ⟨S.zero_mem, (Real.exp_pos _).le⟩
  have w595325 : (C (C c) * G).natDegree ≤ N := (natDegree_C_mul_le _ _).trans w795580.le
  have w321185 : ∀ i k, c * ((w381272 (l : F) G).coeff i).coeff k ∈ S ∧
      house (c * ((w381272 (l : F) G).coeff i).coeff k) ≤ (N + 1) * ((2 * (l + 1)) ^ N * Real.exp w858269) := by
    intro i k
    have h := w646067 (l := l) S w595325 (Real.exp_pos w858269).le
      (fun i k => by rw [coeff_C_mul, coeff_C_mul]; exact (w568790 i k).1)
      (fun i k => by rw [coeff_C_mul, coeff_C_mul]; exact (w568790 i k).2) i k
    rwa [w914731, w680900, coeff_C_mul, coeff_C_mul] at h
  set w979360 := w381272 (l : F) G with w417284
  have w717103 := hD1.shape.deg
  have w357644 := hD1.shape.monic
  set r : F := -(j : F) with hr
  set w639849 : F[X][X] := (w979360.map (shift r)).scaleRoots (C c) with hGf
  have hDf : v999155 a N 0 w639849 := w185034 (w891720 hD1 r) hc
  have w639332 : ∀ i k, (w639849.coeff i).coeff k = (taylor r (w979360.coeff i)).coeff k * c ^ (N - i) := by
    intro i k
    rw [hGf, coeff_scaleRoots, coeff_map, natDegree_map_eq_of_injective (w782016 r), w717103, ← C_pow,
      coeff_mul_C, w921992]
  have hfac : ∀ i k, i < N → (w639849.coeff i).coeff k = (taylor r (C c * w979360.coeff i)).coeff k * c ^ (N - i - 1) := by
    intro i k hi
    have hp : c ^ (N - i) = c * c ^ (N - i - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [w639332, taylor_mul, taylor_C, coeff_C_mul, hp]
    ring
  have hrS : r ∈ S := S.neg_mem (natCast_mem S j)
  have hint' : ∀ i k, (w639849.coeff i).coeff k ∈ S := by
    intro i k
    rcases lt_trichotomy i N with hi | hi | hi
    · rw [hfac i k hi]
      refine S.mul_mem (w589723 S hrS (fun n => ?_) k) (S.pow_mem w351207 _)
      rw [coeff_C_mul]
      exact (w321185 i n).1
    · have h1 : w979360.coeff i = 1 := by rw [hi, ← w717103]; exact w357644.coeff_natDegree
      rw [w639332, h1, taylor_one, hi, Nat.sub_self, pow_zero, mul_one, coeff_C]
      split_ifs
      · exact S.one_mem
      · exact S.zero_mem
    · rw [w639332, coeff_eq_zero_of_natDegree_lt (p := w979360) (n := i) (by omega), map_zero, coeff_zero, zero_mul]
      exact S.zero_mem
  set w971503 : ℝ := (N + 1) * ((2 * (l + 1)) ^ N * Real.exp w858269) with hB1
  have w080312 : 0 ≤ w971503 := by positivity
  have w115161 : ∀ i k, i < N → house ((w639849.coeff i).coeff k) ≤
      ((a * N : ℕ) + 1) * ((2 * (j + 1)) ^ (a * N) * w971503) * Real.exp w858269 ^ (N - 1) := by
    intro i k hi
    rw [hfac i k hi]
    refine (house_mul_le _ _).trans (mul_le_mul ?_ ?_ (house_nonneg _) (by positivity))
    · refine w764378 ?_ w080312 (fun n => ?_) j k
      · exact (natDegree_C_mul_le _ _).trans ((hD1.shape.wt i).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
      · rw [coeff_C_mul]
        exact (w321185 i n).2
    · refine (house_pow _ _).le.trans ((pow_le_pow_left₀ (house_nonneg _) w270960 _).trans ?_)
      exact pow_le_pow_right₀ (Real.one_le_exp hB0) (by omega)
  set X : ℝ := v605318 G + Real.log (l + 1) + w697787 F with hX
  have w502370 : 0 ≤ Real.log ((l : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)])
  have hX1 : 1 ≤ X := by rw [hX]; linarith
  have hbase : v929462 a N 1 = 30 * a * N ^ 2 * 1 := by unfold v929462; push_cast; ring
  have w350021 : (1 : ℝ) ≤ a := by exact_mod_cast w350689
  have w751008 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hPR : (0 : ℝ) ≤ a * N := by positivity
  have w003307 : (N : ℝ) ≤ a * N := by nlinarith
  have w531877 : 9 * ((a : ℝ) * N) ≤ v929462 a N 1 ^ 3 := by
    have hb1 : 9 * ((a : ℝ) * N) ≤ v929462 a N 1 := by rw [hbase]; nlinarith
    have w663708 : (1 : ℝ) ≤ v929462 a N 1 := by linarith
    exact hb1.trans (le_self_pow₀ w663708 (by norm_num))
  set E : ℝ := a * N + a * N * (2 * w697787 F) + N + N * (1 + Real.log (l + 1)) + N * w858269 with hE
  have w669738 : E ≤ 9 * ((a : ℝ) * N) * X := by
    have hfX : w697787 F ≤ X := by rw [hX]; linarith
    have w764872 : Real.log ((l : ℝ) + 1) ≤ X := by rw [hX]; linarith
    have w611673 : v605318 G ≤ X := by rw [hX]; linarith
    have w456038 : (a : ℝ) * N * 1 ≤ a * N * X := mul_le_mul_of_nonneg_left hX1 hPR
    have w475049 : (a : ℝ) * N * w697787 F ≤ a * N * X := mul_le_mul_of_nonneg_left hfX hPR
    have w303567 : (N : ℝ) * X ≤ a * N * X := mul_le_mul_of_nonneg_right w003307 (by linarith)
    have w824431 : (N : ℝ) * 1 ≤ N * X := mul_le_mul_of_nonneg_left hX1 (by linarith)
    have w353047 : (N : ℝ) * Real.log (l + 1) ≤ N * X := mul_le_mul_of_nonneg_left w764872 (by linarith)
    have w629055 : (N : ℝ) * v605318 G ≤ N * X := mul_le_mul_of_nonneg_left w611673 (by linarith)
    have w839076 : (N : ℝ) * w697787 F ≤ N * X := mul_le_mul_of_nonneg_left hfX (by linarith)
    rw [hE, w015746]
    nlinarith
  have w728137 : ((a * N : ℕ) + 1) * ((2 * (j + 1)) ^ (a * N) * w971503) * Real.exp w858269 ^ (N - 1) ≤
      Real.exp (v929462 a N 1 ^ 3 * X) := by
    have e1 : ((a * N : ℕ) : ℝ) + 1 ≤ Real.exp (a * N) := by
      have := Real.add_one_le_exp ((a * N : ℕ) : ℝ)
      push_cast at this ⊢
      exact this
    have e2 : (2 * ((j : ℝ) + 1)) ^ (a * N) ≤ Real.exp (a * N * (2 * w697787 F)) := by
      have h := pow_le_pow_left₀ (by positivity) (w534249 w959299) (a * N)
      rw [← Real.exp_nat_mul] at h
      push_cast at h
      exact h
    have w694113 : (N : ℝ) + 1 ≤ Real.exp N := Real.add_one_le_exp _
    have w033666 : (2 * ((l : ℝ) + 1)) ^ N ≤ Real.exp (N * (1 + Real.log (l + 1))) := by
      have h2 : 2 * ((l : ℝ) + 1) ≤ Real.exp (1 + Real.log (l + 1)) := by
        rw [Real.exp_add, Real.exp_log (by positivity)]
        have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        exact mul_le_mul_of_nonneg_right he1 (by positivity)
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) h2 N
    have w574061 : Real.exp w858269 * Real.exp w858269 ^ (N - 1) = Real.exp (N * w858269) := by
      rw [← pow_succ', Nat.sub_add_cancel hN1, Real.exp_nat_mul]
    calc ((a * N : ℕ) + 1) * ((2 * (j + 1)) ^ (a * N) * w971503) * Real.exp w858269 ^ (N - 1)
        = (((a * N : ℕ) : ℝ) + 1) * (2 * ((j : ℝ) + 1)) ^ (a * N) * ((N : ℝ) + 1) * (2 * ((l : ℝ) + 1)) ^ N *
            (Real.exp w858269 * Real.exp w858269 ^ (N - 1)) := by
          rw [hB1]
          ring
      _ ≤ Real.exp (a * N) * Real.exp (a * N * (2 * w697787 F)) * Real.exp N *
            Real.exp (N * (1 + Real.log (l + 1))) * Real.exp (N * w858269) := by
          rw [w574061]
          gcongr
      _ = Real.exp E := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (v929462 a N 1 ^ 3 * X) := by
          refine Real.exp_le_exp.2 (w669738.trans ?_)
          exact mul_le_mul_of_nonneg_right w531877 (by linarith)
  have w722347 : 0 ≤ v929462 a N 1 ^ 3 * X := by
    have : (0 : ℝ) ≤ v929462 a N 1 := by rw [hbase]; positivity
    exact mul_nonneg (pow_nonneg this 3) (by linarith)
  have w471838 : ∀ i k, house ((w639849.coeff i).coeff k) ≤ Real.exp (v929462 a N 1 ^ 3 * X) := by
    intro i k
    rcases lt_or_ge i N with hi | hi
    · exact (w115161 i k hi).trans w728137
    · have h1 : house ((w639849.coeff i).coeff k) ≤ 1 := by
        rw [w639332]
        rcases eq_or_lt_of_le hi with hi | hi
        · have h1 : w979360.coeff i = 1 := by rw [← hi, ← w717103]; exact w357644.coeff_natDegree
          rw [h1, taylor_one, ← hi, Nat.sub_self, pow_zero, mul_one, coeff_C]
          split_ifs
          · rw [← Nat.cast_one (R := F), w439130.D.w773364, Nat.cast_one]
          · rw [h0]
            norm_num
        · rw [coeff_eq_zero_of_natDegree_lt (p := w979360) (n := i) (by omega), map_zero, coeff_zero, zero_mul, h0]
          norm_num
      exact h1.trans (Real.one_le_exp w722347)
  have hlift : w639849 ∈ lifts (mapRingHom (algebraMap (𝓞 F) F)) := by
    refine (lifts_iff_coeff_lifts w639849).2 fun i => ?_
    obtain ⟨q, hq⟩ := (mem_lifts (w639849.coeff i)).1 ((lifts_iff_coeff_lifts _).2 fun k => RingHom.mem_range.1 (hint' i k))
    exact ⟨q, hq⟩
  obtain ⟨w452882, w498175⟩ := (mem_lifts w639849).1 hlift
  have w974735 : up w452882 = w639849 := w498175
  have w642015 : Function.Injective (mapRingHom (algebraMap (𝓞 F) F)) := map_injective _ hinj
  have w353262 : v088177 a N w452882 := by
    have hs := hDf.shape
    rw [← w498175] at hs
    refine ⟨monic_of_injective w642015 hs.monic, ?_, fun i => ?_⟩
    · rw [← natDegree_map_eq_of_injective w642015 w452882]
      exact hs.deg
    · have h := hs.wt i
      rw [coeff_map, coe_mapRingHom, natDegree_map_eq_of_injective hinj] at h
      exact h
  set ι := algebraMap F (AlgebraicClosure F) with hι
  have hcomm : (mapRingHom ι).comp (shift r) = (shift (ι r)).comp (mapRingHom ι) := by
    refine RingHom.ext fun p => ?_
    simp only [RingHom.comp_apply, coe_mapRingHom, w921992, map_taylor]
  have w428092 : w639849.map (mapRingHom ι) = ((w979360.map (mapRingHom ι)).map (shift (ι r))).scaleRoots (C (ι c)) := by
    have hlc : (mapRingHom ι) (w979360.map (shift r)).leadingCoeff ≠ 0 := by
      rw [(w357644.map (shift r)).leadingCoeff, map_one]
      exact one_ne_zero
    rw [hGf, map_scaleRoots _ _ _ hlc, Polynomial.map_map, hcomm, ← Polynomial.map_map, coe_mapRingHom, map_C]
  have w820398 : Irreducible (w639849.map (mapRingHom ι)) := by
    rw [w428092]
    exact w655675 (w046641 w875608 _)
      (Polynomial.isUnit_C.2 (Ne.isUnit ((map_ne_zero ι).2 hc)))
  have w167635 : D.w672347 w639849 (t + j) (c * (s + l * t)) = 0 := by
    have w994122 : shift r (C (s + l * t)) = C (s + l * t) := taylor_C r _
    have w740315 : (w979360.eval (C (s + l * t))).eval t = 0 := w285868
    show (w639849.eval (C (c * (s + l * t)))).eval (t + j) = 0
    rw [hGf, C_mul, scaleRoots_eval_mul, eval_map, ← w994122, eval₂_at_apply, eval_mul, w921992, taylor_eval, hr,
      add_neg_cancel_right, w740315, mul_zero]
  refine ⟨w452882, j, c * (s + l * t), w353262, w974735 ▸ hDf, w974735 ▸ w820398, fun i k => ?_, w974735 ▸ w167635, w959299, fun φ => ?_⟩
  · have w573381 : (((w452882.coeff i).coeff k : 𝓞 F) : F) = (w639849.coeff i).coeff k := by
      rw [← w974735]
      simp only [up, coeff_map, coe_mapRingHom]
    refine w439130.D.w980936.w212577 _ w722347 ?_
    rw [w573381]
    exact w471838 i k
  · have h := hw (InfinitePlace.mk φ)
    rwa [InfinitePlace.apply] at h

end w439130.w660845.w517469
