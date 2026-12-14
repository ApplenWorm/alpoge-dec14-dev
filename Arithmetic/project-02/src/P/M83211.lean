import P.M69287

noncomputable section

namespace w439130.w705092.w113691

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open w439130.w705092.Field w439130.w705092.w541206

theorem w014466 {K : Type} [Field K] (P : ValuationSubring K) (a : K) (m : ℕ)
    (hm : m ≠ 0) (ha : a ^ m ∈ P) : a ∈ P := by
  rw [← ValuationSubring.valuation_le_one_iff] at ha ⊢
  rwa [map_pow, pow_le_one_iff hm] at ha

theorem w539227 {κ K K' : Type} [Field κ] [Field K] [Field K'] [Algebra κ K]
    [Algebra K K'] [Algebra κ K'] [IsScalarTower κ K K'] (G : κ[X]) (x y f : K) (w : K') (n : ℕ)
    (hn : 0 < n) (hxy : IntermediateField.adjoin κ {x, y} = ⊤) (hy : y ^ 2 = aeval x G)
    (hw : w ^ n = algebraMap K K' f) (hgen : K⟮w⟯ = ⊤) :
    FiniteDimensional κ⟮algebraMap K K' x⟯ K' := by
  set ι : K →ₐ[κ] K' := IsScalarTower.toAlgHom κ K K' with hι
  set φ := algebraMap K K' x with hφ
  set E := κ⟮φ⟯ with hE
  have w730344 : φ ∈ E := IntermediateField.mem_adjoin_simple_self κ φ
  have w169984 : ι x = φ := rfl
  have w003583 : ι y = algebraMap K K' y := rfl
  have hyI : IsIntegral E (algebraMap K K' y) := by
    refine IsIntegral.of_pow (n := 2) two_pos ?_
    have h1 : algebraMap E K' (aeval (⟨φ, w730344⟩ : E) G) = aeval φ G := by
      rw [IntermediateField.algebraMap_apply]
      exact (aeval_algHom_apply E.val (⟨φ, w730344⟩ : E) G).symm
    have h2 : algebraMap K K' y ^ 2 = aeval φ G := by
      rw [← w003583, ← map_pow, hy, ← aeval_algHom_apply, w169984]
    rw [h2, ← h1]
    exact isIntegral_algebraMap
  have w428092 : ∀ z : K, algebraMap K K' z ∈ IntermediateField.adjoin κ {φ, algebraMap K K' y} := by
    intro z
    have hz : z ∈ IntermediateField.adjoin κ {x, y} := hxy ▸ IntermediateField.mem_top
    have h3 : ι z ∈ (IntermediateField.adjoin κ {x, y}).map ι := ⟨z, hz, rfl⟩
    rwa [IntermediateField.adjoin_map, Set.image_pair, w169984, w003583] at h3
  have hfI : IsIntegral E (algebraMap K K' f) := by
    have w615586 := IntermediateField.adjoin.finiteDimensional hyI
    have hle : IntermediateField.adjoin κ {φ, algebraMap K K' y} ≤
        (E⟮algebraMap K K' y⟯).restrictScalars κ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro z (rfl | rfl)
      · exact IntermediateField.algebraMap_mem _ (⟨φ, w730344⟩ : E)
      · exact IntermediateField.mem_adjoin_simple_self E _
    have hm : algebraMap K K' f ∈ E⟮algebraMap K K' y⟯ := hle (w428092 f)
    have h4 : IsIntegral E (⟨_, hm⟩ : E⟮algebraMap K K' y⟯) := IsIntegral.of_finite E _
    exact IntermediateField.isIntegral_iff.1 h4
  have hwI : IsIntegral E w := IsIntegral.of_pow hn (hw ▸ hfI)
  have hfd : FiniteDimensional E E⟮algebraMap K K' y, w⟯ :=
    IntermediateField.finiteDimensional_adjoin_pair hyI hwI
  have w264725 : ∀ z : K', z ∈ E⟮algebraMap K K' y, w⟯ := by
    let M : IntermediateField K K' :=
      ((E⟮algebraMap K K' y, w⟯).restrictScalars κ).toSubfield.toIntermediateField (fun z => by
        have hle : IntermediateField.adjoin κ {φ, algebraMap K K' y} ≤
            (E⟮algebraMap K K' y, w⟯).restrictScalars κ := by
          rw [IntermediateField.adjoin_le_iff]
          rintro u (rfl | rfl)
          · exact IntermediateField.algebraMap_mem _ (⟨φ, w730344⟩ : E)
          · exact IntermediateField.subset_adjoin E _ (by simp)
        exact hle (w428092 z))
    have w777156 : w ∈ M := IntermediateField.subset_adjoin E _ (by simp)
    have hle : K⟮w⟯ ≤ M := IntermediateField.adjoin_simple_le_iff.2 w777156
    intro z
    have hz : z ∈ M := hle (hgen ▸ IntermediateField.mem_top)
    exact hz
  have htop : E⟮algebraMap K K' y, w⟯ = ⊤ := eq_top_iff.2 fun z _ => w264725 z
  rw [htop] at hfd
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

theorem w638815 : w416464 := by
  intro b w065420 w488423 w976250 w405148 κ K K' _ _ _ _ _ _ _ n t x y w560020 hn hnd hH
  have w911673 : (6 : κ) ≠ 0 := left_ne_zero_of_mul hnd
  have ht : t * (t + 1) * (3 * t - 1) * (t - 3) ≠ 0 := right_ne_zero_of_mul hnd
  have hK : w782387 κ K 2 := b.w452614 κ K 2 (v220501 t) x y ((b.w297097 κ t w911673).1 ht) hH
  obtain ⟨⟨i, j, w157548, hoff⟩, q, ⟨s, hs⟩, w190203, w094685⟩ := w405148 κ K t x y hnd hH
  set f := v738330 (algebraMap κ K t) x y with hf
  have w143865 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  refine ⟨?_, fun w hw => ?_⟩
  · obtain ⟨hi1, -, -, hif, w410702, w122445, w304908⟩ := w157548
    have w029106 : f ≠ 0 := by
      intro h0
      rw [h0, map_zero, HahnSeries.order_zero] at hif
      norm_num at hif
    intro d h hd hdn heq
    have w767044 : h ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega)] at heq
      exact w029106 (pow_eq_zero_iff (by omega) |>.1 heq.symm)
    have w472461 : ∀ l : K →ₐ[κ] κ⸨X⸩, (2 * n : ℕ) * (l h).order = (2 * d : ℕ) * (l f).order := by
      intro l
      rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← HahnSeries.order_pow, ← HahnSeries.order_pow, ← map_pow,
        ← map_pow, heq]
    have w969821 := w472461 j
    have w642795 := w472461 i
    rw [w410702] at w969821
    rw [hif] at w642795
    push_cast at w969821 w642795
    set w476852 := (j h).order
    set w354858 := (i h).order
    have hnz : (0 : ℤ) < n := by exact_mod_cast w143865
    have w441784 : (0 : ℤ) < d := by exact_mod_cast hd
    have w288515 : (d : ℤ) < n := by exact_mod_cast hdn
    have w259725 : (n : ℤ) * w476852 = -4 * d := by linarith
    have w981209 : (n : ℤ) * w354858 = 4 * d := by linarith
    have hsum : w354858 = -w476852 := by
      have : (n : ℤ) * (w354858 + w476852) = 0 := by linarith
      rcases mul_eq_zero.1 this with h1 | h1
      · omega
      · omega
    have hneg : w476852 < 0 := by nlinarith
    have hgt : -4 < w476852 := by nlinarith
    have hPf : ∀ P : ValuationSubring K, (∀ a, algebraMap κ K a ∈ P) → (∃ y ∈ P, (i y).order < 0) →
        (∃ y ∈ P, (j y).order < 0) → h ∈ P ∧ h⁻¹ ∈ P := by
      intro P hP hPi w855329
      refine ⟨w014466 P h (2 * n) (by omega) ?_,
        w014466 P h⁻¹ (2 * n) (by omega) ?_⟩
      · rw [heq]; exact P.pow_mem (w122445 P hP hPi w855329) _
      · rw [inv_pow, heq, ← inv_pow]; exact P.pow_mem (w304908 P hP hPi w855329) _
    have hPL := (b.w160900 κ K 2 i hK hi1).2
    have w671371 : w096939 j h := by
      intro P hP w855329
      by_cases hPi : ∃ z ∈ P, (i z).order < 0
      · exact (hPf P hP hPi w855329).1
      · push Not at hPi
        exact hPL P hP hPi h (by omega)
    obtain ⟨h1, h2⟩ := hoff h w671371
    have h3 : w476852 = -3 := by omega
    have hg : w096939 j (f * h⁻¹) := by
      intro P hP w855329
      by_cases hPi : ∃ z ∈ P, (i z).order < 0
      · exact mul_mem (w122445 P hP hPi w855329) (hPf P hP hPi w855329).2
      · push Not at hPi
        refine hPL P hP hPi _ ?_
        have := HahnSeries.order_mul ((map_ne_zero i).2 (mul_ne_zero w029106 (inv_ne_zero w767044)))
          ((map_ne_zero i).2 w767044)
        rw [← map_mul, inv_mul_cancel_right₀ w767044, hif] at this
        push_cast at this
        omega
    have := HahnSeries.order_mul ((map_ne_zero j).2 (mul_ne_zero w029106 (inv_ne_zero w767044)))
      ((map_ne_zero j).2 w767044)
    rw [← map_mul, inv_mul_cancel_right₀ w767044, w410702] at this
    push_cast at this
    exact (hoff _ hg).1 (by omega)
  · obtain ⟨j', w927125, -, -⟩ := w488423 κ K K' n f w q 1 hn hw one_ne_zero w190203 (by rw [w094685, one_pow])
    have hunif : ∃ s', (j' s').order = 1 := ⟨algebraMap K K' s, by rw [w927125, hs]⟩
    have hfd := w539227 (v220501 t) x y f w n w143865 hH.2.2 hH.2.1 hw.1 hw.2.1
    obtain ⟨g', hg'⟩ := w065420 κ K' (algebraMap K K' x) j' hfd hunif
    have he := w976250 κ K K' 2 g' n 4 f w i j w560020 hn hK w157548 hw hg'
    have e : 2 * n + 1 - n.gcd 4 = g' := by omega
    rwa [e]

end w439130.w705092.w113691
