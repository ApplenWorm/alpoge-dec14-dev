import Mathlib
import P.M33870
import P.M20871
import P.M71685
import P.M58045
import P.M64010
import P.M64436
import P.M96595
import P.M92301
import P.M48102
import P.M03360
import P.M82430

namespace v648205.w538264

open NumberField NumberField.InfinitePlace Complex Filter Topology

noncomputable section

variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
  [IsGalois K K']

private theorem w332069 {S : Type} [CommRing S] (P : Ideal S) (hP : P.IsPrime) :
    ∀ a : ℕ, a ≠ 0 → (a : S) ∈ P → ∃ ℓ ∈ a.primeFactors, (ℓ : S) ∈ P := by
  refine Nat.recOnMul (motive := fun a => a ≠ 0 → (a : S) ∈ P → ∃ ℓ ∈ a.primeFactors, (ℓ : S) ∈ P)
    ?_ ?_ ?_ ?_
  · intro h
    exact absurd rfl h
  · intro _ h
    rw [Nat.cast_one] at h
    exact absurd ((Ideal.eq_top_iff_one P).mpr h) hP.ne_top
  · intro p hp _ h
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, dvd_rfl, hp.ne_zero⟩, h⟩
  · intro a b ha hb hab h
    rw [Nat.cast_mul] at h
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hab
    have w055743 : b ≠ 0 := right_ne_zero_of_mul hab
    rcases hP.mem_or_mem h with h | h
    · obtain ⟨ℓ, hℓ, w561178⟩ := ha ha0 h
      exact ⟨ℓ, Nat.primeFactors_mono (dvd_mul_right a b) hab hℓ, w561178⟩
    · obtain ⟨ℓ, hℓ, w561178⟩ := hb w055743 h
      exact ⟨ℓ, Nat.primeFactors_mono (dvd_mul_left b a) hab hℓ, w561178⟩

private theorem w602180 {S : Type} [CommRing S] (P : Ideal S) (hP : P.IsPrime) (ℓ a : ℕ)
    (hℓ : ℓ.Prime) (w561178 : (ℓ : S) ∈ P) (w745873 : (a : S) ∈ P) : ℓ ∣ a := by
  by_contra h
  have hc : IsCoprime (ℓ : ℤ) (a : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((hℓ.coprime_iff_not_dvd).mpr h)
  obtain ⟨u, v, huv⟩ := hc.map (Int.castRingHom S)
  apply hP.ne_top
  rw [Ideal.eq_top_iff_one, ← huv]
  simp only [eq_intCast, Int.cast_natCast]
  exact P.add_mem (P.mul_mem_left _ w561178) (P.mul_mem_left _ w745873)

private theorem w462815 {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K']
    [Algebra K K'] [IsGalois K K'] (c' : w043154 K') :
    ∃ T : Finset ℕ, (∀ ℓ ∈ T, ℓ.Prime) ∧
      (∀ p : Ideal (𝓞 K), p.IsMaximal → w507089.w988379 K K' p → ∃ ℓ ∈ T, (ℓ : 𝓞 K) ∈ p) ∧
      (∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K'),
        (∀ ℓ ∈ T, ¬ ℓ ∣ Ideal.absNorm v.asIdeal) → IsCoprime v.asIdeal c'.modulus) := by
  obtain ⟨R, hR⟩ := w507089.w836705.w613759 (K := K) (M := K')
  have w221876 : ∀ p ∈ R, Ideal.absNorm p ≠ 0 := fun p hp => by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact Ring.ne_bot_of_isMaximal_of_not_isField ((hR p).1 hp).1 (RingOfIntegers.not_isField K)
  have hm0 : Ideal.absNorm c'.modulus ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact c'.w980209
  have w595136 : Ideal.absNorm c'.modulus * ∏ p ∈ R, Ideal.absNorm p ≠ 0 :=
    mul_ne_zero hm0 (Finset.prod_ne_zero_iff.mpr w221876)
  refine ⟨(Ideal.absNorm c'.modulus * ∏ p ∈ R, Ideal.absNorm p).primeFactors,
    fun ℓ hℓ => (Nat.mem_primeFactors.mp hℓ).1, ?_, ?_⟩
  · intro p hp w092302
    have w718960 : p ∈ R := (hR p).2 ⟨hp, w092302⟩
    obtain ⟨ℓ, hℓ, w363775⟩ :=
      w332069 p hp.isPrime _ (w221876 p w718960) (Ideal.absNorm_mem p)
    exact ⟨ℓ, Nat.primeFactors_mono (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ w718960) _) w595136 hℓ,
      w363775⟩
  · intro v w573381
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra w713276
    have hle : c'.modulus ≤ v.asIdeal :=
      calc c'.modulus ≤ v.asIdeal ⊔ c'.modulus := le_sup_right
        _ = v.asIdeal := (v.isMaximal.eq_of_le w713276 le_sup_left).symm
    have w961853 : Ideal.absNorm v.asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact v.ne_bot
    obtain ⟨ℓ, hℓ, w127989⟩ := w332069 v.asIdeal v.isPrime _ w961853 (Ideal.absNorm_mem _)
    have w363775 := Nat.mem_primeFactors.mp hℓ
    have hdvd : ℓ ∣ Ideal.absNorm c'.modulus :=
      w602180 v.asIdeal v.isPrime ℓ _ w363775.1 w127989 (hle (Ideal.absNorm_mem _))
    exact w573381 ℓ (Nat.mem_primeFactors.mpr ⟨w363775.1, dvd_mul_of_dvd_left hdvd _, w595136⟩) w363775.2.1

theorem w515752 (hr : w590000) (hhk : w632576)
    (hab : ∀ a b : Gal(K'/K), a * b = b * a) (c : w043154 K) (c' : w043154 K')
    (hc' : ∀ I : Ideal (𝓞 K'), c'.toFun I = c.toFun (Ideal.relNorm (𝓞 K) I))
    (d : (Gal(K'/K) →* ℂˣ) → w043154 K)
    (hd : ∀ χ I, (d χ).toFun I = c.toFun I * (w636409.w043416 hr χ).toFun I)
    (hp : c'.v137734) :
    ∃ χ : Gal(K'/K) →* ℂˣ, (d χ).v137734 := by
  classical
  by_contra w713276
  push Not at w713276
  obtain ⟨T, w337249, w048925, w431869⟩ := w462815 (K := K) c'
  have hΛ : ∀ n : ℕ, (∀ ℓ ∈ T, ¬ ℓ ∣ n) →
      (w043154.v122109 K').v471415 n = ∑ χ ∈ w636409.w203552 K K', (d χ).v471415 n := by
    intro n hn
    rw [← w621119 hr hab c c' hc' d hd T w048925 n hn]
    unfold w043154.v471415
    refine finsum_congr fun v => Finset.sum_congr rfl fun k hk => ?_
    split_ifs with h
    · have w578897 : k ≠ 0 := by
        have := (Finset.mem_Icc.mp hk).1
        omega
      have hcop : IsCoprime v.asIdeal c'.modulus :=
        w431869 v fun ℓ hℓ w672845 => hn ℓ hℓ (by rw [← h]; exact dvd_pow w672845 w578897)
      rw [hp v.asIdeal v.ne_bot hcop]
      rfl
    · rfl
  choose f hfd hfeq using fun χ : Gal(K'/K) →* ℂˣ => w434814 hhk (d χ)
  choose A w057948 w346887 w459112 using fun χ : Gal(K'/K) →* ℂˣ => w454555 (d χ) T w337249
  obtain ⟨A1, w539817, w002194, w588308⟩ := w454555 (w043154.v122109 K') T w337249
  have hsum : ∀ χ : Gal(K'/K) →* ℂˣ, ∀ s : ℂ, 1 < s.re → LSeriesSummable
      (fun n ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then (d χ).v471415 n / (Real.log n : ℂ) else 0) s := by
    intro χ s hs
    have hg : LSeriesSummable ((1 / (Real.log 2 : ℂ)) • (d χ).v471415) s :=
      (w043154.w315403 (d χ) hs).smul _
    refine Summable.of_norm_bounded (Summable.norm hg) fun n => LSeries.norm_term_le s ?_
    have w667311 : 0 < Real.log 2 := Real.log_pos one_lt_two
    simp only [Pi.smul_apply, smul_eq_mul]
    split_ifs
    · rcases lt_or_ge n 2 with hn | hn
      · interval_cases n <;> simp <;> positivity
      · have w463900 : Real.log 2 ≤ Real.log n := Real.log_le_log two_pos (by exact_mod_cast hn)
        rw [norm_div, norm_mul, norm_div, norm_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos w667311, abs_of_pos (w667311.trans_le w463900),
          one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (norm_nonneg _) w667311 w463900
    · rw [norm_zero]
      exact norm_nonneg _
  have w759487 : ∀ s : ℂ, 1 < s.re →
      A1 s * dedekindZeta K' s = ∏ χ ∈ w636409.w203552 K K', A χ s * f χ s := by
    intro s hs
    have h1 : ∀ χ : Gal(K'/K) →* ℂˣ, A χ s * f χ s = exp (LSeries
        (fun n ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then (d χ).v471415 n / (Real.log n : ℂ) else 0) s) := by
      intro χ
      rw [hfeq χ s hs]
      simp only [w713276 χ, ↓reduceIte, one_mul]
      exact w459112 χ s hs
    rw [Finset.prod_congr rfl fun χ _ => h1 χ, ← Complex.exp_sum,
      ← LSeries_sum fun χ _ => hsum χ s hs, ← w043154.w618041 (K := K') s, w588308 s hs]
    congr 2
    funext n
    rw [Finset.sum_apply]
    split_ifs with h
    · rw [hΛ n h, Finset.sum_div]
    · simp
  have hres := NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K'
  have w488293 : Tendsto (fun x : ℝ => A1 x) (𝓝[>] 1) (𝓝 (A1 1)) := by
    have := (w539817.continuous.comp continuous_ofReal).tendsto 1
    exact this.mono_left nhdsWithin_le_nhds
  have hL := w488293.mul hres
  have hR : Tendsto (fun x : ℝ => ((x : ℂ) - 1) * ∏ χ ∈ w636409.w203552 K K', A χ x * f χ x)
      (𝓝[>] 1) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ => ((x : ℂ) - 1) * ∏ χ ∈ w636409.w203552 K K', A χ x * f χ x) :=
      (continuous_ofReal.sub continuous_const).mul (continuous_finsetProd _ fun χ _ =>
        ((w057948 χ).continuous.comp continuous_ofReal).mul ((hfd χ).continuous.comp continuous_ofReal))
    have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    simpa using this
  have heq : (fun x : ℝ => A1 x * ((x - 1 : ℝ) * dedekindZeta K' x)) =ᶠ[𝓝[>] 1]
      (fun x : ℝ => ((x : ℂ) - 1) * ∏ χ ∈ w636409.w203552 K K', A χ x * f χ x) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [← w759487 x (by simpa using hx)]
    push_cast
    ring
  have hlim := tendsto_nhds_unique_of_eventuallyEq (by simpa using hL) hR heq
  rcases mul_eq_zero.mp hlim with h | h
  · exact w002194 _ (by simp) h
  · exact dedekindZeta_residue_ne_zero K' (by exact_mod_cast h)

end

end v648205.w538264
