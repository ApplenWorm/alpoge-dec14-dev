import P.M37040
import P.M97386
import P.M91635
import P.M75144
import P.M84576

noncomputable section
namespace w439130.w660845
open NumberField Module IsDedekindDomain

namespace w673210
variable {F : Type} [Field F] [NumberField F]

def w725331 (v : HeightOneSpectrum (𝓞 F)) (t : F) : ℕ := (WithZero.log (v.valuation F t)).toNat

theorem w099675 (v : HeightOneSpectrum (𝓞 F)) (t : F) :
    v.valuation F t ≤ WithZero.exp ((w725331 v t : ℕ) : ℤ) :=
  WithZero.le_exp_of_log_le (Int.self_le_toNat _)

theorem w377983 {v : HeightOneSpectrum (𝓞 F)} {t : F} (ht : t ≠ 0) {y : 𝓞 F}
    (hy : v.valuation F (t * y) ≤ 1) : y ∈ v.asIdeal ^ w725331 v t := by
  rw [← HeightOneSpectrum.intValuation_le_pow_iff_mem, ← HeightOneSpectrum.valuation_of_algebraMap (K := F)]
  have h0 : v.valuation F t ≠ 0 := (Valuation.ne_zero_iff _).2 ht
  have w354342 : v.valuation F t = WithZero.exp (WithZero.log (v.valuation F t)) := (WithZero.exp_log h0).symm
  rw [map_mul, w354342] at hy
  unfold w725331
  generalize WithZero.log (v.valuation F t) = k at hy
  rcases le_or_gt k 0 with w532320 | w532320
  · rw [Int.toNat_of_nonpos w532320]
    simpa using HeightOneSpectrum.valuation_le_one (K := F) v y
  · rw [Int.toNat_of_nonneg w532320.le]
    calc v.valuation F (y : F) = WithZero.exp (-k) * (WithZero.exp k * v.valuation F (y : F)) := by
          rw [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul]
      _ ≤ WithZero.exp (-k) * 1 := mul_le_mul' le_rfl hy
      _ = _ := mul_one _

theorem w352879 {S : Finset (HeightOneSpectrum (𝓞 F))} {t : F} {m : ℕ} (hm : 1 ≤ m)
    (hS : ∀ v ∉ S, v.valuation F t ≤ 1) {y : 𝓞 F}
    (hy : y ∈ ∏ v ∈ S, v.asIdeal ^ ((w725331 v t + m - 1) / m)) :
    ∃ x : 𝓞 F, (x : F) = t * (y : F) ^ m := by
  obtain ⟨x, hx⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 F) F (t * (y : F) ^ m)
    fun v => by
      rw [map_mul, map_pow]
      by_cases w573381 : v ∈ S
      · have hle : (∏ v ∈ S, v.asIdeal ^ ((w725331 v t + m - 1) / m)) ≤
            v.asIdeal ^ ((w725331 v t + m - 1) / m) :=
          Ideal.prod_le_inf.trans (Finset.inf_le (f := fun v => v.asIdeal ^ ((w725331 v t + m - 1) / m)) w573381)
        have hyv : y ∈ v.asIdeal ^ ((w725331 v t + m - 1) / m) := hle hy
        have w107972 := (HeightOneSpectrum.intValuation_le_pow_iff_mem v y _).2 hyv
        rw [← HeightOneSpectrum.valuation_of_algebraMap (K := F)] at w107972
        have hq := Nat.div_add_mod (w725331 v t + m - 1) m
        have hr := Nat.mod_lt (w725331 v t + m - 1) (by omega : 0 < m)
        have hle : (w725331 v t : ℤ) ≤ (m : ℤ) * (((w725331 v t + m - 1) / m : ℕ) : ℤ) := by
          have : w725331 v t ≤ m * ((w725331 v t + m - 1) / m) := by omega
          exact_mod_cast this
        calc v.valuation F t * v.valuation F (y : F) ^ m
            ≤ WithZero.exp ((w725331 v t : ℕ) : ℤ) *
                WithZero.exp (-(((w725331 v t + m - 1) / m : ℕ) : ℤ)) ^ m :=
              mul_le_mul' (w099675 v t) (pow_le_pow_left' w107972 m)
          _ = WithZero.exp ((w725331 v t : ℤ) - m * (((w725331 v t + m - 1) / m : ℕ) : ℤ)) := by
              rw [← WithZero.exp_nsmul, ← WithZero.exp_add, nsmul_eq_mul]; congr 1; ring
          _ ≤ 1 := by rw [WithZero.exp_le_one_iff]; linarith
      · calc v.valuation F t * v.valuation F (y : F) ^ m ≤ 1 * 1 ^ m :=
              mul_le_mul' (hS v w573381) (pow_le_pow_left' (HeightOneSpectrum.valuation_le_one (K := F) v y) m)
          _ = 1 := by rw [one_pow, one_mul]
  exact ⟨x, hx⟩

theorem w184608 (S : Finset (HeightOneSpectrum (𝓞 F))) {t : F} (ht : t ≠ 0) :
    ((∏ v ∈ S, Ideal.absNorm v.asIdeal ^ w725331 v t : ℕ) : ℝ) ≤
      Real.exp (finrank ℚ F * w351061.ht t - ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t))) := by
  obtain ⟨a', c', w926726, w157548⟩ := IsFractionRing.div_surjective (A := 𝓞 F) t
  have hc0 : c' ≠ 0 := nonZeroDivisors.ne_zero w926726
  have w662915 : (a' : F) / (c' : F) = t := w157548
  have w041378 : (c' : F) ≠ 0 := by exact_mod_cast hc0
  have w630299 : (a' : F) = t * c' := by rw [← w662915]; field_simp
  have hle : Ideal.span {c'} ≤ Ideal.span {a', c'} := Ideal.span_mono (by simp)
  obtain ⟨J, w513829⟩ := (Ideal.dvd_iff_le).2 hle
  have w603944 : Ideal.span {c'} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have w173942 : J ≠ ⊥ := by rintro rfl; rw [Ideal.mul_bot] at w513829; exact w603944 w513829
  have w564942 : Ideal.span {a', c'} ≠ ⊥ := by intro h; rw [h, Ideal.bot_mul] at w513829; exact w603944 w513829
  have key : (S.inf fun v => v.asIdeal ^ w725331 v t) = ∏ v ∈ S, v.asIdeal ^ w725331 v t :=
    HeightOneSpectrum.inf_pow_eq_prod S (fun v => w725331 v t) (fun v => v) (fun _ _ _ _ h => h)
  have w815212 : J ≤ ∏ v ∈ S, v.asIdeal ^ w725331 v t := by
    rw [← key]
    refine Finset.le_inf fun v _ y hy => w377983 ht ?_
    have hmem : a' * y ∈ Ideal.span {c'} := by
      rw [w513829]; exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) hy
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hmem
    have hz' : (z : F) * c' = a' * y := by exact_mod_cast congrArg (fun r : 𝓞 F => (r : F)) hz
    have hzt : t * (y : F) = z := by
      apply mul_right_cancel₀ w041378; rw [hz', w630299]; ring
    rw [hzt]; exact HeightOneSpectrum.valuation_le_one (K := F) v z
  have w205083 : Ideal.absNorm J ≠ 0 := fun h => w173942 (Ideal.absNorm_eq_zero_iff.1 h)
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le w815212
  rw [map_prod] at hdvd
  simp only [map_pow] at hdvd
  have hle' : ((∏ v ∈ S, Ideal.absNorm v.asIdeal ^ w725331 v t : ℕ) : ℝ) ≤ Ideal.absNorm J := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero w205083) hdvd
  refine hle'.trans (le_of_eq ?_)
  have w533056 : (0 : ℝ) < (Ideal.absNorm J : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero w205083
  have w744772 : (0 : ℝ) < (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) := by
    have : Ideal.absNorm (Ideal.span {a', c'}) ≠ 0 := fun h => w564942 (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  have hnorm : w439130.F.w370835 c' =
      Real.log (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) + Real.log (Ideal.absNorm J : ℝ) := by
    have h1 : (Ideal.absNorm (Ideal.span {c'}) : ℝ) =
        (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) * (Ideal.absNorm J : ℝ) := by
      rw [w513829, map_mul, Nat.cast_mul]
    rw [Ideal.absNorm_span_singleton] at h1
    unfold w439130.F.w370835
    rw [← Real.log_mul w744772.ne' w533056.ne', ← h1]
    simp [Nat.cast_natAbs, Int.cast_abs]
  have w203289 := w439130.F.w558565 F a' c' hc0
  rw [w662915, hnorm] at w203289
  rw [← Real.exp_log w533056]; congr 1; linarith

theorem w768405 (S : Finset (HeightOneSpectrum (𝓞 F))) (t : F) (m : ℕ) :
    Ideal.absNorm (∏ v ∈ S, v.asIdeal ^ ((w725331 v t + m - 1) / m)) ^ m ≤
      (∏ v ∈ S, Ideal.absNorm v.asIdeal ^ w725331 v t) * (∏ v ∈ S, Ideal.absNorm v.asIdeal) ^ m := by
  rw [map_prod, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun v _ => ?_
  have hN : 0 < Ideal.absNorm v.asIdeal :=
    Nat.pos_of_ne_zero fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  rw [map_pow, ← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right hN (by have := Nat.div_mul_le_self (w725331 v t + m - 1) m; omega)

theorem w455898 {y : 𝓞 F} (hy : y ≠ 0) :
    w439130.F.w370835 y = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (y : F)) := by
  have w726112 : (y : F) ≠ 0 := by exact_mod_cast hy
  unfold w439130.F.w370835
  have h1 := InfinitePlace.prod_eq_abs_norm (y : F)
  have h2 : ((Algebra.norm ℤ y : ℤ) : ℚ) = Algebra.norm ℚ (y : F) := Algebra.coe_norm_int y
  have h3 : |((Algebra.norm ℤ y : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (y : F) ^ w.mult := by
    rw [h1, ← h2]; push_cast; rfl
  rw [h3, Real.log_prod (fun w _ => (pow_pos (InfinitePlace.pos_iff.2 w726112) _).ne')]
  exact Finset.sum_congr rfl fun w _ => Real.log_pow _ _

theorem v159485 {d m : ℝ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    2 * m * d ≤ (10 * m * d) ^ 3 ∧ 2 * m * ((d + 2) ^ 2 + 2 * d + 4) ≤ (10 * m * d) ^ 3 ∧
      2 * m * ((d + 2) ^ 2 + 1) ≤ (10 * m * d) ^ 3 := by
  have w078760 : m ≤ m ^ 3 := by simpa using pow_le_pow_right₀ hm (show 1 ≤ 3 by norm_num)
  have w999239 : d ^ 2 ≤ d ^ 3 := pow_le_pow_right₀ hd (by norm_num)
  have w424745 : m * d ^ 2 ≤ m ^ 3 * d ^ 3 := mul_le_mul w078760 w999239 (by positivity) (by positivity)
  have h1 : (d + 2) ^ 2 + 2 * d + 4 ≤ 15 * d ^ 2 := by nlinarith
  have h2 : 2 * m * ((d + 2) ^ 2 + 2 * d + 4) ≤ 30 * (m * d ^ 2) := by nlinarith
  have h3 : (10 * m * d) ^ 3 = 1000 * (m ^ 3 * d ^ 3) := by ring
  have h4 : d ≤ d ^ 2 := by simpa using pow_le_pow_right₀ hd (show 1 ≤ 2 by norm_num)
  refine ⟨?_, by nlinarith, by nlinarith⟩
  nlinarith


theorem v950857 {S : Finset (HeightOneSpectrum (𝓞 F))} {t : F} {m : ℕ} {Y : ℝ} (w846707 : t ≠ 0)
    (hm : 1 ≤ m) (hS : ∀ v ∉ S, v.valuation F t ≤ 1)
    (hY : 1 + Real.log |(discr F : ℝ)| + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ Y) :
    ∃ x u : 𝓞 F, u ≠ 0 ∧ (x : F) = t * (u : F) ^ m ∧
      ∀ w : InfinitePlace F, w ((u : F) ^ m) ≤ Real.exp (w351061.ht t + 2 * m * Y - Real.log (max 1 (w t))) := by
  have w850461 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have w155656 : (0 : ℝ) < m := by linarith
  have hm0 : (m : ℝ) ≠ 0 := w155656.ne'
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have w732630 : 0 ≤ ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
    Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _
  obtain ⟨σ, w978826⟩ : ∃ σ, ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) = σ := ⟨_, rfl⟩
  rw [w978826] at w732630 hY
  have w970660 : w439130.v896959.w627752 F = 1 + Real.log |(discr F : ℝ)| := rfl
  have w387345 : ∀ a : ℝ, ∑ w : InfinitePlace F, (w.mult : ℝ) * a = (finrank ℚ F : ℝ) * a := fun a => by
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have hfin := w184608 S w846707
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t)) = Λ := ⟨_, rfl⟩
  rw [hΛ] at hfin
  obtain ⟨L, hL⟩ : ∃ L, w351061.ht t + 2 * m * Y = L := ⟨_, rfl⟩
  have w606045 : ∀ v : HeightOneSpectrum (𝓞 F), Ideal.absNorm v.asIdeal ≠ 0 := fun v h0 =>
    v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h0)
  obtain ⟨b, w860044⟩ : ∃ b : Ideal (𝓞 F), ∏ v ∈ S, v.asIdeal ^ ((w725331 v t + m - 1) / m) = b := ⟨_, rfl⟩
  have w367314 := w768405 S t m
  rw [w860044] at w367314
  have w186177 : Ideal.absNorm b ≠ 0 := by
    rw [← w860044, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun v _ => by rw [map_pow]; exact pow_ne_zero _ (w606045 v)
  have hb : b ≠ ⊥ := fun h0 => w186177 (Ideal.absNorm_eq_zero_iff.2 h0)
  have hQ : ((∏ v ∈ S, Ideal.absNorm v.asIdeal : ℕ) : ℝ) = Real.exp σ := by
    rw [← w978826, Real.exp_sum, Nat.cast_prod]
    exact Finset.prod_congr rfl fun v _ =>
      (Real.exp_log (by exact_mod_cast Nat.pos_of_ne_zero (w606045 v))).symm
  have w726752 : (Ideal.absNorm b : ℝ) ^ m ≤ Real.exp ((finrank ℚ F : ℝ) * w351061.ht t - Λ + m * σ) := by
    have h1 : ((Ideal.absNorm b ^ m : ℕ) : ℝ) ≤
        ((∏ v ∈ S, Ideal.absNorm v.asIdeal ^ w725331 v t : ℕ) : ℝ) *
          ((∏ v ∈ S, Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ m := by
      exact_mod_cast w367314
    rw [Nat.cast_pow, hQ, ← Real.exp_nat_mul] at h1
    calc (Ideal.absNorm b : ℝ) ^ m ≤ _ := h1
      _ ≤ Real.exp ((finrank ℚ F : ℝ) * w351061.ht t - Λ) * Real.exp (m * σ) := by gcongr
      _ = _ := by rw [← Real.exp_add]
  have w682156 : (Ideal.absNorm b : ℝ) ≤ Real.exp (((finrank ℚ F : ℝ) * w351061.ht t - Λ) / m + σ) := by
    have e1 : Real.exp (((finrank ℚ F : ℝ) * w351061.ht t - Λ) / m + σ) ^ m =
        Real.exp ((finrank ℚ F : ℝ) * w351061.ht t - Λ + m * σ) := by
      rw [← Real.exp_nat_mul, mul_add, mul_div_cancel₀ _ hm0]
    refine (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (Real.exp_pos _).le (by omega : m ≠ 0)).1 ?_
    rw [e1]; exact w726752
  obtain ⟨T, hT⟩ : ∃ T : InfinitePlace F → ℝ,
      T = fun w => Real.exp (-w439130.v896959.w627752 F + (L - Real.log (max 1 (w t))) / m) := ⟨_, rfl⟩
  have w500537 : (Ideal.absNorm b : ℝ) ≤ ∏ w, T w ^ w.mult := by
    have e2 : ∏ w, T w ^ w.mult =
        Real.exp (-((finrank ℚ F : ℝ) * w439130.v896959.w627752 F) + ((finrank ℚ F : ℝ) * L - Λ) / m) := by
      rw [hT]
      simp only [← Real.exp_nat_mul]
      rw [← Real.exp_sum]
      congr 1
      have : ∀ w : InfinitePlace F, (w.mult : ℝ) * (-w439130.v896959.w627752 F + (L - Real.log (max 1 (w t))) / m) =
          (w.mult : ℝ) * (-w439130.v896959.w627752 F + L / m) - (w.mult : ℝ) * Real.log (max 1 (w t)) / m :=
        fun w => by ring
      rw [Finset.sum_congr rfl fun w _ => this w, Finset.sum_sub_distrib, w387345, ← Finset.sum_div, hΛ]
      ring
    rw [e2]
    refine w682156.trans (Real.exp_le_exp.2 ?_)
    have w694113 : ((finrank ℚ F : ℝ) * L - Λ) / m - ((finrank ℚ F : ℝ) * w351061.ht t - Λ) / m =
        2 * (finrank ℚ F : ℝ) * Y := by
      rw [← hL]; field_simp; ring
    have w456038 : σ ≤ (finrank ℚ F : ℝ) * σ := le_mul_of_one_le_left w732630 w850461
    have w475049 : (finrank ℚ F : ℝ) * (w439130.v896959.w627752 F + σ) ≤ (finrank ℚ F : ℝ) * Y :=
      mul_le_mul_of_nonneg_left (by rw [w970660]; linarith) (by linarith)
    have w303567 : 0 ≤ (finrank ℚ F : ℝ) * Y := mul_nonneg (by linarith) (by linarith [Real.log_nonneg hD])
    linarith
  obtain ⟨u, w108786, hu0, huw⟩ :=
    w439130.F.w694273 F b hb T (fun w => by rw [hT]; exact Real.exp_pos _) w500537
  rw [← w860044] at w108786
  obtain ⟨x, hx⟩ := w352879 hm hS w108786
  refine ⟨x, u, hu0, hx, fun w => ?_⟩
  have hw := huw w
  rw [hT] at hw
  simp only at hw
  rw [← Real.exp_add, add_neg_cancel_left] at hw
  rw [map_pow, hL]
  calc w (u : F) ^ m ≤ Real.exp ((L - Real.log (max 1 (w t))) / m) ^ m :=
        pow_le_pow_left₀ (w.1.nonneg _) hw m
    _ = Real.exp (L - Real.log (max 1 (w t))) := by rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hm0]

theorem w729621 {t : F} {m : ℕ} {L : ℝ} (w342257 : ∀ w : InfinitePlace F, 1 / 2 ≤ w t) (w846707 : t ≠ 0)
    {x u : 𝓞 F} (hu0 : u ≠ 0) (hx : (x : F) = t * (u : F) ^ m)
    (w835669 : ∀ w : InfinitePlace F, w ((u : F) ^ m) ≤ Real.exp (L - Real.log (max 1 (w t)))) :
    Real.log (Ideal.absNorm (Ideal.span {x, u ^ m}) : ℝ) ≤ finrank ℚ F * (L - w351061.ht t) ∧
      (finrank ℚ F : ℝ) * w351061.ht t - finrank ℚ F ≤ w439130.F.w370835 x := by
  have w387345 : ∀ a : ℝ, ∑ w : InfinitePlace F, (w.mult : ℝ) * a = (finrank ℚ F : ℝ) * a := fun a => by
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have huF : (u : F) ≠ 0 := by exact_mod_cast hu0
  have hxF : (x : F) ≠ 0 := by rw [hx]; exact mul_ne_zero w846707 (pow_ne_zero _ huF)
  have hx0 : x ≠ 0 := fun h0 => hxF (by rw [h0]; rfl)
  have hum : ((u ^ m : 𝓞 F) : F) = (u : F) ^ m := by push_cast; rfl
  have w197238 : u ^ m ≠ 0 := pow_ne_zero _ hu0
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t)) = Λ := ⟨_, rfl⟩
  have hfr := w439130.F.w558565 F x (u ^ m) w197238
  have hxt : (x : F) / ((u ^ m : 𝓞 F) : F) = t := by rw [hum, hx]; field_simp
  rw [hxt, hΛ] at hfr
  have w524438 : w439130.F.w370835 (u ^ m) ≤ (finrank ℚ F : ℝ) * L - Λ := by
    rw [w455898 w197238, ← hΛ, ← w387345 L, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [hum, Real.log_le_iff_le_exp (InfinitePlace.pos_iff.2 (pow_ne_zero _ huF))]
    exact w835669 w
  have w671926 : Ideal.span {x, u ^ m} ≠ ⊥ := by
    intro h0
    have : x ∈ Ideal.span {x, u ^ m} := Ideal.subset_span (by simp)
    rw [h0, Ideal.mem_bot] at this; exact hx0 this
  have w134433 : 0 ≤ Real.log (Ideal.absNorm (Ideal.span {x, u ^ m}) : ℝ) := Real.log_natCast_nonneg _
  have w500217 : w439130.F.w370835 x =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w t) + w439130.F.w370835 (u ^ m) := by
    rw [w455898 hx0, w455898 w197238, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hx, hum, map_mul, Real.log_mul (InfinitePlace.pos_iff.2 w846707).ne'
      (InfinitePlace.pos_iff.2 (pow_ne_zero _ huF)).ne', mul_add]
  have hs : ∑ w : InfinitePlace F, (w.mult : ℝ) * (-1) ≤ ∑ w : InfinitePlace F,
      ((w.mult : ℝ) * Real.log (w t) - (w.mult : ℝ) * Real.log (max 1 (w t))) := by
    refine Finset.sum_le_sum fun w _ => ?_
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rcases le_total 1 (w t) with h1 | h1
    · rw [max_eq_right h1]; linarith
    · rw [max_eq_left h1, Real.log_one, sub_zero]
      have h4 := Real.log_le_log (by norm_num) (w342257 w)
      have h2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
      have h3 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
      linarith
  rw [w387345, Finset.sum_sub_distrib, hΛ] at hs
  constructor
  · rw [mul_sub]; linarith
  · linarith

end w673210

open w673210 in
theorem w659856 : w673210 := by
  intro d m F _ _ S t Y hd hm w342257 hS hY
  subst hd
  have w850461 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have w155656 : (0 : ℝ) < m := by linarith
  have hm0 : (m : ℝ) ≠ 0 := w155656.ne'
  have w578171 : ∀ w : InfinitePlace F, 1 / 2 ≤ w t := fun w => by
    have := w342257 w.embedding; rwa [w.norm_embedding_eq] at this
  have w846707 : t ≠ 0 := by
    intro h0
    have := w578171 (inferInstance : Nonempty (InfinitePlace F)).some
    rw [h0, map_zero] at this; norm_num at this
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hl : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hD
  have w732630 : 0 ≤ ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
    Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _
  have w722820 : 1 + Real.log |(discr F : ℝ)| ≤ Y := by linarith
  have w523108 : 0 ≤ Y := by linarith
  have hh : 0 ≤ w351061.ht t := div_nonneg (Height.zero_le_logHeight₁ t) (Nat.cast_nonneg _)
  obtain ⟨x, u, hu0, hx, w835669⟩ := v950857 w846707 hm hS hY
  obtain ⟨w630611, w807491⟩ := w729621 w578171 w846707 hu0 hx w835669
  obtain ⟨L, hL⟩ : ∃ L, w351061.ht t + 2 * m * Y = L := ⟨_, rfl⟩
  rw [hL] at w835669 w630611
  have w262360 : 0 ≤ L := by rw [← hL]; positivity
  have huF : (u : F) ≠ 0 := by exact_mod_cast hu0
  have hxF : (x : F) ≠ 0 := by rw [hx]; exact mul_ne_zero w846707 (pow_ne_zero _ huF)
  have hx0 : x ≠ 0 := fun h0 => hxF (by rw [h0]; rfl)
  have hwx : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L := fun w => by
    have hwt : w t ≤ Real.exp (Real.log (max 1 (w t))) := by
      rw [Real.exp_log (by positivity)]; exact le_max_right _ _
    rw [hx, map_mul]
    calc w t * w ((u : F) ^ m) ≤ Real.exp (Real.log (max 1 (w t))) * Real.exp (L - Real.log (max 1 (w t))) :=
          mul_le_mul hwt (w835669 w) (w.1.nonneg _) (Real.exp_pos _).le
      _ = Real.exp L := by rw [← Real.exp_add]; congr 1; ring
  have w938938 : w439130.v896959.w168457 x ≤ L := w439130.F.w108212 x L w262360 hwx
  have hwu : ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp (L / m) := fun w => by
    have h1 : w (u : F) ^ m ≤ Real.exp (L / m) ^ m := by
      rw [← map_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ hm0]
      refine (w835669 w).trans (Real.exp_le_exp.2 ?_)
      linarith [Real.log_nonneg (le_max_left 1 (w t))]
    exact (pow_le_pow_iff_left₀ (w.1.nonneg _) (Real.exp_pos _).le (by omega : m ≠ 0)).1 h1
  have w350018 : w439130.v896959.w168457 u ≤ L / m := w439130.F.w108212 u _ (div_nonneg w262360 w155656.le) hwu
  have w628542 : (m : ℝ) * w439130.v896959.w168457 u ≤ L := by
    have := mul_le_mul_of_nonneg_left w350018 w155656.le
    rwa [mul_div_cancel₀ _ hm0] at this
  obtain ⟨w160042, w671926⟩ : ∃ w160042 : Ideal (𝓞 F), Ideal.span {x, u ^ m} = w160042 := ⟨_, rfl⟩
  rw [w671926] at w630611
  have w728696 : w160042 ≠ ⊥ := by
    intro h0
    have : x ∈ w160042 := w671926 ▸ Ideal.subset_span (by simp)
    rw [h0, Ideal.mem_bot] at this; exact hx0 this
  have w341416 : Ideal.absNorm w160042 ≠ 0 := fun h0 => w728696 (Ideal.absNorm_eq_zero_iff.1 h0)
  have w401971 : (0 : ℝ) < Ideal.absNorm w160042 := by exact_mod_cast Nat.pos_of_ne_zero w341416
  have w943119 : Real.log (Ideal.absNorm w160042 : ℝ) ≤ 2 * m * (finrank ℚ F : ℝ) * Y := by
    have e : (finrank ℚ F : ℝ) * (L - w351061.ht t) = 2 * m * (finrank ℚ F : ℝ) * Y := by rw [← hL]; ring
    linarith
  have w229309 : (((Ideal.absNorm w160042 : ℕ) : 𝓞 F) : F) = ((Ideal.absNorm w160042 : ℤ) : F) := by push_cast; rfl
  have w750181 : house ((((Ideal.absNorm w160042 : ℕ) : 𝓞 F)) : F) = Ideal.absNorm w160042 := by
    rw [w229309, house_intCast]; simp
  have hmem : ((Ideal.absNorm w160042 : ℕ) : 𝓞 F) ∈ Ideal.span {u, x} := by
    have h1 : w160042 ≤ Ideal.span {u, x} := by
      rw [← w671926, Ideal.span_le]
      intro z hz
      rcases hz with rfl | hz
      · exact Ideal.subset_span (by simp)
      · rw [Set.mem_singleton_iff] at hz; rw [hz]
        exact Ideal.pow_mem_of_mem _ (Ideal.subset_span (by simp)) m (by omega)
    exact h1 (Ideal.absNorm_mem w160042)
  have w904298 : Y ≤ m * Y := le_mul_of_one_le_left w523108 hm1
  have w594193 : 1 + Real.log |(discr F : ℝ)| ≤ 2 * m * Y := by linarith
  have hxh : house (x : F) ≤ Real.exp (w351061.ht t + 2 * m * Y) :=
    (w439130.D.w980936.w763970 x).trans (Real.exp_le_exp.2 (by linarith))
  have w355847 : house (u : F) ≤ Real.exp (w351061.ht t + 2 * (2 * m * Y)) := by
    refine (w439130.D.w980936.w763970 u).trans (Real.exp_le_exp.2 ?_)
    have w033666 : L / m = w351061.ht t / m + 2 * Y := by rw [← hL]; field_simp
    have w574061 : w351061.ht t / m ≤ w351061.ht t := div_le_self hh hm1
    linarith
  have w371883 : house (((Ideal.absNorm w160042 : ℕ) : 𝓞 F) : F) ≤ Real.exp (finrank ℚ F * (2 * m * Y)) := by
    rw [w750181, ← Real.exp_log w401971]
    refine Real.exp_le_exp.2 ?_
    have e : (finrank ℚ F : ℝ) * (2 * m * Y) = 2 * m * (finrank ℚ F : ℝ) * Y := by ring
    linarith
  have w957052 : (0 : ℝ) < |((Algebra.norm ℤ x : ℤ) : ℝ)| :=
    abs_pos.2 (by exact_mod_cast Algebra.norm_ne_zero_iff.2 hx0)
  have w374197 : Real.exp (finrank ℚ F * w351061.ht t - finrank ℚ F) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
    rw [← Real.exp_log w957052]; exact Real.exp_le_exp.2 (by unfold w439130.F.w370835 at w807491; linarith)
  have w159769 : w439130.F.w370835 x ≤ w439130.v023688 (Algebra.norm ℤ x) := by
    unfold w439130.F.w370835 w439130.v023688; exact Real.log_le_log w957052 (le_max_right _ _)
  obtain ⟨u₁, w188269, hrel, hu₂, hu₁⟩ :=
    w439130.D.w980936.w837068 x u _ hx0 hh w594193 hxh w355847 w371883 w374197 hmem
  obtain ⟨c1, c2, w915672⟩ := v159485 w850461 hm1
  have w427559 : w439130.v896959.w168457 ((Ideal.absNorm w160042 : ℕ) : 𝓞 F) = Real.log (Ideal.absNorm w160042 : ℝ) := by
    unfold w439130.v896959.w168457
    rw [w750181, max_eq_right (by exact_mod_cast Nat.one_le_iff_ne_zero.2 w341416)]
  have hb1 : 2 * m * Y ≤ (10 * m * (finrank ℚ F : ℝ)) ^ 3 * Y := by
    have : 2 * (m : ℝ) ≤ 2 * m * finrank ℚ F := le_mul_of_one_le_right (by positivity) w850461
    exact mul_le_mul_of_nonneg_right (this.trans c1) w523108
  have hb2 : (((finrank ℚ F : ℝ) + 2) ^ 2 + 2 * finrank ℚ F + 4) * (2 * m * Y) ≤
      (10 * m * (finrank ℚ F : ℝ)) ^ 3 * Y := by
    have := mul_le_mul_of_nonneg_right c2 w523108; linarith
  have w924906 : (((finrank ℚ F : ℝ) + 2) ^ 2 + 1) * (2 * m * Y) ≤ (10 * m * (finrank ℚ F : ℝ)) ^ 3 * Y := by
    have := mul_le_mul_of_nonneg_right w915672 w523108; linarith
  have w604278 : 2 * m * (finrank ℚ F : ℝ) * Y ≤ (10 * m * (finrank ℚ F : ℝ)) ^ 3 * Y :=
    mul_le_mul_of_nonneg_right c1 w523108
  have w053627 : 0 ≤ (((finrank ℚ F : ℝ) + 2) ^ 2 + 2 * finrank ℚ F + 4) * (2 * m * Y) := by positivity
  have w809222 : 0 ≤ (((finrank ℚ F : ℝ) + 2) ^ 2 + 1) * (2 * m * Y) := by positivity
  refine ⟨x, u, u₁, w188269, ((Ideal.absNorm w160042 : ℕ) : 𝓞 F), hx, hx0, hu0, ?_, hrel.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have := congrArg (fun r : 𝓞 F => (r : F)) h0
    simp only [w229309, map_zero] at this
    exact w341416 (by exact_mod_cast this)
  · linarith
  · linarith
  · have := w439130.D.w980936.w212577 u₁ (by linarith) hu₁; linarith
  · have := w439130.D.w980936.w212577 w188269 (by linarith) hu₂; linarith
  · rw [w427559]; linarith
  · linarith

end w439130.w660845
