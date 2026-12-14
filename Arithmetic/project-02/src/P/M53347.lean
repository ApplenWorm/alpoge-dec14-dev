import P.M45309
import P.M24923

noncomputable section

namespace w439130.w705092.w303889

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open w541206 w742786
open w772194 (v506607 w142498)
open w541206 w742786
open w772194 (v506607 w142498)

namespace w173728

theorem w292183 {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (w713276 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), f s ≠ 0) :
    ∃ m : ℕ, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℂ),
      a * ‖s‖ ^ m ≤ ‖f s‖ ∧ ‖f s‖ ≤ b * ‖s‖ ^ m := by
  have hnz : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), f z = 0 := by
    intro h
    obtain ⟨z, hz⟩ := (w713276.and (nhdsWithin_le_nhds h)).exists
    exact hz.1 hz.2
  obtain ⟨n, u, hu, hu0, hfu⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hnz
  have hpos : 0 < ‖u 0‖ := norm_pos_iff.mpr hu0
  have hc := hu.continuousAt.norm
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖u 0‖ / 2 < ‖u z‖ := hc.eventually (lt_mem_nhds (by linarith))
  have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖u z‖ < 2 * ‖u 0‖ := hc.eventually (gt_mem_nhds (by linarith))
  refine ⟨n, ‖u 0‖ / 2, by positivity, 2 * ‖u 0‖, by positivity, ?_⟩
  filter_upwards [hfu, h1, h2] with z hz w922698 hz2
  rw [hz, sub_zero, smul_eq_mul, norm_mul, norm_pow]
  have := pow_nonneg (norm_nonneg z) n
  constructor <;> nlinarith

theorem v485831 {N : ℕ} (hN : 0 < N) {P : ℂ → Prop} (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), P (s ^ N)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), P t := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h ⊢
  obtain ⟨ε, hε, hP⟩ := h
  refine ⟨ε ^ N, by positivity, fun t ht w846707 => ?_⟩
  obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq t hN
  refine hP ?_ ?_
  · rw [dist_zero_right] at ht ⊢
    rw [norm_pow] at ht
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le hN.ne').mp ht
  · simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at w846707 ⊢
    rintro rfl
    exact w846707 (zero_pow hN.ne')

theorem w999792 {q : ℝ} (hq : 0 < q) {N : ℕ} (hN : 0 < N) (w m : ℕ) (e : ℤ) :
    (q ^ N) ^ ((w : ℝ) * ((e : ℝ) / N + (m : ℝ) / N)) = (q ^ (e : ℝ) * q ^ m) ^ w := by
  rw [← Real.rpow_natCast_mul hq.le]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have : (N : ℝ) * ((w : ℝ) * ((e : ℝ) / N + (m : ℝ) / N)) = ((e : ℝ) + (m : ℝ)) * (w : ℕ) := by
    field_simp
  rw [this, Real.rpow_mul_natCast hq.le, Real.rpow_add hq, Real.rpow_natCast]

theorem w051798 {q : ℝ} (hq : 0 < q) {N : ℕ} (hN : 0 < N) (P m : ℕ) (e : ℤ) :
    (q ^ N) ^ (2 * ((P : ℝ) * ((e : ℝ) / N) - (m : ℝ) / N)) * (q ^ m) ^ 2 =
      (q ^ (e : ℝ)) ^ (2 * P) := by
  rw [← Real.rpow_natCast_mul hq.le, ← Real.rpow_mul_natCast hq.le, ← pow_mul,
    ← Real.rpow_natCast q (m * 2), ← Real.rpow_add hq]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  congr 1
  push_cast
  field_simp
  ring

end w173728

theorem w173728 : w244841 := by
  intro w932139 w565588 hNB g N e C C' hg hM hC
  obtain ⟨hN, r, hr, hdiff, w107972, Φ, hcont, hiso⟩ := hM
  set μ : ℂ → ℂˣ := fun s => if h : s = 0 then 1 else Units.mk0 s h ^ e with hμ
  have w441133 : ∀ s : ℂ, s ≠ 0 → ‖((μ s : ℂˣ) : ℂ)‖ = ‖s‖ ^ (e : ℝ) := by
    intro s hs
    simp only [hμ, hs, ↓reduceDIte, Units.val_zpow_eq_zpow_val, Units.val_mk0, norm_zpow,
      Real.rpow_intCast]
  have w819175 : C ((0 : ℂ) ^ N) = C 0 := by rw [zero_pow hN.ne']
  have w752278 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ 0 ∧ ‖s‖ < r := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hr)]
      with s hs hs'
    exact ⟨hs, by simpa using hs'⟩
  have w691294 : ∀ s : ℂ, s ≠ 0 → ‖s‖ < r → (C (s ^ N)).v463352 (C' s) (μ s) (Φ s) := by
    intro s hs hsr
    have := hiso (Units.mk0 s hs) hsr
    simpa [hμ, hs] using this
  have hdisc : w304998 C' := ⟨r, hr, hdiff, w107972⟩
  have w325233 := fun j w => hNB g (fun s => C (s ^ N)) C' μ j w hg hdisc (by
    filter_upwards [w752278] with s hs
    refine ⟨(hC _).1, (hC _).2.1, (hC _).2.2.1, ?_, Φ s, w691294 s hs.1 hs.2⟩
    simp only [w819175]; exact (hC _).2.2.2.1)
  obtain ⟨han, -⟩ := w325233 0 0
  obtain ⟨m, a, ha, b, hb, hab⟩ := w173728.w292183 han (by
    obtain ⟨M, hM⟩ := (w325233 0 0).2
    exact hM.mono fun s hs => hs.1)
  simp only [w819175] at hab
  have w346771 : ∀ s, v015178 (C' s) (C (s ^ N)) = v015178 (C' s) (C 0) := by
    intro s; simp only [v015178, v585129, (hC (s ^ N)).2.2.2.1]
  have hpos : ∀ s, ∑ a, v585129 (C (s ^ N)) a = ∑ a, v585129 (C 0) a := by
    intro s; simp only [v585129, (hC (s ^ N)).2.2.2.1]
  refine ⟨(m : ℝ) / N, by positivity, fun j w => ?_, ?_⟩
  · obtain ⟨-, M, hM⟩ := w325233 j w
    refine ⟨M / a ^ w, w173728.v485831 hN ?_⟩
    filter_upwards [hM, w752278, nhdsWithin_le_nhds hab] with s hs hs' hab'
    simp only [w819175] at hs
    have hq : 0 < ‖s‖ := norm_pos_iff.mpr hs'.1
    rw [norm_pow, w173728.w999792 hq hN, le_div_iff₀ (by positivity)]
    calc ‖(C (s ^ N)).c j w‖ * (‖s‖ ^ (e : ℝ) * ‖s‖ ^ m) ^ w * a ^ w
        = ‖(C (s ^ N)).c j w‖ * (‖s‖ ^ (e : ℝ) * (a * ‖s‖ ^ m)) ^ w := by ring
      _ ≤ ‖(C (s ^ N)).c j w‖ * (‖s‖ ^ (e : ℝ) * ‖v015178 (C' s) (C 0)‖) ^ w := by
          gcongr; exact hab'.1
      _ = ‖(↑(μ s) * v015178 (C' s) (C 0)) ^ w * (C (s ^ N)).c j w‖ := by
          rw [norm_mul, norm_pow, norm_mul, w441133 s hs'.1]; ring
      _ ≤ M := hs.2
  · obtain ⟨c, hc, w702812⟩ := w565588 g C' hg hdisc
    refine ⟨c / b ^ 2, by positivity, w173728.v485831 hN ?_⟩
    obtain ⟨-, M, hM⟩ := w325233 0 0
    filter_upwards [hM, w752278, nhdsWithin_le_nhds hab, nhdsWithin_le_nhds w702812]
      with s hs hs' hab' w861638 H hH
    simp only [w819175] at hs
    have hq : 0 < ‖s‖ := norm_pos_iff.mpr hs'.1
    have hsr : s ∈ ball (0 : ℂ) r := mem_ball_zero_iff.mpr hs'.2
    have hint' : IsIntegrallyClosed (C' s).ring := by
      have h1 := (hC (s ^ N)).2.2.2.2
      rw [← (w691294 s hs'.1 hs'.2).2]
      exact @IsIntegrallyClosed.of_equiv _ _ _ _
        ((Φ s).subalgebraMap (C (s ^ N)).ring).toRingEquiv h1
    obtain ⟨H', w837062⟩ := (w932139 g (C' s) (w107972 s hsr).2 hint').1
    have heq := (w932139 g (C (s ^ N)) (hC _).1 (hC _).2.2.2.2).2 (C' s) (μ s) (Φ s) H H'
      (hC _).2.1 (w107972 s hsr).2 (w691294 s hs'.1 hs'.2) hH w837062
    rw [w346771, hpos, w441133 s hs'.1] at heq
    have hc' := w861638 H' w837062
    have w155656 : 0 < ‖v015178 (C' s) (C 0)‖ := norm_pos_iff.mpr hs.1
    have key := w173728.w051798 hq hN (∑ a, v585129 (C 0) a) m e
    rw [norm_pow]
    set X := (‖s‖ ^ N) ^ (2 * (((∑ a, v585129 (C 0) a : ℕ) : ℝ) * ((e : ℝ) / N) - (m : ℝ) / N))
    set Y := ‖s‖ ^ m
    set A2 := (‖s‖ ^ (e : ℝ)) ^ (2 * ∑ a, v585129 (C 0) a)
    set m768693 := ‖v015178 (C' s) (C 0)‖
    have hA : A2 * c ≤ A2 * H'.det.re := mul_le_mul_of_nonneg_left hc' (by positivity)
    have w226290 : m768693 ^ 2 ≤ (b * Y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hab'.2 2
    have w055743 : b ≠ 0 := hb.ne'
    refine le_of_mul_le_mul_right ?_ (pow_pos w155656 2)
    calc c / b ^ 2 * X * m768693 ^ 2 ≤ c / b ^ 2 * X * (b * Y) ^ 2 := by gcongr
      _ = c * (X * Y ^ 2) := by field_simp
      _ = A2 * c := by rw [key]; ring
      _ ≤ A2 * H'.det.re := hA
      _ = H.det.re * m768693 ^ 2 := heq.symm

end w439130.w705092.w303889
