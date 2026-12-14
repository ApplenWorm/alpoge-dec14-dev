import P.M35730

noncomputable section

namespace w439130.w705092.w494574.v074912

open Set Filter Topology Metric
open w541206 (small w304816)
open w303889 (v015178 v585129 w626629)
open w541206 (small w304816)
open w303889 (v015178 v585129 w626629)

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

theorem w836529 {N : ℕ} (hN : 0 < N) {e : ℤ} {m k : ℕ} {a B : ℝ} (ha : 0 < a)
    {y m768693 sp : ℂ → ℂ} (w217862 : ∀ s : ℂ, s ≠ 0 → ‖sp s‖ = ‖s‖ ^ (e : ℝ))
    (hB : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖(sp s * m768693 s) ^ k * y (s ^ N)‖ ≤ B)
    (hmi : ∀ᶠ s in 𝓝[≠] (0 : ℂ), a * ‖s‖ ^ m ≤ ‖m768693 s‖) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ‖y t‖ * ‖t‖ ^ ((k : ℝ) * ((e : ℝ) / N + (m : ℝ) / N)) ≤ B / a ^ k := by
  refine v485831 hN ?_
  filter_upwards [hB, hmi, self_mem_nhdsWithin] with s hs hab hs0
  have w936455 : s ≠ 0 := hs0
  have hq : 0 < ‖s‖ := norm_pos_iff.mpr w936455
  rw [norm_pow, w999792 hq hN, le_div_iff₀ (by positivity)]
  calc ‖y (s ^ N)‖ * (‖s‖ ^ (e : ℝ) * ‖s‖ ^ m) ^ k * a ^ k
      = ‖y (s ^ N)‖ * (‖s‖ ^ (e : ℝ) * (a * ‖s‖ ^ m)) ^ k := by ring
    _ ≤ ‖y (s ^ N)‖ * (‖s‖ ^ (e : ℝ) * ‖m768693 s‖) ^ k := by gcongr
    _ = ‖(sp s * m768693 s) ^ k * y (s ^ N)‖ := by
        rw [norm_mul, norm_pow, norm_mul, w217862 s w936455]; ring
    _ ≤ B := hs

end w173728

theorem w173728 : w244841 := by
  intro hE w221249 g n N e M M' hg hM hC
  obtain ⟨hN, r, hr, hdiff, w107972, Φ, hcont, hiso⟩ := hM
  set μ : ℂ → ℂˣ := fun s => if h : s = 0 then 1 else Units.mk0 s h ^ e with hμ
  have w441133 : ∀ s : ℂ, s ≠ 0 → ‖((μ s : ℂˣ) : ℂ)‖ = ‖s‖ ^ (e : ℝ) := by
    intro s hs
    simp only [hμ, hs, ↓reduceDIte, Units.val_zpow_eq_zpow_val, Units.val_mk0, norm_zpow,
      Real.rpow_intCast]
  have w819175 : M ((0 : ℂ) ^ N) = M 0 := by rw [zero_pow hN.ne']
  have w752278 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ 0 ∧ ‖s‖ < r := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hr)]
      with s hs hs'
    exact ⟨hs, by simpa using hs'⟩
  have w691294 : ∀ s : ℂ, s ≠ 0 → ‖s‖ < r → (M (s ^ N)).v463352 (M' s) (μ s) (Φ s) := by
    intro s hs hsr
    have := hiso (Units.mk0 s hs) hsr
    simpa [hμ, hs] using this
  have hdisc : w303889.w304998 fun s => (M' s).tow569116 :=
    ⟨r, hr, fun j w => hdiff (Sum.inl (j, w)), fun s hs => ⟨(w107972 s hs).1, (w107972 s hs).2.1⟩⟩
  have w325233 := fun j w => hE.w961821 g (fun s => (M (s ^ N)).tow569116)
    (fun s => (M' s).tow569116) μ j w hg hdisc (by
      filter_upwards [w752278] with s hs
      have hf := (hC (s ^ N)).1.1
      refine ⟨hf.1, hf.2.1, hf.2.2.1, ?_, Φ s, (w691294 s hs.1 hs.2).1⟩
      simp only [w819175]; exact hf.2.2.2)
  obtain ⟨han, -⟩ := w325233 0 0
  obtain ⟨m, a, ha, b, hb, hab⟩ := w173728.w292183 han (by
    obtain ⟨B, hB⟩ := (w325233 0 0).2
    exact hB.mono fun s hs => hs.1)
  simp only [w819175] at hab
  have hmi : ∀ᶠ s in 𝓝[≠] (0 : ℂ), a * ‖s‖ ^ m ≤ ‖v015178 (M' s).tow569116 (M 0).tow569116‖ := by
    filter_upwards [nhdsWithin_le_nhds hab] with s hs using hs.1
  have w918250 := fun i j => w221249 g n (fun s => M (s ^ N)) M' μ r i j hg hr hdiff w107972 (by
      filter_upwards [w752278] with s hs
      refine ⟨?_, Φ s, w691294 s hs.1 hs.2⟩
      simp only [w819175]; exact (hC _).1)
  have w346771 : ∀ s, v015178 (M' s).tow569116 (M (s ^ N)).tow569116 =
      v015178 (M' s).tow569116 (M 0).tow569116 := by
    intro s; simp only [v015178, v585129, (hC (s ^ N)).1.1.2.2.2]
  have hpos : ∀ s, ∑ a, v585129 (M (s ^ N)).tow569116 a = ∑ a, v585129 (M 0).tow569116 a := by
    intro s; simp only [v585129, (hC (s ^ N)).1.1.2.2.2]
  refine ⟨(m : ℝ) / N, by positivity, fun p => ?_, ?_⟩
  · rcases p with ⟨j, w⟩ | ⟨i, j⟩
    · rcases lt_or_ge w 0 with hw | hw
      · refine ⟨0, Filter.Eventually.of_forall fun s => ?_⟩
        have h0 : (M s).v493246 (Sum.inl (j, w)) = 0 := (hC s).1.1.2.1 j w hw
        rw [h0, norm_zero, zero_mul]
      · obtain ⟨w', rfl⟩ := Int.eq_ofNat_of_zero_le hw
        obtain ⟨-, B, hB⟩ := w325233 j w'
        have hw' : (v185394.v668546 (Sum.inl (j, (w' : ℤ)) : v185394 n)).toNat = w' := by
          simp [v185394.v668546]
        refine ⟨B / a ^ w', ?_⟩
        rw [hw']
        refine w173728.w836529 hN ha (y := fun t => (M t).v493246 (Sum.inl (j, (w' : ℤ))))
          (sp := fun s => ((μ s : ℂˣ) : ℂ)) w441133 ?_ hmi
        filter_upwards [hB] with s hs
        simp only [w819175] at hs
        exact hs.2
    · obtain ⟨B, hB⟩ := w918250 i j
      have hw' : (v185394.v668546 (Sum.inr (i, j) : v185394 n)).toNat = j := by
        simp [v185394.v668546]
      refine ⟨B / a ^ j, ?_⟩
      rw [hw']
      refine w173728.w836529 hN ha (y := fun t => (M t).v493246 (Sum.inr (i, j)))
        (sp := fun s => ((μ s : ℂˣ) : ℂ)) w441133 ?_ hmi
      filter_upwards [hB] with s hs
      simp only [w819175] at hs
      exact hs
  · obtain ⟨c, hc, w702812⟩ := hE.w870754 g (fun s => (M' s).tow569116) hg hdisc
    refine ⟨c / b ^ 2, by positivity, w173728.v485831 hN ?_⟩
    obtain ⟨-, B, hB⟩ := w325233 0 0
    filter_upwards [hB, w752278, nhdsWithin_le_nhds hab, nhdsWithin_le_nhds w702812]
      with s hs hs' hab' w861638 H hH
    simp only [w819175] at hs
    have hq : 0 < ‖s‖ := norm_pos_iff.mpr hs'.1
    have hsr : s ∈ ball (0 : ℂ) r := mem_ball_zero_iff.mpr hs'.2
    have hf := (hC (s ^ N)).1.1
    have hiS := w691294 s hs'.1 hs'.2
    have hint' : IsIntegrallyClosed (M' s).ring := by
      have h1 := (hC (s ^ N)).2
      rw [← hiS.1.2]
      exact @IsIntegrallyClosed.of_equiv _ _ _ _
        ((Φ s).subalgebraMap (M (s ^ N)).ring).toRingEquiv h1
    obtain ⟨H', w837062⟩ := (hE.w276170 g (M' s).tow569116 (w107972 s hsr).2.1 hint').1
    have heq := (hE.w276170 g (M (s ^ N)).tow569116 hf.1 (hC _).2).2 (M' s).tow569116 (μ s) (Φ s)
      H H' hf.2.1 (w107972 s hsr).2.1 hiS.1 hH w837062
    rw [w346771, hpos, w441133 s hs'.1] at heq
    have hc' := w861638 H' w837062
    have w155656 : 0 < ‖v015178 (M' s).tow569116 (M 0).tow569116‖ := norm_pos_iff.mpr hs.1
    have key := w173728.w051798 hq hN (∑ a, v585129 (M 0).tow569116 a) m e
    rw [norm_pow]
    set X := (‖s‖ ^ N) ^ (2 * (((∑ a, v585129 (M 0).tow569116 a : ℕ) : ℝ) * ((e : ℝ) / N)
      - (m : ℝ) / N))
    set Y := ‖s‖ ^ m
    set A2 := (‖s‖ ^ (e : ℝ)) ^ (2 * ∑ a, v585129 (M 0).tow569116 a)
    set m768693 := ‖v015178 (M' s).tow569116 (M 0).tow569116‖
    have hA : A2 * c ≤ A2 * H'.det.re := mul_le_mul_of_nonneg_left hc' (by positivity)
    have w226290 : m768693 ^ 2 ≤ (b * Y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hab'.2 2
    have w055743 : b ≠ 0 := hb.ne'
    refine le_of_mul_le_mul_right ?_ (pow_pos w155656 2)
    calc c / b ^ 2 * X * m768693 ^ 2 ≤ c / b ^ 2 * X * (b * Y) ^ 2 := by gcongr
      _ = c * (X * Y ^ 2) := by field_simp
      _ = A2 * c := by rw [key]; ring
      _ ≤ A2 * H'.det.re := hA
      _ = H.det.re * m768693 ^ 2 := heq.symm

end w439130.w705092.w494574.v074912
