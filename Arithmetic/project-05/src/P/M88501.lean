module
public import P.M15260
public import P.M99787
public import P.M30933
public import P.M65979
public import P.M45196
public import P.M33373

@[expose] public section


namespace w387988

open NumberField IsDedekindDomain Module Polynomial w351061 WithZero

section w687158

variable {L : Type} [Field L] [NumberField L]

private theorem w107661 {z : L} {v : HeightOneSpectrum (𝓞 L)}
    (w573381 : v ∉ w241348 z) : v.valuation L z ≤ 1 := by
  by_cases hz : z = 0
  · simp [hz]
  · exact (not_not.1 (fun h => w573381 ((w172054 hz).2 h))).le

private theorem w800588 {z : L} (hz : z ≠ 0)
    {v : HeightOneSpectrum (𝓞 L)} (w573381 : v ∉ w241348 z) : v.valuation L z = 1 :=
  not_not.1 (fun h => w573381 ((w172054 hz).2 h))

private theorem w848680 (v : HeightOneSpectrum (𝓞 L)) (n : ℤ) :
    v.valuation L (n : L) ≤ 1 := by
  have : (n : L) = algebraMap (𝓞 L) L (n : 𝓞 L) := by simp
  rw [this]
  exact v.valuation_le_one _

private theorem w165770 {S : Finset (HeightOneSpectrum (𝓞 L))} {r : ℕ} {z : L}
    (h : ∀ v ∉ S, ∃ t : ℤ, v.valuation L z = exp ((r : ℤ) * t)) : w898727 S r z := by
  intro v w573381
  obtain ⟨t, ht⟩ := h v w573381
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer L
  have w452736 : π ≠ 0 := by
    rintro rfl
    exact absurd hπ.symm (by simp)
  refine ⟨π ^ (-t), zpow_ne_zero _ w452736, ?_⟩
  rw [map_div₀, map_pow, map_zpow₀, hπ, ht, ← exp_zsmul, ← exp_nsmul, div_eq_one_iff_eq
    (by simp)]
  congr 1
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

private theorem w548886 {v : HeightOneSpectrum (𝓞 L)} {e c : L} {h : L[X]} {x : ℤ}
    (hc : v.valuation L c = 1) (hh : ∀ i, v.valuation L (h.coeff i) ≤ 1)
    (hlt : v.valuation L ((x : L) - e) < 1) :
    v.valuation L (((x : L) - e) * h.eval (x : L) + c) = 1 := by
  have w000881 : v.valuation L (h.eval (x : L)) ≤ 1 := by
    rw [eval_eq_sum_range]
    refine Valuation.map_sum_le _ (fun i _ => ?_)
    rw [map_mul, map_pow]
    exact mul_le_one' (hh i) (pow_le_one₀ zero_le (w848680 v x))
  rw [Valuation.map_add_eq_of_lt_right, hc]
  rw [hc, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' w000881) hlt

private theorem w761121 {f : L[X]} (hf : f ≠ 0) (e : L) :
    ∃ T : Finset (HeightOneSpectrum (𝓞 L)), ∀ (x : ℤ) (y : L) (m : ℕ), y ≠ 0 →
      f.eval (x : L) = y ^ m → (x : L) ≠ e → ∀ v ∉ T, ∃ α β : ℤ,
        v.valuation L ((x : L) - e) = exp α ∧ (f.rootMultiplicity e : ℤ) * α = m * β := by
  classical
  obtain ⟨q, hq, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf e
  set h := q /ₘ (X - C e)
  have w255491 : ∀ t : L, q.eval t = (t - e) * h.eval t + q.eval e := by
    intro t
    conv_lhs => rw [← modByMonic_add_div q (X - C e), modByMonic_X_sub_C_eq_C_eval]
    simp only [eval_add, eval_C, eval_mul, eval_sub, eval_X]
    ring
  refine ⟨w241348 e ∪ w241348 (q.eval e) ∪
    (Finset.range (h.natDegree + 1)).biUnion (fun i => w241348 (h.coeff i)), ?_⟩
  intro x y m hy hxy hxe v w573381
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, not_or, not_exists,
    not_and] at w573381
  obtain ⟨⟨w806057, w008990⟩, w735866⟩ := w573381
  have hz : (x : L) - e ≠ 0 := sub_ne_zero.2 hxe
  have hy0 : v.valuation L y ≠ 0 := by simpa using hy
  have w333658 : v.valuation L ((x : L) - e) ≠ 0 := by simpa using hz
  have hle : v.valuation L ((x : L) - e) ≤ 1 :=
    Valuation.map_sub_le _ (w848680 v x)
      (w107661 w806057)
  rcases hle.lt_or_eq with hlt | heq
  · refine ⟨log (v.valuation L ((x : L) - e)), log (v.valuation L y), (exp_log w333658).symm, ?_⟩
    have w190203 : q.eval e ≠ 0 := fun h0 => hnd (dvd_iff_isRoot.2 h0)
    have hc := w800588 w190203 w008990
    have hh : ∀ i, v.valuation L (h.coeff i) ≤ 1 := by
      intro i
      by_cases hi : i < h.natDegree + 1
      · exact w107661 (w735866 i hi)
      · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
        simp
    have hqv : v.valuation L (q.eval (x : L)) = 1 := by
      rw [w255491]
      exact w548886 hc hh hlt
    have key : v.valuation L y ^ m = v.valuation L ((x : L) - e) ^ f.rootMultiplicity e := by
      rw [hq] at hxy
      rw [← map_pow, ← hxy]
      simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, map_mul, map_pow, hqv, mul_one]
    rw [← exp_log hy0, ← exp_log w333658, ← exp_nsmul, ← exp_nsmul] at key
    have := exp_injective key
    simp only [nsmul_eq_mul] at this
    linarith
  · exact ⟨0, 0, by rw [heq, exp_zero], by simp⟩

end w687158

private theorem w407325 {k K m : ℕ} {α β : ℤ} (hk : k ∣ K) (hm : 0 < m)
    (h : (k : ℤ) * α = m * β) : ((m / Nat.gcd m K : ℕ) : ℤ) ∣ α := by
  have hg : 0 < Nat.gcd m K := Nat.gcd_pos_of_pos_left _ hm
  have hcop : IsCoprime ((m / Nat.gcd m K : ℕ) : ℤ) ((K / Nat.gcd m K : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.2 (Nat.coprime_div_gcd_div_gcd hg)
  obtain ⟨j, hj⟩ := hk
  have w895501 : (m : ℤ) ∣ (K : ℤ) * α := ⟨j * β, by rw [hj]; push_cast; linear_combination j * h⟩
  have hm' : (m : ℤ) = ((m / Nat.gcd m K : ℕ) : ℤ) * (Nat.gcd m K : ℤ) := by
    exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_left m K)).symm
  have hK' : (K : ℤ) = ((K / Nat.gcd m K : ℕ) : ℤ) * (Nat.gcd m K : ℤ) := by
    exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_right m K)).symm
  have hg0 : ((Nat.gcd m K : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  rw [hm', hK', mul_right_comm] at w895501
  have h2 := (mul_dvd_mul_iff_right hg0).1 w895501
  exact hcop.dvd_of_dvd_mul_left h2

private theorem w468240 {L : Type} [Field L] [NumberField L] {c : ℝ}
    (hc : w774831 (finrank ℚ L) c) {f : ℤ[X]} (hf : f ≠ 0) {e₁ e₂ : L} (h12 : e₁ ≠ e₂)
    (h₁ : aeval e₁ f = 0) (h₂ : aeval e₂ f = 0) :
    ∃ (M₀ : ℕ) (B : ℝ), ∀ (x y : ℤ) (m : ℕ), M₀ ≤ m → 2 ≤ |y| → f.eval x = y ^ m →
      Real.log (max |(x : ℝ)| 1) ≤ B := by
  classical
  set fL := f.map (algebraMap ℤ L)
  have w524057 : fL ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℤ L).injective_int).2 hf
  have w432456 : ∀ e : L, aeval e f = 0 → fL.eval e = 0 := fun e he => by
    rwa [eval_map, ← aeval_def]
  set k₁ := fL.rootMultiplicity e₁
  set k₂ := fL.rootMultiplicity e₂
  have hk₁ : 0 < k₁ := (rootMultiplicity_pos w524057).2 (w432456 _ h₁)
  have hk₂ : 0 < k₂ := (rootMultiplicity_pos w524057).2 (w432456 _ h₂)
  have hK : 0 < k₁ * k₂ := Nat.mul_pos hk₁ hk₂
  obtain ⟨T₁, hT₁⟩ := w761121 w524057 e₁
  obtain ⟨T₂, hT₂⟩ := w761121 w524057 e₂
  set a : L := (f.leadingCoeff : L)
  have ha : a ≠ 0 := by simp [a, hf]
  set S := w241348 a ∪ T₁ ∪ T₂
  refine ⟨3 * (k₁ * k₂), c * (1 + ht (a * e₁) + ht (a * e₂) + Real.log |(discr L : ℝ)| +
    w698540 S) + ht a, ?_⟩
  intro x y m hm hy hxy
  have hy0 : (y : L) ≠ 0 := Int.cast_ne_zero.2 (by rintro rfl; simp at hy)
  have hfx : fL.eval (x : L) = (y : L) ^ m := by
    rw [eval_intCast_map]
    simp [hxy]
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hxe : ∀ e : L, aeval e f = 0 → (x : L) ≠ e := by
    rintro e he rfl
    rw [w432456 _ he] at hfx
    exact hy0 ((pow_eq_zero_iff hm0.ne').1 hfx.symm)
  set r := m / Nat.gcd m (k₁ * k₂)
  have hr : 3 ≤ r := by
    have h1 : 3 ≤ m / (k₁ * k₂) := (Nat.le_div_iff_mul_le hK).2 (by linarith)
    exact h1.trans (Nat.div_le_div_left (Nat.gcd_le_right _ hK) (Nat.gcd_pos_of_pos_left _ hm0))
  have w462571 : ∀ (e : L) (k : ℕ) (T : Finset (HeightOneSpectrum (𝓞 L))), k ∣ k₁ * k₂ →
      (∀ v ∉ T, ∃ α β : ℤ, v.valuation L ((x : L) - e) = exp α ∧ (k : ℤ) * α = m * β) →
      (∀ v ∉ S, v ∉ T) → w898727 S r (a * x - a * e) := by
    intro e k T hk hT hTS
    apply w165770
    intro v w573381
    obtain ⟨α, β, hα, hαβ⟩ := hT v (hTS v w573381)
    obtain ⟨t, rfl⟩ := w407325 hk hm0 hαβ
    refine ⟨t, ?_⟩
    have hva : v ∉ w241348 a := fun h => w573381 (by simp [S, h])
    rw [← mul_sub, map_mul, w800588 ha hva, one_mul, hα]
  have hint : ∀ e : L, aeval e f = 0 → IsIntegral ℤ (a * e) := fun e he => by
    have := isIntegral_leadingCoeff_smul f e he
    rwa [zsmul_eq_mul] at this
  have hbound := hc L rfl S r (a * e₁) (a * e₂) (a * x) hr (hint _ h₁) (hint _ h₂)
    (fun h => h12 (mul_left_cancel₀ ha h))
    (fun v _ => by
      have : a * (x : L) = ((f.leadingCoeff * x : ℤ) : L) := by push_cast; rfl
      rw [this]
      exact w848680 v _)
    (fun h => hxe _ h₁ (mul_left_cancel₀ ha h)) (fun h => hxe _ h₂ (mul_left_cancel₀ ha h))
    (w462571 e₁ k₁ T₁ (dvd_mul_right _ _) (hT₁ x y m hy0 hfx (hxe _ h₁))
      (fun v w573381 h => w573381 (by simp [S, h])))
    (w462571 e₂ k₂ T₂ (dvd_mul_left _ _) (hT₂ x y m hy0 hfx (hxe _ h₂))
      (fun v w573381 h => w573381 (by simp [S, h])))
  rw [← w602686 (F := L)]
  calc ht (x : L) = ht (a⁻¹ * (a * x)) := by rw [inv_mul_cancel_left₀ ha]
    _ ≤ ht a⁻¹ + ht (a * x) := w748277 _ _
    _ ≤ _ := by rw [w212495]; linarith

private theorem w893982 {f : ℤ[X]} {M₀ : ℕ} {B : ℝ}
    (h : ∀ (x y : ℤ) (m : ℕ), M₀ ≤ m → 2 ≤ |y| → f.eval x = y ^ m →
      Real.log (max |(x : ℝ)| 1) ≤ B) :
    ∃ c : ℕ, ∀ (x y : ℤ) (m : ℕ), 2 ≤ |y| → f.eval x = y ^ m → m ≤ c := by
  set N : ℕ := ⌈Real.exp B⌉₊
  refine ⟨max M₀ ((Finset.Icc (-(N : ℤ)) N).sup fun x => (f.eval x).natAbs), ?_⟩
  intro x y m hy hxy
  rcases lt_or_ge m M₀ with hm | hm
  · exact hm.le.trans (le_max_left _ _)
  have hx : |(x : ℝ)| ≤ N := by
    have h1 := h x y m hm hy hxy
    have h2 : max |(x : ℝ)| 1 ≤ Real.exp B :=
      (Real.log_le_iff_le_exp (by positivity)).1 h1
    exact (le_max_left _ _).trans (h2.trans (Nat.le_ceil _))
  have hxI : x ∈ Finset.Icc (-(N : ℤ)) N := by
    rw [Finset.mem_Icc, ← abs_le]
    exact_mod_cast hx
  have hy2 : 2 ≤ y.natAbs := by
    have := Int.abs_eq_natAbs y
    omega
  have hlt : m < (f.eval x).natAbs := by
    rw [hxy, Int.natAbs_pow]
    exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hy2 m)
  exact le_max_of_le_right (hlt.le.trans (Finset.le_sup (f := fun x => (f.eval x).natAbs) hxI))

theorem w892789 : w726891 := by
  intro _ w210011 f hf
  have w029106 : f ≠ 0 := by
    rintro rfl
    simp at hf
  obtain ⟨z₁, z₂, hz₁, hz₂, w713276⟩ := (Set.one_lt_ncard_iff (rootSet_finite f ℂ)).1 hf
  rw [mem_rootSet] at hz₁ hz₂
  have hint : ∀ z : ℂ, aeval z f = 0 → IsIntegral ℚ z := fun z hz =>
    (show IsAlgebraic ℚ z from ⟨f.map (algebraMap ℤ ℚ),
      (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 w029106,
      by rw [aeval_map_algebraMap]; exact hz⟩).isIntegral
  set K := IntermediateField.adjoin ℚ ({z₁, z₂} : Set ℂ)
  have : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_adjoin_pair (hint _ hz₁.2) (hint _ hz₂.2)
  have : NumberField K := ⟨⟩
  obtain ⟨c, hc⟩ := w210011 (finrank ℚ K)
  let e₁ : K := ⟨z₁, IntermediateField.subset_adjoin _ _ (by simp)⟩
  let e₂ : K := ⟨z₂, IntermediateField.subset_adjoin _ _ (by simp)⟩
  have he : ∀ e : K, aeval (e : ℂ) f = 0 → aeval e f = 0 := by
    intro e he
    apply (algebraMap K ℂ).injective
    rw [← aeval_algebraMap_apply, map_zero]
    exact he
  obtain ⟨M₀, B, hB⟩ := w468240 hc w029106
    (e₁ := e₁) (e₂ := e₂) (fun h => w713276 (congrArg Subtype.val h)) (he e₁ hz₁.2) (he e₂ hz₂.2)
  exact w893982 hB

end w387988
