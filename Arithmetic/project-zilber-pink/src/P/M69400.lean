module
public import Mathlib

@[expose] public section

open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped ENNReal NNReal nonZeroDivisors Pointwise

noncomputable section

namespace w883580.Field

variable {L : Type*} [Field L] [NumberField L]

def w507151 (χ : 𝓞 L → ℝ) : Prop :=
  ∀ a b : 𝓞 L, a ≠ 0 → b ≠ 0 → χ (a * b) = χ a + χ b

theorem w063042 :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ J : Ideal (𝓞 L), J ≠ ⊥ → ∃ α ∈ J, α ≠ 0 ∧
      house (α : L) ≤ (B * Ideal.absNorm J) ^ ((Module.finrank ℚ L : ℝ)⁻¹) := by
  classical
  set V : ℝ≥0∞ := MeasureTheory.volume (ZSpan.fundamentalDomain (latticeBasis L)) *
    (2 : ℝ≥0∞) ^ (Module.finrank ℝ (mixedSpace L)) with w885043
  have hV : V ≠ ⊤ := by
    have := minkowskiBound_lt_top L 1
    rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis] at this
    simpa [w885043, mul_assoc] using this.ne
  set v : ℝ≥0 := V.toNNReal
  refine ⟨(v + 1 : ℝ≥0), by simp, fun J w513829 => ?_⟩
  set n : ℕ := Ideal.absNorm J with hn
  have w143865 : n ≠ 0 := by simpa [hn, Ideal.absNorm_eq_zero_iff] using w513829
  let I : (FractionalIdeal (𝓞 L)⁰ L)ˣ :=
    Units.mk0 (J : FractionalIdeal (𝓞 L)⁰ L) (FractionalIdeal.coeIdeal_ne_zero.mpr w513829)
  set d := Module.finrank ℚ L
  have hd : 0 < d := Module.finrank_pos
  let R : ℝ≥0 := ((v + 1) * n) ^ ((d : ℝ)⁻¹)
  have hR : R ^ d = (v + 1) * n := by
    simp only [R]
    rw [← NNReal.rpow_natCast, ← NNReal.rpow_mul, inv_mul_cancel₀ (by positivity),
      NNReal.rpow_one]
  have w148386 : FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 L)⁰ L) = n := by
    rw [FractionalIdeal.absNorm_eq' 1 J]
    · simp [hn]
    · simp [I, FractionalIdeal.coe_coeIdeal, IsLocalization.coeSubmodule]
  have w062960 : minkowskiBound L I = V * n := by
    rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis]
    simp only [Units.val_mk0, I] at w148386 ⊢
    rw [w148386, w885043]
    simp only [Rat.cast_natCast, ENNReal.ofReal_natCast]
    ring
  obtain ⟨a, ha, ha0, hlt⟩ := exists_ne_zero_mem_ideal_lt (K := L) (I := I) (f := fun _ => R) (by
    rw [convexBodyLT_volume, w062960, Finset.prod_pow_eq_pow_sum, sum_mult_eq, hR,
      ← ENNReal.coe_toNNReal hV]
    have h1 : (1 : ℝ≥0) ≤ convexBodyLTFactor L := one_le_convexBodyLTFactor L
    have : v * n < convexBodyLTFactor L * ((v + 1) * n) := by
      have hn' : (0 : ℝ≥0) < n := by exact_mod_cast Nat.pos_of_ne_zero w143865
      calc v * n < (v + 1) * n := by gcongr; exact lt_add_one v
        _ ≤ convexBodyLTFactor L * ((v + 1) * n) := le_mul_of_one_le_left (by positivity) h1
    exact_mod_cast this)
  obtain ⟨α, hα, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp ha
  refine ⟨α, hα, by rintro rfl; simp at ha0, ?_⟩
  have hle : house ((α : 𝓞 L) : L) ≤ R := by
    rw [house, canonicalEmbedding.norm_le_iff]
    intro φ
    exact (hlt (InfinitePlace.mk φ)).le
  simpa [R, NNReal.coe_rpow] using hle

theorem w507151.v117787 {χ : 𝓞 L → ℝ} (hχ : w507151 χ) : χ 1 = 0 := by
  have h := hχ 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at h
  linarith

theorem w507151.v836588 {χ : 𝓞 L → ℝ} (hχ : w507151 χ) {a : 𝓞 L} (ha : a ≠ 0)
    (n : ℕ) : χ (a ^ n) = n * χ a := by
  induction n with
  | zero => simp [hχ.v117787]
  | succ n ih =>
    rw [pow_succ, hχ _ _ (pow_ne_zero n ha) ha, ih]
    push_cast
    ring

theorem w801830 {x y K : ℝ} (h : ∀ n : ℕ, 0 < n → n * x ≤ n * y + K) :
    x ≤ y := by
  by_contra hxy
  rw [not_le] at hxy
  have hpos : 0 < x - y := sub_pos.mpr hxy
  obtain ⟨n, hn⟩ := exists_nat_gt (K / (x - y))
  have h1 := h (n + 1) n.succ_pos
  have h2 : K < n * (x - y) := (div_lt_iff₀ hpos).mp hn
  push_cast at h1
  nlinarith

theorem w135489 {a : 𝓞 L} (ha : a ≠ 0) :
    ∃ a' : 𝓞 L, a' ≠ 0 ∧ a * a' = ((Algebra.norm ℤ a).natAbs : 𝓞 L) ∧
      Algebra.norm ℤ a * Algebra.norm ℤ a' =
        ((Algebra.norm ℤ a).natAbs : ℤ) ^ Module.finrank ℚ L := by
  have hmem := Ideal.absNorm_mem (Ideal.span {a})
  rw [Ideal.absNorm_span_singleton, Ideal.mem_span_singleton] at hmem
  obtain ⟨a', h⟩ := hmem
  have hN : (Algebra.norm ℤ a).natAbs ≠ 0 := by
    simpa [Int.natAbs_eq_zero, Algebra.norm_eq_zero_iff] using ha
  refine ⟨a', ?_, h.symm, ?_⟩
  · rintro rfl
    exact hN (Nat.cast_eq_zero.mp (h.trans (mul_zero a)))
  · rw [← map_mul, ← h, Algebra.norm_natCast, RingOfIntegers.rank]

theorem w546975 {χ : 𝓞 L → ℝ} {c C : ℝ} (hc : 0 ≤ c)
    (w305320 : ∀ a : 𝓞 L, a ≠ 0 → χ a ≤ c * Real.log (house (a : L)) + C) :
    ∃ K : ℝ, ∀ J : Ideal (𝓞 L), J ≠ ⊥ → ∃ α ∈ J, α ≠ 0 ∧
      χ α ≤ c * Real.log (Ideal.absNorm J) / Module.finrank ℚ L + K := by
  obtain ⟨B, hB, hex⟩ := w063042 (L := L)
  have hd : (0 : ℝ) < Module.finrank ℚ L := by exact_mod_cast Module.finrank_pos
  refine ⟨c * Real.log B / Module.finrank ℚ L + C, fun J w513829 => ?_⟩
  obtain ⟨α, hα, hα0, hle⟩ := hex J w513829
  refine ⟨α, hα, hα0, ?_⟩
  have hN : (1 : ℝ) ≤ Ideal.absNorm J := by
    have : Ideal.absNorm J ≠ 0 := by simpa [Ideal.absNorm_eq_zero_iff] using w513829
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have w115161 : 0 < house (α : L) := by
    rw [house, norm_pos_iff]
    intro h0
    apply hα0
    have : ((α : 𝓞 L) : L) = 0 := (map_eq_zero_iff _ (canonicalEmbedding L).injective).mp h0
    exact_mod_cast this
  have w463900 : Real.log (house (α : L)) ≤
      (Real.log B + Real.log (Ideal.absNorm J)) / Module.finrank ℚ L := by
    calc Real.log (house (α : L))
        ≤ Real.log ((B * Ideal.absNorm J) ^ ((Module.finrank ℚ L : ℝ)⁻¹)) :=
          Real.log_le_log w115161 hle
      _ = (Real.log B + Real.log (Ideal.absNorm J)) / Module.finrank ℚ L := by
          rw [Real.log_rpow (by positivity), Real.log_mul (by positivity) (by positivity)]
          ring
  calc χ α ≤ c * Real.log (house (α : L)) + C := w305320 α hα0
    _ ≤ c * ((Real.log B + Real.log (Ideal.absNorm J)) / Module.finrank ℚ L) + C := by gcongr
    _ = _ := by ring

theorem w507151.w174503 {χ : 𝓞 L → ℝ} (hχ : w507151 χ) {c C : ℝ}
    (w201631 : ∀ a : 𝓞 L, a ≠ 0 → 0 ≤ χ a)
    (w305320 : ∀ a : 𝓞 L, a ≠ 0 → χ a ≤ c * Real.log (house (a : L)) + C)
    (hint : ∀ q : ℤ, q ≠ 0 → χ (q : 𝓞 L) = c * Real.log |(q : ℝ)|) :
    ∀ a : 𝓞 L, a ≠ 0 →
      χ a = c * Real.log |((Algebra.norm ℤ a : ℤ) : ℝ)| / Module.finrank ℚ L := by
  have hc : 0 ≤ c := by
    have h2 := hint 2 two_ne_zero
    have h0 := w201631 ((2 : ℤ) : 𝓞 L) (Int.cast_ne_zero.mpr two_ne_zero)
    rw [h2] at h0
    have hl : 0 < Real.log |((2 : ℤ) : ℝ)| := by norm_num [Real.log_pos]
    exact nonneg_of_mul_nonneg_left h0 hl
  obtain ⟨K, hK⟩ := w546975 hc w305320
  have hd : (0 : ℝ) < Module.finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have w108786 : ∀ b : 𝓞 L, b ≠ 0 →
      χ b ≤ c * Real.log |((Algebra.norm ℤ b : ℤ) : ℝ)| / Module.finrank ℚ L := by
    intro b hb
    apply w801830 (K := K)
    intro n _
    have w513829 : Ideal.span {b ^ n} ≠ ⊥ := by
      simpa [Ideal.span_singleton_eq_bot] using pow_ne_zero n hb
    obtain ⟨α, hα, hα0, hle⟩ := hK _ w513829
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hα
    have hs : s ≠ 0 := left_ne_zero_of_mul hα0
    rw [hχ _ _ hs (pow_ne_zero _ hb), hχ.v836588 hb, Ideal.absNorm_span_singleton, _root_.map_pow,
      Int.natAbs_pow, Nat.cast_pow, Real.log_pow, Nat.cast_natAbs, Int.cast_abs] at hle
    have := w201631 s hs
    have he : c * (n * Real.log |((Algebra.norm ℤ b : ℤ) : ℝ)|) / Module.finrank ℚ L =
        n * (c * Real.log |((Algebra.norm ℤ b : ℤ) : ℝ)| / Module.finrank ℚ L) := by ring
    linarith
  intro a ha
  obtain ⟨a', ha', hmul, hnorm⟩ := w135489 ha
  set m := (Algebra.norm ℤ a).natAbs with hm
  have hm0 : m ≠ 0 := by simpa [hm, Int.natAbs_eq_zero, Algebra.norm_eq_zero_iff] using ha
  have w944736 : |((Algebra.norm ℤ a : ℤ) : ℝ)| = m := by rw [hm, Nat.cast_natAbs, Int.cast_abs]
  have hsum : χ a + χ a' = c * Real.log m := by
    rw [← hχ _ _ ha ha', hmul]
    have := hint (m : ℤ) (by exact_mod_cast hm0)
    rw [Int.cast_natCast] at this
    rw [this]
    simp
  have w406896 : Real.log |((Algebra.norm ℤ a' : ℤ) : ℝ)| =
      Module.finrank ℚ L * Real.log m - Real.log m := by
    have hR : (m : ℝ) * |((Algebra.norm ℤ a' : ℤ) : ℝ)| = (m : ℝ) ^ Module.finrank ℚ L := by
      have := congrArg (fun z : ℤ => |(z : ℝ)|) hnorm
      simp only [Int.cast_mul, abs_mul, Int.cast_pow, Int.cast_natCast, abs_pow,
        Nat.abs_cast] at this
      rw [w944736] at this
      exact this
    have w155656 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
    have w713276 : |((Algebra.norm ℤ a' : ℤ) : ℝ)| ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hR
      exact (pow_pos w155656 _).ne' hR.symm
    have := congrArg Real.log hR
    rw [Real.log_mul w155656.ne' w713276, Real.log_pow] at this
    linarith
  have h1 := w108786 a ha
  have h2 := w108786 a' ha'
  rw [w406896] at h2
  rw [w944736] at h1 ⊢
  have he : c * (Module.finrank ℚ L * Real.log m - Real.log m) / Module.finrank ℚ L =
      c * Real.log m - c * Real.log m / Module.finrank ℚ L := by
    field_simp
  linarith

theorem w507151.w902383 {χ : 𝓞 L → ℝ} (hχ : w507151 χ) {c C : ℝ}
    {ℓ : ℕ} [Fact ℓ.Prime]
    (w201631 : ∀ a : 𝓞 L, a ≠ 0 → 0 ≤ χ a)
    (w305320 : ∀ a : 𝓞 L, a ≠ 0 → χ a ≤ c * Real.log (house (a : L)) + C)
    (hint : ∀ q : ℤ, q ≠ 0 → χ (q : 𝓞 L) = c * (padicValInt ℓ q : ℝ) * Real.log ℓ) :
    ∀ a : 𝓞 L, a ≠ 0 →
      χ a = c * (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) * Real.log ℓ / Module.finrank ℚ L := by
  have hℓ : ℓ.Prime := Fact.out
  have w716609 : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast hℓ.one_lt)
  have w083233 : ∀ m : ℕ, m ≠ 0 → χ (m : 𝓞 L) = c * (padicValNat ℓ m : ℝ) * Real.log ℓ := by
    intro m hm
    have := hint (m : ℤ) (by exact_mod_cast hm)
    rwa [Int.cast_natCast, padicValInt.of_nat] at this
  have hc : 0 ≤ c := by
    have h0 := w201631 (ℓ : 𝓞 L) (Nat.cast_ne_zero.mpr hℓ.ne_zero)
    rw [w083233 ℓ hℓ.ne_zero, padicValNat_self, Nat.cast_one, mul_one] at h0
    exact nonneg_of_mul_nonneg_left h0 w716609
  obtain ⟨K, hK⟩ := w546975 hc w305320
  have hd : (0 : ℝ) < Module.finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have w108786 : ∀ b : 𝓞 L, b ≠ 0 →
      χ b ≤ c * (padicValInt ℓ (Algebra.norm ℤ b) : ℝ) * Real.log ℓ / Module.finrank ℚ L := by
    intro b hb
    obtain ⟨b', hb', hmul, -⟩ := w135489 hb
    set m := (Algebra.norm ℤ b).natAbs with hm
    have hm0 : m ≠ 0 := by simpa [hm, Int.natAbs_eq_zero, Algebra.norm_eq_zero_iff] using hb
    set k := padicValNat ℓ m with hk
    rw [show padicValInt ℓ (Algebra.norm ℤ b) = k from rfl]
    obtain ⟨m', hm'⟩ : ℓ ^ k ∣ m := pow_padicValNat_dvd
    have hsum : χ b + χ b' = c * k * Real.log ℓ := by
      rw [← hχ _ _ hb hb', hmul, w083233 m hm0]
    apply w801830 (K := K)
    intro n _
    set J : Ideal (𝓞 L) := Ideal.span {b ^ n, (ℓ : 𝓞 L) ^ (n * k)}
    have w841186 : b ^ n ∈ J := Ideal.subset_span (Set.mem_insert _ _)
    have w591239 : (ℓ : 𝓞 L) ^ (n * k) ∈ J := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    have w513829 : J ≠ ⊥ := by
      intro h
      rw [h, Ideal.mem_bot] at w841186
      exact pow_ne_zero n hb w841186
    have w333736 : Real.log (Ideal.absNorm J) ≤ ((n * k : ℕ) : ℝ) * Real.log ℓ := by
      have h1 : Ideal.absNorm J ∣ ℓ ^ (n * k * Module.finrank ℚ L) := by
        have := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem J).mpr w591239)
        rwa [← Nat.cast_pow, Ideal.absNorm_span_natCast, RingOfIntegers.rank, ← pow_mul] at this
      have h2 : Ideal.absNorm J ∣ m ^ n := by
        have := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem J).mpr w841186)
        rwa [Ideal.absNorm_span_singleton, _root_.map_pow, Int.natAbs_pow] at this
      obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hℓ).mp h1
      rw [hj] at h2 ⊢
      have w061180 : j ≤ n * k := by
        have := (padicValNat_dvd_iff_le (pow_ne_zero n hm0)).mp h2
        simpa [hk] using this
      rw [Nat.cast_pow, Real.log_pow]
      gcongr
    obtain ⟨α, hα, hα0, hle⟩ := hK J w513829
    obtain ⟨s, t, hst⟩ := Ideal.mem_span_pair.mp hα
    have w872332 : b ^ n * b' ^ n = (ℓ : 𝓞 L) ^ (n * k) * (m' : 𝓞 L) ^ n := by
      rw [← mul_pow, hmul, hm', Nat.cast_mul, Nat.cast_pow, mul_pow, ← pow_mul, mul_comm k n]
    have w036682 : α * b' ^ n = (ℓ : 𝓞 L) ^ (n * k) * (s * (m' : 𝓞 L) ^ n + t * b' ^ n) := by
      linear_combination (-(b' ^ n)) * hst + s * w872332
    have w283460 : (ℓ : 𝓞 L) ^ (n * k) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hℓ.ne_zero)
    have w814361 : s * (m' : 𝓞 L) ^ n + t * b' ^ n ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at w036682
      exact mul_ne_zero hα0 (pow_ne_zero n hb') w036682
    have w529590 : χ α + n * χ b' =
        c * ((n * k : ℕ) : ℝ) * Real.log ℓ + χ (s * (m' : 𝓞 L) ^ n + t * b' ^ n) := by
      rw [← hχ.v836588 hb', ← hχ _ _ hα0 (pow_ne_zero n hb'), w036682, hχ _ _ w283460 w814361, ← Nat.cast_pow,
        w083233 _ (pow_ne_zero _ hℓ.ne_zero), padicValNat.prime_pow]
    have w305034 := w201631 _ w814361
    have w946225 : c * Real.log (Ideal.absNorm J) ≤ c * (((n * k : ℕ) : ℝ) * Real.log ℓ) :=
      mul_le_mul_of_nonneg_left w333736 hc
    have e2 : c * Real.log (Ideal.absNorm J) / Module.finrank ℚ L ≤
        c * (((n * k : ℕ) : ℝ) * Real.log ℓ) / Module.finrank ℚ L :=
      div_le_div_of_nonneg_right w946225 hd.le
    have h3 : (n : ℝ) * χ b + n * χ b' = n * (c * k * Real.log ℓ) := by rw [← mul_add, hsum]
    have e1 : c * (((n * k : ℕ) : ℝ) * Real.log ℓ) / Module.finrank ℚ L =
        n * (c * k * Real.log ℓ / Module.finrank ℚ L) := by push_cast; ring
    have w694113 : c * ((n * k : ℕ) : ℝ) * Real.log ℓ = n * (c * k * Real.log ℓ) := by push_cast; ring
    linarith
  intro a ha
  obtain ⟨a', ha', hmul, hnorm⟩ := w135489 ha
  set m := (Algebra.norm ℤ a).natAbs with hm
  have hm0 : m ≠ 0 := by simpa [hm, Int.natAbs_eq_zero, Algebra.norm_eq_zero_iff] using ha
  have w984532 : Algebra.norm ℤ a ≠ 0 := by simpa [Algebra.norm_eq_zero_iff] using ha
  have w601236 : Algebra.norm ℤ a' ≠ 0 := by simpa [Algebra.norm_eq_zero_iff] using ha'
  have hva : padicValInt ℓ (Algebra.norm ℤ a) = padicValNat ℓ m := rfl
  have hsum : χ a + χ a' = c * (padicValNat ℓ m : ℝ) * Real.log ℓ := by
    rw [← hχ _ _ ha ha', hmul, w083233 m hm0]
  have hv' : (padicValInt ℓ (Algebra.norm ℤ a') : ℝ) =
      Module.finrank ℚ L * (padicValNat ℓ m : ℝ) - padicValNat ℓ m := by
    have := congrArg (padicValInt ℓ) hnorm
    rw [padicValInt.mul w984532 w601236, hva, ← Nat.cast_pow, padicValInt.of_nat, padicValNat.pow] at this
    have h' : ((padicValNat ℓ m + padicValInt ℓ (Algebra.norm ℤ a') : ℕ) : ℝ) =
        ((Module.finrank ℚ L * padicValNat ℓ m : ℕ) : ℝ) := by rw [this]
    push_cast at h'
    linarith
  have h1 := w108786 a ha
  have h2 := w108786 a' ha'
  rw [hv'] at h2
  rw [hva] at h1 ⊢
  have he : c * (Module.finrank ℚ L * (padicValNat ℓ m : ℝ) - padicValNat ℓ m) * Real.log ℓ /
      Module.finrank ℚ L = c * (padicValNat ℓ m : ℝ) * Real.log ℓ -
        c * (padicValNat ℓ m : ℝ) * Real.log ℓ / Module.finrank ℚ L := by
    field_simp
  linarith

end w883580.Field
