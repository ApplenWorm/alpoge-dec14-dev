module
public import P.M50596

@[expose] public section

noncomputable section
namespace w439130.v648205.w519749
open MvPolynomial w439130.v648205.w626428
open scoped Polynomial

private lemma w509895 {f : w260135} (hf : f ≠ 0) : v859438 f 1 f.totalDegree ≠ 0 := by
  obtain ⟨m, hm, w424745⟩ :=
    Finset.exists_mem_eq_sup f.support (support_nonempty.mpr hf) (fun s => s.sum fun _ e => e)
  have w795580 : m 0 + m 1 = f.totalDegree := by
    rw [totalDegree, w424745, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  intro h
  have hc := congrArg (fun p => Polynomial.coeff p (m 0)) h
  simp only [v859438, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single m] at hc
  · simp only [↓reduceIte] at hc
    exact (mem_support_iff.mp hm) hc
  · intro m' hm' w713276
    rw [Finset.mem_filter] at hm'
    rw [ite_eq_right_iff]
    intro h0
    refine absurd ?_ w713276
    have hw := hm'.2
    simp only [wt, mul_one] at hw
    have hw' : m' 0 + m' 1 = f.totalDegree := by exact_mod_cast hw
    have h1 : m' 1 = m 1 := by omega
    ext i
    fin_cases i
    · exact h0
    · exact h1
  · intro hm'
    exact absurd (Finset.mem_filter.mpr ⟨hm, by simp only [wt, mul_one]; exact_mod_cast w795580⟩) hm'

private lemma w580756 (f : w260135) (z : ℤ × ℤ) :
    ((val f z : ℚ) : ℝ) = aeval ![(z.1 : ℝ), (z.2 : ℝ)] f := by
  have h : ![(z.1 : ℝ), (z.2 : ℝ)] = algebraMap ℚ ℝ ∘ ![(z.1 : ℚ), (z.2 : ℚ)] := by
    ext i
    fin_cases i <;> simp
  rw [h, MvPolynomial.aeval_algebraMap_apply]
  simp [val, ev]

private lemma w122970 (hE : w501375) {f : w260135} {a : ℝ} (hd : 3 ≤ f.totalDegree)
    (hm : v490912 f 1 f.totalDegree a = 0) :
    ∃ κ c b : ℝ, 0 < κ ∧ 1 ≤ c ∧ 0 < b ∧ ∀ z : ℤ × ℤ, |(z.1 : ℝ) - a * z.2| ≤ κ * z.2 →
      c < z.2 → b * (z.2 : ℝ) ^ 3 ≤ |((val f z : ℚ) : ℝ)| := by
  have hf : f ≠ 0 := by
    rintro rfl
    simp at hd
  set E : ℝ[X] := (v859438 f 1 f.totalDegree).map (algebraMap ℚ ℝ) with w903910
  have w076856 : E ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ ℝ).injective).mpr (w509895 hf)
  have w686179 : E.eval a ≠ 0 := by
    intro h
    have h1 := (Polynomial.rootMultiplicity_pos w076856).mpr h
    have h2 : E.rootMultiplicity a = 0 := hm
    omega
  set m := |E.eval a| / 2 with w206037
  have hm0 : 0 < m := by positivity
  obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.mp E.continuous.continuousAt m hm0
  obtain ⟨c, hc1, hc⟩ := hE f 1 f.totalDegree (|a| + ε / 2) (m / 2)
    (fun s hs => by
      have h := le_totalDegree hs
      rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h
      simp only [wt, mul_one]
      exact_mod_cast h) (by positivity)
  refine ⟨ε / 2, c, m / 2, by positivity, hc1, by positivity, fun z hz w100591 => ?_⟩
  set u : ℝ := ((z.1 : ℤ) : ℝ) with w428303
  set v : ℝ := ((z.2 : ℤ) : ℝ) with w895335
  have w573381 : 1 < v := by linarith
  have w961853 : 0 < v := by linarith
  have hu : |u| ≤ (|a| + ε / 2) * v := by
    calc |u| = |(u - a * v) + a * v| := by ring_nf
      _ ≤ |u - a * v| + |a * v| := abs_add_le _ _
      _ ≤ ε / 2 * v + |a| * v := by rw [abs_mul, abs_of_pos w961853]; linarith
      _ = (|a| + ε / 2) * v := by ring
  have key := hc u v (by simpa [Real.rpow_one] using hu) w100591
  simp only [Rat.cast_one, Real.rpow_one, Rat.cast_natCast, Real.rpow_natCast, Polynomial.aeval_def,
    Polynomial.eval₂_eq_eval_map, ← w903910] at key
  have hq : |u / v - a| ≤ ε / 2 := by
    rw [show u / v - a = (u - a * v) / v by field_simp, abs_div, abs_of_pos w961853, div_le_iff₀ w961853]
    exact hz
  have w946731 : m ≤ |E.eval (u / v)| := by
    have h1 := hball (show dist (u / v) a < ε by rw [Real.dist_eq]; linarith)
    rw [Real.dist_eq] at h1
    have h2 := abs_sub_abs_le_abs_sub (E.eval a) (E.eval (u / v))
    rw [abs_sub_comm (E.eval a)] at h2
    linarith
  rw [w580756]
  have w624778 : v ^ 3 ≤ v ^ f.totalDegree := pow_le_pow_right₀ w573381.le hd
  have w323333 : 0 ≤ v ^ f.totalDegree := by positivity
  have h3 := abs_sub_abs_le_abs_sub (v ^ f.totalDegree * E.eval (u / v)) (aeval ![u, v] f)
  rw [abs_sub_comm, abs_mul, abs_of_nonneg w323333] at h3
  nlinarith

private lemma w417394 {f : w260135} {a κ c b : ℝ} (hκ : 0 < κ) (hc : 1 ≤ c) (hb : 0 < b)
    (h : ∀ z : ℤ × ℤ, |(z.1 : ℝ) - a * z.2| ≤ κ * z.2 → c < z.2 →
      b * (z.2 : ℝ) ^ 3 ≤ |((val f z : ℚ) : ℝ)|) :
    w731249 f (w447486 1 a κ c) := by
  refine ⟨1, 1 / 3, (2 * (|a| + κ) + 1) * (1 / b) ^ (2 / 3 : ℝ), one_ne_zero, by norm_num,
    fun N hN T hT => ?_⟩
  set V := (N / b) ^ (1 / 3 : ℝ) with w794312
  have hV : 0 ≤ V := by positivity
  set K := ⌊V⌋ with w347109
  set B := ⌊(|a| + κ) * V⌋ with w575850
  have hK0 : 0 ≤ K := Int.floor_nonneg.mpr hV
  have hB0 : 0 ≤ B := Int.floor_nonneg.mpr (by positivity)
  have hsub : T ⊆ Finset.Icc (-B) B ×ˢ Finset.Icc 1 K := by
    intro z hz
    obtain ⟨w055033, -, w830813⟩ := hT z hz
    simp only [w447486, Set.mem_ofPred_eq, Rat.cast_intCast, Rat.cast_one, Real.rpow_one] at w055033
    obtain ⟨w922698, hz2⟩ := w055033
    have hv1 : (1 : ℝ) < z.2 := by linarith
    have hbound := h z w922698 hz2
    have w677075 : (z.2 : ℝ) ^ 3 ≤ N / b := by
      rw [le_div_iff₀ hb]
      linarith
    have w012497 : (z.2 : ℝ) ≤ V := by
      have he : (z.2 : ℝ) = ((z.2 : ℝ) ^ 3) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        norm_num
      rw [he]
      exact Real.rpow_le_rpow (by positivity) w677075 (by norm_num)
    have hu : |(z.1 : ℝ)| ≤ (|a| + κ) * V := by
      calc |(z.1 : ℝ)| = |((z.1 : ℝ) - a * z.2) + a * z.2| := by ring_nf
        _ ≤ |(z.1 : ℝ) - a * z.2| + |a * z.2| := abs_add_le _ _
        _ ≤ κ * z.2 + |a| * z.2 := by rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < z.2)]; linarith
        _ = (|a| + κ) * z.2 := by ring
        _ ≤ (|a| + κ) * V := by gcongr
    rw [abs_le] at hu
    simp only [Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [neg_le, Int.le_floor]
      push_cast
      linarith
    · rw [Int.le_floor]
      linarith
    · exact_mod_cast hv1.le
    · rw [Int.le_floor]
      exact w012497
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc] at hcard
  have e1 : ((B + 1 - -B).toNat : ℝ) = 2 * (B : ℝ) + 1 := by
    rw [show B + 1 - -B = 2 * B + 1 by ring]
    have : ((2 * B + 1).toNat : ℤ) = 2 * B + 1 := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have e2 : ((K + 1 - 1).toNat : ℝ) = (K : ℝ) := by
    rw [show K + 1 - 1 = K by ring]
    have : (K.toNat : ℤ) = K := Int.toNat_of_nonneg hK0
    exact_mod_cast this
  have w559366 : (T.card : ℝ) ≤ (2 * (B : ℝ) + 1) * K := by
    rw [← e1, ← e2]
    exact_mod_cast hcard
  have w648258 : (B : ℝ) ≤ (|a| + κ) * V := Int.floor_le _
  have hKV : (K : ℝ) ≤ V := Int.floor_le _
  have w854993 : (K : ℝ) ≤ (K : ℝ) ^ 2 := by
    have : K ≤ K ^ 2 := by nlinarith
    exact_mod_cast this
  have w632791 : (0 : ℝ) ≤ B := by exact_mod_cast hB0
  have w463027 : (0 : ℝ) ≤ K := by exact_mod_cast hK0
  have hV2 : V ^ 2 = (1 / b) ^ (2 / 3 : ℝ) * N ^ (1 - 1 / 3 : ℝ) := by
    rw [w794312, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show N / b = 1 / b * N by ring, Real.mul_rpow (by positivity) (by positivity)]
    norm_num
  have hK2 : (K : ℝ) ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ w463027 hKV 2
  calc (T.card : ℝ) ≤ (2 * (B : ℝ) + 1) * K := w559366
    _ = 2 * (B : ℝ) * K + K := by ring
    _ ≤ 2 * ((|a| + κ) * V) * V + V ^ 2 := by gcongr; linarith
    _ = (2 * (|a| + κ) + 1) * V ^ 2 := by ring
    _ = (2 * (|a| + κ) + 1) * (1 / b) ^ (2 / 3 : ℝ) * N ^ (1 - 1 / 3 : ℝ) := by rw [hV2]; ring

theorem w470917 : w915954 := by
  intro hE f a hd _ hm
  obtain ⟨κ, c, b, hκ, hc, hb, h⟩ := w122970 hE hd hm
  exact ⟨κ, c, hκ, by linarith, w417394 hκ hc hb h⟩

end w439130.v648205.w519749
