module
public import P.M88718

@[expose] public section

open Polynomial

namespace w439130.v648205.w626428

namespace w984829

theorem w443340 {θ : ℝ} {e : ℕ} (hθ : Irrational θ) (w795580 : (minpoly ℚ θ).natDegree = e + 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ p q : ℤ, 0 < q → c ≤ (q : ℝ) ^ e * |q * θ - p| := by
  set f : ℤ[X] := IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ θ) with hf
  have hm0 : minpoly ℚ θ ≠ 0 := by
    intro h
    rw [h] at w795580
    simp at w795580
  have w085608 : f ≠ 0 := by
    rwa [hf, Ne, IsFractionRing.integerNormalization_eq_zero_iff]
  have fa : eval θ (map (algebraMap ℤ ℝ) f) = 0 := by
    rw [eval_map, ← aeval_def]
    exact IsLocalization.integerNormalization_aeval_eq_zero _ _ (minpoly.aeval ℚ θ)
  have w008867 : f.natDegree ≤ e + 1 := by
    rw [← w795580]
    exact le_natDegree_of_mem_supp _
      (IsLocalization.integerNormalization_support _ _ (natDegree_mem_support_of_nonzero w085608))
  obtain ⟨A, hA, h⟩ := Liouville.exists_pos_real_of_irrational_root hθ w085608 fa
  refine ⟨A⁻¹, inv_pos.2 hA, fun p q hq => ?_⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, q = b + 1 := ⟨q.toNat - 1, by omega⟩
  have hb := h p b
  have hcast : ((b + 1 : ℤ) : ℝ) = (b : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  have hpos : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have h1 : ((b : ℝ) + 1) ^ f.natDegree ≤ ((b : ℝ) + 1) ^ (e + 1) :=
    pow_le_pow_right₀ (by linarith) w008867
  have h2 : ((b : ℝ) + 1) * (θ - p / (b + 1)) = ((b : ℝ) + 1) * θ - p := by
    field_simp
  have h3 : |((b : ℝ) + 1) * θ - p| = ((b : ℝ) + 1) * |θ - p / (b + 1)| := by
    rw [← h2, abs_mul, abs_of_pos hpos]
  have h4 : 1 ≤ ((b : ℝ) + 1) ^ (e + 1) * |θ - p / (b + 1)| * A := by
    calc (1 : ℝ) ≤ ((b : ℝ) + 1) ^ f.natDegree * (|θ - p / (b + 1)| * A) := hb
      _ ≤ ((b : ℝ) + 1) ^ (e + 1) * (|θ - p / (b + 1)| * A) := by gcongr
      _ = _ := by ring
  rw [h3]
  calc A⁻¹ = A⁻¹ * 1 := by ring
    _ ≤ A⁻¹ * (((b : ℝ) + 1) ^ (e + 1) * |θ - p / (b + 1)| * A) := by gcongr
    _ = ((b : ℝ) + 1) ^ e * (((b : ℝ) + 1) * |θ - p / (b + 1)|) := by
      field_simp
      ring

theorem v009028 {θ : ℝ} {e : ℕ} (hθ : Irrational θ) (w795580 : (minpoly ℚ θ).natDegree = e + 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ p q : ℤ, q ≠ 0 → c ≤ |(q : ℝ)| ^ e * |q * θ - p| := by
  obtain ⟨c, hc, h⟩ := w443340 hθ w795580
  refine ⟨c, hc, fun p q hq => ?_⟩
  rcases lt_or_gt_of_ne hq with hq | hq
  · have := h (-p) (-q) (by omega)
    have e1 : |((-q : ℤ) : ℝ) * θ - ((-p : ℤ) : ℝ)| = |(q : ℝ) * θ - p| := by
      push_cast
      rw [← abs_neg]
      ring_nf
    have e2 : ((-q : ℤ) : ℝ) = |(q : ℝ)| := by
      push_cast
      rw [abs_of_neg (by exact_mod_cast hq)]
    rwa [e1, e2] at this
  · have := h p q hq
    rwa [abs_of_pos (by exact_mod_cast hq : (0 : ℝ) < q)]

theorem w935362 {θ : ℝ} {e : ℕ} (hθ : Irrational θ) (w795580 : (minpoly ℚ θ).natDegree = e + 1) :
    e ≠ 0 := by
  rintro rfl
  obtain ⟨r, hr⟩ := minpoly.natDegree_eq_one_iff.1 w795580
  exact hθ ⟨r, by simpa using hr⟩

theorem w405988 {ι : Type*} (T : Finset ι) (g : ι → ℝ) (a L δ : ℝ) (hδ : 0 < δ)
    (hL : 0 ≤ L) (hg : ∀ i ∈ T, a ≤ g i ∧ g i ≤ a + L)
    (hsep : ∀ i ∈ T, ∀ j ∈ T, |g i - g j| < δ → i = j) : (T.card : ℝ) ≤ L / δ + 1 := by
  have hmaps : ∀ i ∈ T, ⌊(g i - a) / δ⌋ ∈ Finset.Icc (0 : ℤ) ⌊L / δ⌋ := by
    intro i hi
    obtain ⟨h1, h2⟩ := hg i hi
    rw [Finset.mem_Icc]
    exact ⟨Int.floor_nonneg.2 (div_nonneg (by linarith) hδ.le),
      Int.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hδ.le)⟩
  have hinj : Set.InjOn (fun i => ⌊(g i - a) / δ⌋) T := by
    intro i hi j hj hij
    apply hsep i hi j hj
    have := Int.abs_sub_lt_one_of_floor_eq_floor hij
    rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ] at this
    simpa using this
  have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Int.card_Icc, sub_zero] at hcard
  have h0 : 0 ≤ ⌊L / δ⌋ := Int.floor_nonneg.2 (div_nonneg hL hδ.le)
  have hcast : (((⌊L / δ⌋ + 1).toNat : ℕ) : ℝ) = (⌊L / δ⌋ : ℝ) + 1 := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast
    ring
  calc (T.card : ℝ) ≤ (((⌊L / δ⌋ + 1).toNat : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ L / δ + 1 := by rw [hcast]; linarith [Int.floor_le (L / δ)]

theorem w819398 (S : Finset ℤ) (a L : ℝ) (hL : 0 ≤ L)
    (hS : ∀ n ∈ S, a ≤ (n : ℝ) ∧ (n : ℝ) ≤ a + L) : (S.card : ℝ) ≤ L + 1 := by
  have := w405988 S (fun n => (n : ℝ)) a L 1 one_pos hL hS (by
    intro n _ m _ h
    have h' : |n - m| < (1 : ℤ) := by exact_mod_cast h
    have := Int.abs_lt_one_iff.1 h'
    omega)
  simpa using this

theorem w658299 (θ s t w l : ℝ) (T : Finset (ℤ × ℤ)) (hw : 0 ≤ w) (hl : 0 ≤ l)
    (hT : ∀ z ∈ T, |(z.1 : ℝ) - θ * z.2 - s| ≤ w ∧ |(z.2 : ℝ) - t| ≤ l) :
    (T.card : ℝ) ≤ (2 * w + 1) * (2 * l + 1) := by
  classical
  have w423081 : ∀ y ∈ T.image Prod.snd, ((T.filter fun z => z.2 = y).card : ℝ) ≤ 2 * w + 1 := by
    intro y _
    refine le_of_le_of_eq (w405988 (T.filter fun z => z.2 = y) (fun z : ℤ × ℤ => (z.1 : ℝ))
      (θ * y + s - w) (2 * w) 1 one_pos (by linarith) ?_ ?_) (by rw [div_one])
    · intro z hz
      rw [Finset.mem_filter] at hz
      obtain ⟨h1, -⟩ := hT z hz.1
      rw [← hz.2]
      constructor <;> linarith [(abs_le.1 h1).1, (abs_le.1 h1).2]
    · intro z hz z' hz' h
      rw [Finset.mem_filter] at hz hz'
      have h' : |z.1 - z'.1| < (1 : ℤ) := by exact_mod_cast h
      have := Int.abs_lt_one_iff.1 h'
      exact Prod.ext (by omega) (hz.2.trans hz'.2.symm)
  have w102701 : ((T.image Prod.snd).card : ℝ) ≤ 2 * l + 1 := by
    apply w819398 _ (t - l) (2 * l) (by linarith)
    intro n hn
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hn
    obtain ⟨-, h2⟩ := hT z hz
    constructor <;> linarith [(abs_le.1 h2).1, (abs_le.1 h2).2]
  rw [Finset.card_eq_sum_card_image Prod.snd T]
  push_cast
  calc ∑ y ∈ T.image Prod.snd, ((T.filter fun z => z.2 = y).card : ℝ)
      ≤ ∑ _y ∈ T.image Prod.snd, (2 * w + 1) := Finset.sum_le_sum w423081
    _ = ((T.image Prod.snd).card : ℝ) * (2 * w + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * l + 1) * (2 * w + 1) := by gcongr
    _ = _ := by ring

end w984829

open w984829 in
theorem w088000 : v774914 := by
  intro θ e hθ w795580
  obtain ⟨c, hc, w753540⟩ := v009028 hθ w795580
  have he := w935362 hθ w795580
  set K : ℝ := (2 / c) ^ (1 / e : ℝ) with hK
  have hK0 : 0 ≤ K := Real.rpow_nonneg (by positivity) _
  refine ⟨12 + 2 * K, fun s t w l T hw hl hT => ?_⟩
  have hW : 0 ≤ w ^ (1 / e : ℝ) := Real.rpow_nonneg hw _
  have w815067 : 0 ≤ (12 + 2 * K) * (l * w) := by positivity
  have w993194 : 0 ≤ l * w ^ (1 / e : ℝ) := mul_nonneg (by linarith) hW
  have w354342 : (12 + 2 * K) * (1 + l * (w + w ^ (1 / e : ℝ))) =
      (12 + 2 * K) + (12 + 2 * K) * (l * w) + (12 + 2 * K) * (l * w ^ (1 / e : ℝ)) := by ring
  rcases lt_or_ge (2 * w) 1 with hw1 | hw1
  · rcases hw.eq_or_lt with hw0 | hw0
    · subst hw0
      have key : ∀ z ∈ T, ∀ z' ∈ T, z = z' := by
        intro z hz z' hz'
        have e1 := abs_nonpos_iff.1 (hT z hz).1
        have e2 := abs_nonpos_iff.1 (hT z' hz').1
        by_cases hq : z.2 = z'.2
        · have : (z.1 : ℝ) = z'.1 := by rw [hq] at e1; linarith
          exact Prod.ext (by exact_mod_cast this) hq
        · exfalso
          have hq' : ((z.2 : ℝ) - z'.2) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hq)
          apply hθ
          refine ⟨((z.1 - z'.1 : ℤ) : ℚ) / ((z.2 - z'.2 : ℤ) : ℚ), ?_⟩
          push_cast
          rw [div_eq_iff hq']
          linear_combination e1 - e2
      have h1 : (T.card : ℝ) ≤ 1 := by exact_mod_cast Finset.card_le_one.2 key
      have h2 : 0 ≤ (12 + 2 * K) * (l * (0:ℝ) ^ (1 / e : ℝ)) := by positivity
      rw [w354342]
      nlinarith
    · set δ : ℝ := (c / (2 * w)) ^ (1 / e : ℝ) with hδ
      have w522544 : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
      have w849748 : δ ^ e = c / (2 * w) := by
        rw [hδ, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          one_div_mul_cancel (by exact_mod_cast he), Real.rpow_one]
      have hinv : δ⁻¹ = K * w ^ (1 / e : ℝ) := by
        rw [hδ, ← Real.inv_rpow (by positivity), inv_div, hK, ← Real.mul_rpow (by positivity) hw]
        congr 1
        field_simp
      have hcard := w405988 T (fun z => (z.2 : ℝ)) (t - l) (2 * l) δ w522544 (by linarith) ?_ ?_
      · rw [div_eq_mul_inv, hinv] at hcard
        rw [w354342]
        nlinarith
      · intro z hz
        obtain ⟨-, h2⟩ := hT z hz
        constructor <;> linarith [(abs_le.1 h2).1, (abs_le.1 h2).2]
      · intro z hz z' hz' hlt
        obtain ⟨h1, -⟩ := hT z hz
        obtain ⟨w860464, -⟩ := hT z' hz'
        have hh : |((z.2 - z'.2 : ℤ) : ℝ) * θ - ((z.1 - z'.1 : ℤ) : ℝ)| ≤ 2 * w := by
          have : ((z.2 - z'.2 : ℤ) : ℝ) * θ - ((z.1 - z'.1 : ℤ) : ℝ) =
              -(((z.1 : ℝ) - θ * z.2 - s) - ((z'.1 : ℝ) - θ * z'.2 - s)) := by push_cast; ring
          rw [this, abs_neg]
          calc _ ≤ |(z.1 : ℝ) - θ * z.2 - s| + |(z'.1 : ℝ) - θ * z'.2 - s| := abs_sub _ _
            _ ≤ 2 * w := by linarith
        by_cases hq : z.2 - z'.2 = 0
        · rw [hq, Int.cast_zero, zero_mul, zero_sub, abs_neg] at hh
          have h3 : |((z.1 - z'.1 : ℤ) : ℝ)| < 1 := by linarith
          have h' : |z.1 - z'.1| < (1 : ℤ) := by exact_mod_cast h3
          have := Int.abs_lt_one_iff.1 h'
          exact Prod.ext (by omega) (by omega)
        · have hL := w753540 (z.1 - z'.1) (z.2 - z'.2) hq
          have hlt' : |((z.2 - z'.2 : ℤ) : ℝ)| < δ := by push_cast; simpa using hlt
          have w462571 : |((z.2 - z'.2 : ℤ) : ℝ)| ^ e < δ ^ e :=
            pow_lt_pow_left₀ hlt' (abs_nonneg _) he
          have : |((z.2 - z'.2 : ℤ) : ℝ)| ^ e *
              |((z.2 - z'.2 : ℤ) : ℝ) * θ - ((z.1 - z'.1 : ℤ) : ℝ)| < c := by
            calc _ ≤ |((z.2 - z'.2 : ℤ) : ℝ)| ^ e * (2 * w) := by gcongr
              _ < δ ^ e * (2 * w) := by gcongr
              _ = c := by rw [w849748]; field_simp
          linarith
  · have w046396 := w658299 θ s t w l T hw (by linarith) hT
    have h4 : (2 * w + 1) * (2 * l + 1) ≤ (4 * w) * (3 * l) := by
      gcongr <;> linarith
    have h5 : 12 * (l * w) ≤ (12 + 2 * K) * (l * w) := by
      have : 0 ≤ l * w := by positivity
      nlinarith
    rw [w354342]
    nlinarith

end w439130.v648205.w626428
