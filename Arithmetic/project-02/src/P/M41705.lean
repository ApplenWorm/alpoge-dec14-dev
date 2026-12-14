import P.M66195

noncomputable section
namespace w439130.w845435
open NumberField Polynomial IntermediateField Module WithZero D

variable {K : Type} [Field K] [NumberField K]

variable (K) in
def w400037 (δ j : ℕ) : (𝓞 K)[X][X] :=
  ∑ p : Fin (2 * δ ^ 3 + 1) × Fin δ, monomial (p.2 : ℕ) (monomial (p.1 : ℕ) ((j : 𝓞 K) ^ ((p.2 : ℕ) + δ * p.1)))

private theorem w642358 (δ j i l : ℕ) :
    ((w400037 K δ j).coeff i).coeff l =
      if i < δ ∧ l < 2 * δ ^ 3 + 1 then (j : 𝓞 K) ^ (i + δ * l) else 0 := by
  simp only [w400037, finsetSum_coeff, coeff_monomial]
  simp only [apply_ite (fun q : (𝓞 K)[X] => q.coeff l), coeff_monomial, coeff_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨⟨l, h.2⟩, ⟨i, h.1⟩⟩ : Fin (2 * δ ^ 3 + 1) × Fin δ)]
    · simp
    · rintro ⟨a, b⟩ _ hab
      split_ifs with h1 h2
      · exact absurd (Prod.ext (Fin.ext h2) (Fin.ext h1)) hab
      · rfl
      · rfl
    · simp
  · refine Finset.sum_eq_zero fun p _ => ?_
    split_ifs with h1 h2
    · exact absurd ⟨h1 ▸ p.2.2, h2 ▸ p.1.2⟩ h
    · rfl
    · rfl

omit [NumberField K] in
theorem w537337 {L : Type} [Field L] (φ : K →+* L) (t y : L) (δ j : ℕ) :
    v080867 φ t y (w400037 K δ j) =
      ∑ p : Fin (2 * δ ^ 3 + 1) × Fin δ, (j : L) ^ ((p.2 : ℕ) + δ * p.1) * (t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ)) := by
  simp only [v080867, w400037, eval₂_finsetSum, eval₂_monomial, coe_eval₂RingHom]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [mul_assoc]

private theorem w782200 : house (((0 : 𝓞 K) : K)) = 0 := by
  simp [house]

theorem w981840 (δ j : ℕ) :
    v686540 (w400037 K δ j) (2 * δ ^ 3) (δ * (2 * δ ^ 3 + 1) * Real.log ((j : ℝ) + 1)) := by
  have w174466 : δ ≤ 2 * δ ^ 3 := (Nat.le_self_pow (by norm_num : 3 ≠ 0) δ).trans (by omega)
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_, fun i => ⟨?_, fun l => ?_⟩⟩
  · ext l
    rw [w642358]
    split_ifs with h
    · omega
    · simp
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_
    rw [w642358]
    split_ifs with h
    · omega
    · rfl
  · have w463900 : 0 ≤ Real.log ((j : ℝ) + 1) := Real.log_nonneg (by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)])
    rw [w642358]
    split_ifs with h
    · have hk : i + δ * l ≤ δ * (2 * δ ^ 3 + 1) := by nlinarith [h.1, h.2]
      have hj : house ((j : K)) = j := by
        have := house_intCast (K := K) (j : ℤ)
        rwa [Int.cast_natCast, Nat.abs_cast, Int.cast_natCast] at this
      push_cast
      rw [house_pow, hj]
      have h1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
      calc Real.log (max 1 ((j : ℝ) ^ (i + δ * l)))
          ≤ Real.log (((j : ℝ) + 1) ^ (δ * (2 * δ ^ 3 + 1))) := by
            refine Real.log_le_log (by positivity) (max_le (one_le_pow₀ h1) ?_)
            exact (pow_le_pow_left₀ (by positivity) (by linarith) _).trans (pow_le_pow_right₀ h1 hk)
        _ = δ * (2 * δ ^ 3 + 1) * Real.log ((j : ℝ) + 1) := by rw [Real.log_pow]; push_cast; ring
    · rw [w782200, max_eq_left zero_le_one, Real.log_one]
      positivity

private theorem w421340 (a b : ℝ) :
    Real.log (max 1 (a + b)) ≤ Real.log 2 + Real.log (max 1 a) + Real.log (max 1 b) := by
  have h1 : (1 : ℝ) ≤ max 1 a := le_max_left _ _
  have h2 : (1 : ℝ) ≤ max 1 b := le_max_left _ _
  rw [← Real.log_mul (by norm_num) (by positivity), ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le (by nlinarith) ?_)
  nlinarith [le_max_right 1 a, le_max_right 1 b]

private theorem w982929 (c : ℕ) : house ((c : K)) = c := by
  have := house_intCast (K := K) (c : ℤ)
  rwa [Int.cast_natCast, Nat.abs_cast, Int.cast_natCast] at this

theorem w744060 {A : (𝓞 K)[X][X]} {Δ : (𝓞 K)[X]} {δ : ℕ} {L Λ : ℝ} (c : ℕ) (hδ : 1 ≤ δ)
    (hA : v686540 A (14 * δ ^ 8) L) (hΔ : v686540 (C Δ) (2 * δ ^ 3) Λ) :
    v686540 (A + C (C (c : 𝓞 K)) * X * C Δ ^ (2 * δ ^ 5 + 1)) (14 * δ ^ 8)
      (L + (2 * δ ^ 5 + 1) * (Λ + Real.log (2 * δ ^ 3 + 1)) + Real.log ((c : ℝ) + 1) + Real.log 2) := by
  set n := 2 * δ ^ 5 + 1 with hn
  have hT : C (C (c : 𝓞 K)) * X * C Δ ^ n = C (C (c : 𝓞 K) * Δ ^ n) * X := by
    rw [C_mul, C_pow]; ring
  have hΛ : 0 ≤ Λ := (Real.log_nonneg (le_max_left _ _)).trans ((hΔ.2 0).2 0)
  have w779334 : Δ.natDegree ≤ 2 * δ ^ 3 := by simpa using (hΔ.2 0).1
  have w446747 : 1 ≤ δ ^ 8 := Nat.one_le_pow _ _ hδ
  have w795580 : (C (c : 𝓞 K) * Δ ^ n).natDegree ≤ 14 * δ ^ 8 := by
    refine (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans ?_)
    have h3 : δ ^ 3 ≤ δ ^ 8 := Nat.pow_le_pow_right hδ (by norm_num)
    calc n * Δ.natDegree ≤ (2 * δ ^ 5 + 1) * (2 * δ ^ 3) := Nat.mul_le_mul le_rfl w779334
      _ = 4 * δ ^ 8 + 2 * δ ^ 3 := by ring
      _ ≤ 14 * δ ^ 8 := by omega
  have hcoeff : ∀ i, (A + C (C (c : 𝓞 K)) * X * C Δ ^ n).coeff i =
      A.coeff i + if i = 1 then C (c : 𝓞 K) * Δ ^ n else 0 := fun i => by
    rw [hT, coeff_add, coeff_C_mul_X]
  have hsum : w154556 (C Δ) ≤ (2 * δ ^ 3 + 1) * Real.exp Λ := by
    rw [w030258]
    calc ∑ l ∈ Δ.support, house ((Δ.coeff l : 𝓞 K) : K)
        ≤ ∑ l ∈ Finset.range (2 * δ ^ 3 + 1), house ((Δ.coeff l : 𝓞 K) : K) :=
          Finset.sum_le_sum_of_subset_of_nonneg (supp_subset_range (Nat.lt_succ_of_le w779334))
            fun _ _ _ => house_nonneg _
      _ ≤ ∑ l ∈ Finset.range (2 * δ ^ 3 + 1), Real.exp Λ := Finset.sum_le_sum fun l _ => by
          have hl := (hΔ.2 0).2 l
          rw [coeff_C_zero, Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))] at hl
          exact (le_max_right _ _).trans hl
      _ = (2 * δ ^ 3 + 1) * Real.exp Λ := by simp
  have hM1 : (1 : ℝ) ≤ (2 * δ ^ 3 + 1) * Real.exp Λ :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (by positivity))
      (Real.one_le_exp hΛ)
  have w462571 : ∀ l, house (((Δ ^ n).coeff l : 𝓞 K) : K) ≤ ((2 * δ ^ 3 + 1) * Real.exp Λ) ^ n := fun l => by
    have h := w312155 (C (Δ ^ n)) 0 l
    rw [coeff_C_zero] at h
    refine h.trans ?_
    rw [C_pow]
    exact (w351759 _ _).trans
      (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) (max_le hM1 hsum) _)
  have w657298 : ∀ l, Real.log (max 1 (house (((C (c : 𝓞 K) * Δ ^ n).coeff l : 𝓞 K) : K))) ≤
      Real.log ((c : ℝ) + 1) + n * (Λ + Real.log (2 * δ ^ 3 + 1)) := fun l => by
    rw [coeff_C_mul]
    have hc : house (((c : 𝓞 K) * (Δ ^ n).coeff l : 𝓞 K) : K) ≤ c * ((2 * δ ^ 3 + 1) * Real.exp Λ) ^ n := by
      push_cast
      rw [house_nat_mul]
      exact mul_le_mul_of_nonneg_left (w462571 l) (Nat.cast_nonneg _)
    have w509288 : (1 : ℝ) ≤ ((2 * δ ^ 3 + 1) * Real.exp Λ) ^ n := one_le_pow₀ hM1
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    calc Real.log (max 1 (house (((c : 𝓞 K) * (Δ ^ n).coeff l : 𝓞 K) : K)))
        ≤ Real.log (((c : ℝ) + 1) * ((2 * δ ^ 3 + 1) * Real.exp Λ) ^ n) :=
          Real.log_le_log (by positivity) (max_le (by nlinarith) (hc.trans (by nlinarith)))
      _ = Real.log ((c : ℝ) + 1) + n * (Λ + Real.log (2 * δ ^ 3 + 1)) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
            Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
          ring
  refine ⟨natDegree_add_le_of_degree_le (hA.1.trans le_rfl) ?_, fun i => ⟨?_, fun l => ?_⟩⟩
  · rw [hT]
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, zero_add]
    exact natDegree_X_le.trans (by omega)
  · rw [hcoeff]
    refine natDegree_add_le_of_degree_le (hA.2 i).1 ?_
    split_ifs
    · exact w795580
    · simp
  · rw [hcoeff, coeff_add]
    have hL : 0 ≤ L := (Real.log_nonneg (le_max_left _ _)).trans ((hA.2 0).2 0)
    have ha := (hA.2 i).2 l
    push_cast
    refine (Real.log_le_log (by positivity) (max_le_max le_rfl (house_add_le _ _))).trans
      ((w421340 _ _).trans ?_)
    split_ifs
    · have hb := w657298 l
      rw [hn] at hb
      push_cast at hb ⊢
      linarith
    · rw [coeff_zero, w782200, max_eq_left zero_le_one, Real.log_one]
      have : 0 ≤ (2 * (δ : ℝ) ^ 5 + 1) * (Λ + Real.log (2 * δ ^ 3 + 1)) :=
        mul_nonneg (by positivity) (add_nonneg hΛ (Real.log_nonneg (le_add_of_nonneg_left (by positivity))))
      have : 0 ≤ Real.log ((c : ℝ) + 1) := Real.log_nonneg (by linarith [(c.cast_nonneg : (0 : ℝ) ≤ c)])
      linarith

theorem w727354 {δ j c : ℕ} {Λ : ℝ} (hδ : 1 ≤ δ) (hΛ : 0 ≤ Λ)
    (hj : j ≤ 2 * δ ^ 4 * (δ * (2 * δ ^ 3 + 1))) (hc : c ≤ δ ^ 2 + 2 * δ ^ 4) :
    δ * (2 * δ ^ 3 + 1) * Real.log ((j : ℝ) + 1) + (δ + 2) ^ 10 * (Λ + 1) +
      (2 * δ ^ 5 + 1) * (Λ + Real.log (2 * δ ^ 3 + 1)) + Real.log ((c : ℝ) + 1) + Real.log 2 ≤
      (δ + 2) ^ 12 * (Λ + 1) := by
  have hd : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  set d : ℝ := (δ : ℝ) with w223204
  have hj' : (j : ℝ) ≤ 2 * d ^ 4 * (d * (2 * d ^ 3 + 1)) := by rw [w223204]; exact_mod_cast hj
  have hc' : (c : ℝ) ≤ d ^ 2 + 2 * d ^ 4 := by rw [w223204]; exact_mod_cast hc
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have p2 : 1 ≤ d ^ 2 := one_le_pow₀ hd
  have w042049 : d ^ 2 ≤ d ^ 3 := pow_le_pow_right₀ hd (by norm_num)
  have w182631 : d ^ 3 ≤ d ^ 4 := pow_le_pow_right₀ hd (by norm_num)
  have w682313 : d ^ 4 ≤ d ^ 5 := pow_le_pow_right₀ hd (by norm_num)
  have w849435 : d ^ 5 ≤ d ^ 8 := pow_le_pow_right₀ hd (by norm_num)
  have w190820 : Real.log ((j : ℝ) + 1) ≤ 8 * d := by
    have h7 : (j : ℝ) + 1 ≤ 7 * d ^ 8 := by nlinarith
    calc Real.log ((j : ℝ) + 1) ≤ Real.log (7 * d ^ 8) := Real.log_le_log (by positivity) h7
      _ = Real.log 7 + 8 * Real.log d := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
      _ ≤ (7 - 1) + 8 * (d - 1) := by
          gcongr
          · exact Real.log_le_sub_one_of_pos (by norm_num)
          · exact Real.log_le_sub_one_of_pos (by positivity)
      _ ≤ 8 * d := by linarith
  have w317100 : Real.log (2 * d ^ 3 + 1) ≤ 2 * d ^ 3 := by
    have := Real.log_le_sub_one_of_pos (x := 2 * d ^ 3 + 1) (by positivity); linarith
  have w846386 : Real.log ((c : ℝ) + 1) ≤ d ^ 2 + 2 * d ^ 4 := by
    have := Real.log_le_sub_one_of_pos (x := (c : ℝ) + 1) (by positivity); linarith
  have w203211 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num); linarith
  have w505974 : 0 ≤ Real.log ((j : ℝ) + 1) := Real.log_nonneg (by linarith)
  set μ := Λ + 1 with hμ
  have hμ1 : 1 ≤ μ := by linarith
  have t1 : d * (2 * d ^ 3 + 1) * Real.log ((j : ℝ) + 1) ≤ 24 * d ^ 8 * μ := by
    calc d * (2 * d ^ 3 + 1) * Real.log ((j : ℝ) + 1) ≤ d * (2 * d ^ 3 + 1) * (8 * d) := by gcongr
      _ = 16 * d ^ 5 + 8 * d ^ 2 := by ring
      _ ≤ 24 * d ^ 8 := by nlinarith
      _ ≤ 24 * d ^ 8 * μ := by nlinarith
  have w823203 : (2 * d ^ 5 + 1) * (Λ + Real.log (2 * d ^ 3 + 1)) ≤ 9 * d ^ 8 * μ := by
    have h : Λ + Real.log (2 * d ^ 3 + 1) ≤ 3 * d ^ 3 * μ := by nlinarith
    calc (2 * d ^ 5 + 1) * (Λ + Real.log (2 * d ^ 3 + 1)) ≤ (3 * d ^ 5) * (3 * d ^ 3 * μ) := by
          gcongr
          · have := Real.log_nonneg (x := 2 * d ^ 3 + 1) (by nlinarith); linarith
          · nlinarith
      _ = 9 * d ^ 8 * μ := by ring
  have w748634 : Real.log ((c : ℝ) + 1) + Real.log 2 ≤ 4 * d ^ 8 * μ := by nlinarith
  have w137697 : 37 * d ^ 8 ≤ (d + 2) ^ 12 - (d + 2) ^ 10 := by
    set e := d + 2 with he
    have w166399 : 3 ≤ e := by linarith
    have hde : d ^ 8 ≤ e ^ 8 := pow_le_pow_left₀ (by linarith) (by linarith) _
    have w669172 : 0 ≤ e ^ 8 := by positivity
    have w552430 : 72 ≤ e ^ 4 - e ^ 2 := by nlinarith
    have : (d + 2) ^ 12 - (d + 2) ^ 10 = e ^ 8 * (e ^ 4 - e ^ 2) := by rw [he]; ring
    rw [this]
    nlinarith
  have hμ0 : 0 ≤ μ := by linarith
  nlinarith [mul_le_mul_of_nonneg_right w137697 hμ0]

end w439130.w845435
