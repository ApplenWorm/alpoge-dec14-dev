module
public import P.M64160
public import P.M90936
public import P.M44072
public import P.M34798
public import P.M26826
public import P.M39317

@[expose] public section

noncomputable section
namespace w387988.w898504.w363232
open Finset Real NumberField IsDedekindDomain Module w351061
open scoped Pointwise Classical

private theorem w404578 {y : WithZero (Multiplicative ℤ)} (hy : 0 < WithZero.log y) : 1 < y := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
  rw [← WithZero.exp_log hy0]
  exact WithZero.one_lt_exp_iff.mpr hy

private theorem w449123 {K : Type} [Field K] [NumberField K] (x : K) :
    {q : HeightOneSpectrum (𝓞 K) | v121985 q x ≠ 0}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 K) x).union
    (HeightOneSpectrum.Support.finite (𝓞 K) x⁻¹)).subset fun q hq => ?_
  simp only [Set.mem_ofPred_eq, v121985] at hq
  rcases lt_or_gt_of_ne hq with h | h
  · left
    exact w404578 (by omega)
  · right
    show 1 < q.valuation K x⁻¹
    apply w404578
    rw [map_inv₀, WithZero.log_inv]
    omega

private theorem w594957 {K : Type} [Field K] [NumberField K] {κ κ' K₁ K₁' : ℝ} {R₀ : ℕ} (hκ : κ' ≤ κ)
    (hK : K₁ ≤ K₁') (hT : v581810 K κ K₁ R₀) : v581810 K κ' K₁' R₀ := by
  obtain ⟨T, wt, S, Δ, m, w713276, hwt, hsum, w005232, w619423, hS⟩ := hT
  refine ⟨T, wt, S, Δ, m, w713276, hwt, hsum, w005232, w619423, fun q hq => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hS q hq
  exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _)), hκ.trans h3⟩

private theorem w257056 {a b c : ℕ} (h : a + b ≤ c) : 2 ^ a * b ≤ 2 ^ c :=
  (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) h)

theorem w294408 : w620573 := by
  intro w224337 w946033 w506348 w223331 w724856 n u R₀ hu hR₀ K _ _ w795580 A B C N hA hB hC w671926 w819175 hAN hBN w226095 hN
    hAB hAC
  obtain ⟨s, hs⟩ : ∃ s, s = 70 * (n + 1) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 2 ^ (16000 * s ^ 2) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (n + 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨X, w836095⟩ : ∃ X, X = 3 * 10 ^ 8 * (n + 1) ^ 2 := ⟨_, rfl⟩
  rw [← w836095] at hu
  have hX : X = 300000000 * m := by rw [w836095, hm]; norm_num
  have hnm : n + 1 ≤ m := hm ▸ Nat.le_self_pow (by norm_num) _
  have w344415 : s ^ 2 = 4900 * m := by rw [hs, hm]; ring
  have w512847 : 2 ^ 2 ^ X ≤ u := Nat.lt_two_pow_self.le.trans hu
  have hY : 2 ^ X ≤ u := Nat.lt_two_pow_self.le.trans w512847
  have w203289 : 2000000000000 * m ≤ u :=
    (Nat.mul_le_mul_right m (by norm_num : 2000000000000 ≤ 2 ^ 41)).trans ((w257056 (by omega)).trans hY)
  have w392273 : 2 ^ (50 * s) * (120 * (n + 1)) ≤ u := (w257056 (by omega)).trans hY
  have w588374 : t ≤ u := by
    rw [ht]; exact (Nat.pow_le_pow_right (by norm_num) (by rw [w344415]; omega)).trans hY
  have w896231 : 2 ^ 2 ^ (200 * t ^ 3) ≤ u := by
    have h1 : 200 * t ^ 3 ≤ 2 ^ X := by
      rw [ht, ← pow_mul]
      calc 200 * 2 ^ (16000 * s ^ 2 * 3) ≤ 2 ^ 8 * 2 ^ (16000 * s ^ 2 * 3) := Nat.mul_le_mul_right _ (by norm_num)
        _ = 2 ^ (8 + 16000 * s ^ 2 * 3) := by rw [pow_add]
        _ ≤ 2 ^ X := Nat.pow_le_pow_right (by norm_num) (by rw [w344415]; omega)
    exact (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h1)).trans hu
  have hst : s ≤ t := Nat.lt_two_pow_self.le.trans (ht ▸ Nat.pow_le_pow_right (by norm_num) (by rw [w344415]; omega))
  have w918542 : 2 ^ (50 * s) ≤ t := ht ▸ Nat.pow_le_pow_right (by norm_num) (by rw [w344415]; omega)
  set η : ℝ := 1 / ((n : ℝ) + 1) with hη
  have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have w458178 : 0 < η := by positivity
  have w387727 : η ≤ 1 := by rw [hη, div_le_one (by positivity)]; linarith
  have w048101 : (s : ℝ) = 70 * ((n : ℝ) + 1) := by rw [hs]; push_cast; ring
  have hs0 : (0 : ℝ) < s := by rw [w048101]; positivity
  have w733085 : (t : ℝ) = 2 ^ (16000 * s ^ 2) := by rw [ht]; push_cast; ring
  have hε0 : 0 < η / 70 := by positivity
  have w316566 : η / 70 ≤ 1 := by linarith
  have w335074 : 1 ≤ η / 70 * s := le_of_eq (by rw [w048101, hη]; field_simp)
  have w887682 : 1 ≤ η * s := by
    have : η * s = 70 := by rw [w048101, hη]; field_simp
    linarith
  have w336326 : (0 : ℝ) < 1 / 2 ^ (50 * s) := by positivity
  have w690720 : (1 : ℝ) / 2 ^ (50 * s) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (le_self_pow₀ (by norm_num) (by omega))
  have w846707 : (0 : ℝ) < t := by rw [w733085]; positivity
  have w003393 : 1 ≤ η / 70 * t := by
    have : η / 70 * t = t / s := by rw [w048101, hη]; field_simp
    rw [this, le_div_iff₀ hs0, one_mul]; exact_mod_cast hst
  have w411376 : 1 ≤ 1 / 2 ^ (50 * s) * (t : ℝ) := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity), one_mul]; exact_mod_cast w918542
  have w692330 : w652399 (η / 70) (1 / 2 ^ (50 * s)) := w224337 s (η / 70) w316566 w335074
  have w995013 : w948506 (η / 70) (1 / (t : ℝ)) t := by rw [w733085]; exact w946033 s (η / 70) w316566 w335074
  have hU : (1 : ℝ) ≤ u := by exact_mod_cast (Nat.one_le_two_pow.trans hY)
  have w984532 : 2 ^ (u + 2) ^ 3 ≤ N := (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)).trans hN
  have w285842 : (10 * R₀) ^ (10 * (n + 1)) ≤ N := (Nat.le_mul_of_pos_left _ (by positivity)).trans hN
  have w826553 : ((u : ℝ) + 2) ^ 3 * Real.log 2 ≤ Real.log N := by
    have h := Real.log_le_log (by positivity) (show (2 : ℝ) ^ ((u + 2) ^ 3) ≤ N by exact_mod_cast w984532)
    rw [Real.log_pow] at h; push_cast at h; exact h
  have w837082 : 10 * ((n : ℝ) + 1) * Real.log (10 * R₀) ≤ Real.log N := by
    have h := Real.log_le_log (by positivity)
      (show (10 * (R₀ : ℝ)) ^ (10 * (n + 1)) ≤ N by exact_mod_cast w285842)
    rw [Real.log_pow] at h; push_cast at h; exact h
  have w203211 := Real.log_two_gt_d9
  have w737597 : (0 : ℝ) ≤ ((u : ℝ) + 2) ^ 3 := by positivity
  have w117673 : ((u : ℝ) + 2) ^ 3 / 2 ≤ Real.log N := by
    have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) / 2 ≤ Real.log 2) w737597
    linarith
  have w977939 : (u : ℝ) / 2 ≤ Real.log N := by
    have h1 : (u : ℝ) + 2 ≤ ((u : ℝ) + 2) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hd : (finrank ℚ K : ℝ) ≤ u := by exact_mod_cast w795580
  have w579870 : (0 : ℝ) ≤ finrank ℚ K := Nat.cast_nonneg _
  have w835975 : 0 ≤ Real.log (2 * (finrank ℚ K : ℝ) + 2) := Real.log_nonneg (by linarith)
  have w714531 : Real.log (2 * (finrank ℚ K : ℝ) + 2) ≤ 2 * u + 1 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * (finrank ℚ K : ℝ) + 2); linarith
  have w733387 : 2000000000000 * ((n : ℝ) + 1) ^ 2 ≤ u := by
    have : ((2000000000000 * m : ℕ) : ℝ) ≤ u := by exact_mod_cast w203289
    rw [hm] at this; push_cast at this; exact this
  have w237745 : 10 ^ 8 * (s : ℝ) ^ 2 * (finrank ℚ K + 1) * Real.log (2 * finrank ℚ K + 2) ≤ Real.log N := by
    have hq : ((u : ℝ) + 1) * (2 * u + 1) ≤ 2 * ((u : ℝ) + 2) ^ 2 := by nlinarith
    have hM : 490000000000 * ((n : ℝ) + 1) ^ 2 ≤ ((u : ℝ) + 2) / 4 := by linarith
    calc 10 ^ 8 * (s : ℝ) ^ 2 * (finrank ℚ K + 1) * Real.log (2 * finrank ℚ K + 2)
        ≤ 10 ^ 8 * (s : ℝ) ^ 2 * ((u : ℝ) + 1) * (2 * u + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) w714531 w835975 (by positivity)
      _ = 490000000000 * ((n : ℝ) + 1) ^ 2 * (((u : ℝ) + 1) * (2 * u + 1)) := by rw [w048101]; ring
      _ ≤ ((u : ℝ) + 2) / 4 * (2 * ((u : ℝ) + 2) ^ 2) := mul_le_mul hM hq (by positivity) (by positivity)
      _ = ((u : ℝ) + 2) ^ 3 / 2 := by ring
      _ ≤ Real.log N := w117673
  have hstart := w506348 s η w387727 w887682 K A B C N hA hB hC w671926 w819175 hAN hBN w226095 w237745 hAB
  have hR : Real.log (10 * R₀) ≤ η * Real.log N / 10 := by
    rw [hη, one_div_mul_eq_div, div_div, le_div_iff₀ (by positivity)]; linarith
  have w215666 : 60 / (1 / 2 ^ (50 * s) * η) ≤ Real.log N := by
    have w175990 : (2 : ℝ) ^ (50 * s) * (120 * ((n : ℝ) + 1)) ≤ u := by exact_mod_cast w392273
    have : 60 / (1 / (2 : ℝ) ^ (50 * s) * η) = (2 : ℝ) ^ (50 * s) * (120 * ((n : ℝ) + 1)) / 2 := by
      rw [hη]; field_simp; ring
    rw [this]; linarith
  obtain ⟨p, hp0, hp⟩ := Ring.not_isField_iff_exists_prime.mp (RingOfIntegers.not_isField K)
  let P : Finset (HeightOneSpectrum (𝓞 K)) :=
    insert ⟨p, hp, hp0⟩ ((A ∪ C).biUnion fun x => (w449123 x).toFinset)
  have hP : P.Nonempty := insert_nonempty _ _
  have w239323 : ∀ q ∉ P, ∀ x ∈ A ∪ C, v121985 q x = 0 := by
    intro q hq x hx
    by_contra h
    exact hq (mem_insert_of_mem (mem_biUnion.mpr ⟨x, hx, (Set.Finite.mem_toFinset _).mpr h⟩))
  obtain ⟨σ, w415234, hσ⟩ := w231628 w112242 w097710 v655071 η (1 / 2 ^ (50 * s)) R₀ K P A B C N (v447657 K)
    w458178 w387727 w336326 w690720 hR₀ hA hB hC w671926 w819175 hAN hBN w226095 hP w239323 hR w215666 hstart hAB hAC
  have w592256 := w016657 (η / 70) (1 / 2 ^ (50 * s)) (1 / t) t (1 / 2 ^ 2 ^ (200 * t ^ 3)) R₀ K P A B C σ w336326 w690720 hR₀
    hB hC w671926 w819175 w239323 w415234 hσ fun q hq => by
      obtain ⟨Δ, m', hΔ⟩ := w223331 (η / 70) (1 / 2 ^ (50 * s)) (1 / t) t hε0 w316566 (by positivity) w846707 w995013 R₀ K P
        A B C σ hB hC w671926 w819175 hσ q hq
      exact ⟨Δ, m', hΔ, w724856 t (η / 70) (1 / 2 ^ (50 * s)) w003393 w411376 w692330 R₀ K P A B C σ hB hC w819175 hσ q hq Δ m' hΔ⟩
  refine w594957 ?_ (by exact_mod_cast w588374) w592256
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast w896231)

end w387988.w898504.w363232
