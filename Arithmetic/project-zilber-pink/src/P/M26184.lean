import Mathlib
import P.M33870
import P.M20871
import P.M58045
import P.M85065
import P.M13335

namespace v648205

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace v481545

noncomputable def w919021 (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℝ :=
  ({v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal = n}.ncard : ℝ)

variable {K : Type} [Field K] [NumberField K]

private lemma w411799 (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  obtain ⟨p, f, hp, hf, h⟩ := w732175 v
  rw [h]
  exact hp.two_le.trans (Nat.le_self_pow hf.ne' p)

private noncomputable def w264059 (n : ℕ) (v : HeightOneSpectrum (𝓞 K)) : ℝ :=
  ∑ k ∈ Finset.Ioc 1 n,
    if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0

private lemma w515545 (n : ℕ) (v : HeightOneSpectrum (𝓞 K)) : 0 ≤ w264059 n v := by
  unfold w264059
  refine Finset.sum_nonneg fun k _ => ?_
  split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

private lemma w079009 (n : ℕ) (hn : 1 ≤ n) (v : HeightOneSpectrum (𝓞 K)) :
    (∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0) =
      (if Ideal.absNorm v.asIdeal = n then Real.log n else 0) + w264059 n v := by
  rw [Finset.Icc_eq_cons_Ioc hn, Finset.sum_cons, pow_one]
  unfold w264059
  congr 1
  split_ifs with h
  · rw [h]
  · rfl

private lemma w495641 (n : ℕ) :
    w253713 K n = ∑ v ∈ (w919143 (K := K) n).toFinset,
      ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0 := by
  unfold w253713
  apply finsum_eq_sum_of_support_subset
  intro v w573381
  rw [Function.mem_support] at w573381
  obtain ⟨k, hk, w713276⟩ := Finset.exists_ne_zero_of_sum_ne_zero w573381
  rw [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
  split_ifs at w713276 with h
  · rw [Finset.mem_Icc] at hk
    calc Ideal.absNorm v.asIdeal ≤ Ideal.absNorm v.asIdeal ^ k :=
          Nat.le_self_pow (by omega) _
      _ = n := h
  · exact absurd rfl w713276

private lemma w924476 (n : ℕ) (B : ℕ) (hB : n ≤ B) :
    w919021 K n = (((w919143 (K := K) B).toFinset.filter
      (fun v => Ideal.absNorm v.asIdeal = n)).card : ℝ) := by
  unfold w919021
  rw [← Set.ncard_coe_finset]
  congr 2
  ext v
  simp only [Set.mem_ofPred_eq, Finset.coe_filter, Set.Finite.mem_toFinset]
  constructor
  · intro h
    exact ⟨h ▸ hB, h⟩
  · intro h
    exact h.2

private lemma w818854 (n : ℕ) :
    w253713 K n = w919021 K n * Real.log n +
      ∑ v ∈ (w919143 (K := K) n).toFinset, w264059 n v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold w253713 w264059
    simp
  rw [w495641, Finset.sum_congr rfl (fun v _ => w079009 n hn v),
    Finset.sum_add_distrib, w924476 n n le_rfl]
  congr 1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

theorem w325592 : w919021 K 0 = 0 ∧ w919021 K 1 = 0 := by
  have key : ∀ n : ℕ, n < 2 → w919021 K n = 0 := by
    intro n hn
    unfold w919021
    have : {v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal = n} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      have := w411799 v
      omega
    rw [this, Set.ncard_empty, Nat.cast_zero]
  exact ⟨key 0 (by norm_num), key 1 (by norm_num)⟩

theorem w127029 (n : ℕ) :
    0 ≤ w253713 K n - w919021 K n * Real.log n ∧
      w253713 K n - w919021 K n * Real.log n ≤
        Module.finrank ℚ K * ArithmeticFunction.vonMangoldt n := by
  constructor
  · rw [w818854 n, add_sub_cancel_left]
    exact Finset.sum_nonneg fun v _ => w515545 n v
  · have h1 : 0 ≤ w919021 K n * Real.log n :=
      mul_nonneg (by unfold w919021; positivity) (Real.log_natCast_nonneg n)
    linarith [w485372 (K := K) n]

theorem w765267 (p : ℕ) (hp : p.Prime) :
    w253713 K p = w919021 K p * Real.log p := by
  rw [w818854 p]
  have : ∀ v : HeightOneSpectrum (𝓞 K), w264059 p v = 0 := by
    intro v
    unfold w264059
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_Ioc] at hk
    split_ifs with h
    · have := Nat.Prime.eq_one_of_pow (h ▸ hp)
      omega
    · rfl
  simp [this]

theorem w158063 (x : ℝ) (hx : 0 ≤ x) :
    ∑ n ∈ Finset.Iic ⌊x⌋₊, w919021 K n = (w092037 (K := K) Set.univ x : ℝ) := by
  classical
  set S := (w919143 (K := K) ⌊x⌋₊).toFinset with hS
  have hc : w092037 (K := K) Set.univ x = S.card := by
    unfold w092037
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp only [Set.mem_univ, true_and, Set.mem_ofPred_eq, hS, Set.Finite.coe_toFinset]
    exact (Nat.le_floor_iff hx).symm
  rw [hc, Finset.card_eq_sum_card_fiberwise (f := fun v => Ideal.absNorm v.asIdeal)
    (t := Finset.Iic ⌊x⌋₊), Nat.cast_sum]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [w924476 n ⌊x⌋₊ (Finset.mem_Iic.mp hn)]
  · intro v w573381
    have hv' : v ∈ S := Finset.mem_coe.mp w573381
    rw [hS, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hv'
    exact Finset.mem_coe.mpr (Finset.mem_Iic.mpr hv')

end v481545

end v648205
