module
public import P.M96904

@[expose] public section

noncomputable section
namespace w439130.w859866

namespace w100153

open Polynomial ArithmeticFunction

open scoped Classical in
theorem w053242 (c : ℤ) (k X : ℕ) : w341782 (C c) k X = if w687730 k c then X else 0 := by
  unfold w341782
  simp only [eval_C]
  split_ifs with h <;> simp [h]

theorem w447668 (c : ℤ) (n : ℕ) : w576438 (C c) n = if (n : ℤ) ∣ c then n else 0 := by
  unfold w576438
  simp only [eval_C]
  split_ifs with h <;> simp [h]

theorem w536145 (c : ℤ) (hc : c ≠ 0) (k : ℕ) (hk : 1 ≤ k) (d : ℕ) :
    (moebius d : ℝ) * w576438 (C c) (d ^ k) / (d : ℝ) ^ k =
      if d ∈ Finset.Icc 1 c.natAbs ∧ ((d : ℕ) : ℤ) ^ k ∣ c then (moebius d : ℝ) else 0 := by
  rw [w447668]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hdk : ((d : ℝ) ^ k) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hd.ne')
  by_cases w157548 : ((d : ℕ) : ℤ) ^ k ∣ c
  · have hle : d ≤ c.natAbs := by
      have h1 : d ^ k ∣ c.natAbs := by
        have := Int.natAbs_dvd_natAbs.mpr w157548
        simpa [Int.natAbs_pow] using this
      exact (Nat.le_self_pow (by omega) d).trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hc) h1)
    have hmem : d ∈ Finset.Icc 1 c.natAbs := Finset.mem_Icc.mpr ⟨hd, hle⟩
    have hcast : (((d ^ k : ℕ) : ℤ)) ∣ c := by exact_mod_cast w157548
    simp only [hcast, hmem, w157548, and_self, ↓reduceIte]
    push_cast
    field_simp
  · simp [w157548]

open scoped Classical in
theorem w266273 (hM : w940561) (c : ℤ) (hc : c ≠ 0) (k : ℕ) (hk : 1 ≤ k) :
    w651094 (C c) k = if w687730 k c then 1 else 0 := by
  classical
  unfold w651094
  simp_rw [w536145 c hc k hk]
  rw [tsum_eq_sum (s := Finset.Icc 1 c.natAbs) (fun d hd => by simp [hd])]
  have key := hM k c c.natAbs hk hc le_rfl
  rw [Finset.sum_filter] at key
  have hsum : ∑ d ∈ Finset.Icc 1 c.natAbs,
      (if d ∈ Finset.Icc 1 c.natAbs ∧ ((d : ℕ) : ℤ) ^ k ∣ c then (moebius d : ℝ) else 0) =
      ((∑ d ∈ Finset.Icc 1 c.natAbs, if ((d : ℕ) : ℤ) ^ k ∣ c then moebius d else 0 : ℤ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl (fun d hd => ?_)
    simp only [hd, true_and]
  rw [hsum, key]
  split_ifs <;> simp

end w100153

open Polynomial w100153 in
theorem w187336 (hM : w940561) : w100153 := by
  intro f hsep w795580 k hk X
  have hf : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero w795580
  set c := f.coeff 0
  have hc : c ≠ 0 := by
    intro h0
    rw [hf, h0, map_zero, Polynomial.map_zero] at hsep
    exact not_separable_zero hsep
  rw [hf, w053242, w266273 hM c hc k (by omega)]
  split_ifs <;> simp

end w439130.w859866
