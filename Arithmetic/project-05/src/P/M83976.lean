module
public import P.M60889

@[expose] public section

open Finset

namespace w439130.w409989

namespace w457500

theorem w720147 (z : ℕ) (hz : 1 ≤ z) (n : ℕ) :
    ∑ p ∈ Ioc z (z + n), 1 / ((p : ℝ) ^ 2) ≤ 1 / z - 1 / ((z + n : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, sum_Ioc_succ_top (by omega)]
    have hz' : (1 : ℝ) ≤ z := by exact_mod_cast hz
    have key : 1 / (((z + n + 1 : ℕ) : ℝ) ^ 2) ≤
        1 / ((z + n : ℕ) : ℝ) - 1 / ((z + n + 1 : ℕ) : ℝ) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

theorem w155514 (z s : ℕ) (hz : 1 ≤ z) :
    ∑ p ∈ Ioc z s, 1 / ((p : ℝ) ^ 2) ≤ 1 / (z : ℝ) := by
  have hsub : Ioc z s ⊆ Ioc z (z + s) := Ioc_subset_Ioc_right (by omega)
  calc ∑ p ∈ Ioc z s, 1 / ((p : ℝ) ^ 2)
      ≤ ∑ p ∈ Ioc z (z + s), 1 / ((p : ℝ) ^ 2) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 1 / z - 1 / ((z + s : ℕ) : ℝ) := w720147 z hz s
    _ ≤ 1 / z := by
        have : (0 : ℝ) ≤ 1 / ((z + s : ℕ) : ℝ) := by positivity
        linarith

theorem w912439 (N i q : ℕ) (hq : 0 < q) :
    (((Icc 1 N).filter (fun m => q ∣ m + i)).card : ℝ) ≤ (N : ℝ) / q + 1 := by
  have hcard : ((Icc 1 N).filter (fun m => q ∣ m + i)).card ≤ (N + i) / q - i / q := by
    rw [← Nat.card_Ioc]
    refine card_le_card_of_injOn (fun m => (m + i) / q) ?_ ?_
    · intro m hm
      simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hm
      obtain ⟨⟨h1, h2⟩, k, hk⟩ := hm
      simp only [coe_Ioc, Set.mem_Ioc]
      rw [hk, Nat.mul_div_cancel_left _ hq]
      constructor
      · rw [Nat.div_lt_iff_lt_mul hq]
        nlinarith
      · rw [Nat.le_div_iff_mul_le hq]
        nlinarith
    · intro a ha b hb hab
      simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at ha hb
      have h1 := Nat.div_mul_cancel ha.2
      have h2 := Nat.div_mul_cancel hb.2
      simp only at hab
      have : a + i = b + i := by rw [← h1, ← h2, hab]
      omega
  have w157548 : (N + i) / q ≤ N / q + i / q + 1 := by
    have hN := Nat.div_add_mod N q
    have hi := Nat.div_add_mod i q
    have w854262 := Nat.mod_lt N hq
    have w009213 := Nat.mod_lt i hq
    have : (N + i) / q < N / q + i / q + 2 := by
      rw [Nat.div_lt_iff_lt_mul hq]
      nlinarith
    omega
  have w083233 : ((Icc 1 N).filter (fun m => q ∣ m + i)).card ≤ N / q + 1 :=
    hcard.trans (by rw [Nat.sub_le_iff_le_add']; linarith)
  calc (((Icc 1 N).filter (fun m => q ∣ m + i)).card : ℝ) ≤ ((N / q + 1 : ℕ) : ℝ) := by
        exact_mod_cast w083233
    _ = ((N / q : ℕ) : ℝ) + 1 := by push_cast; ring
    _ ≤ (N : ℝ) / q + 1 := by gcongr; exact Nat.cast_div_le

theorem _root_.w439130.w409989.w542860 : w457500 := by
  intro z g N hz
  set s := Nat.sqrt (N + g) with hs
  set T : Finset ℕ := (range (g + 1)).biUnion (fun i => (Ioc z s).biUnion
    (fun p => (Icc 1 N).filter (fun m => p ^ 2 ∣ m + i))) with hT
  have hsub : {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ ∃ i ≤ g, ∃ p : ℕ, p.Prime ∧ z < p ∧ p ^ 2 ∣ m + i} ⊆
      (T : Set ℕ) := by
    rintro m ⟨h1, h2, i, hi, p, -, w042980, hdvd⟩
    rw [mem_coe]
    simp only [hT, mem_biUnion, mem_range, mem_Ioc, mem_filter, mem_Icc]
    refine ⟨i, by omega, p, ⟨w042980, ?_⟩, ⟨h1, h2⟩, hdvd⟩
    rw [hs, Nat.le_sqrt']
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have w990578 : (T.card : ℝ) ≤ ∑ i ∈ range (g + 1), ∑ p ∈ Ioc z s,
      (((Icc 1 N).filter (fun m => p ^ 2 ∣ m + i)).card : ℝ) := by
    have : T.card ≤ ∑ i ∈ range (g + 1), ∑ p ∈ Ioc z s,
        ((Icc 1 N).filter (fun m => p ^ 2 ∣ m + i)).card :=
      card_biUnion_le.trans (sum_le_sum fun i _ => card_biUnion_le)
    exact_mod_cast this
  have hinner : ∀ i, ∑ p ∈ Ioc z s, (((Icc 1 N).filter (fun m => p ^ 2 ∣ m + i)).card : ℝ) ≤
      (N : ℝ) / z + Real.sqrt (N + g) := by
    intro i
    calc ∑ p ∈ Ioc z s, (((Icc 1 N).filter (fun m => p ^ 2 ∣ m + i)).card : ℝ)
        ≤ ∑ p ∈ Ioc z s, ((N : ℝ) * (1 / (p : ℝ) ^ 2) + 1) := by
          refine sum_le_sum fun p hp => ?_
          have hp0 : 0 < p ^ 2 := by
            have := (mem_Ioc.mp hp).1
            exact pow_pos (by omega) 2
          calc _ ≤ (N : ℝ) / ((p ^ 2 : ℕ) : ℝ) + 1 := w912439 N i (p ^ 2) hp0
            _ = _ := by push_cast; ring
      _ = (N : ℝ) * ∑ p ∈ Ioc z s, 1 / (p : ℝ) ^ 2 + (Ioc z s).card := by
          rw [sum_add_distrib, ← mul_sum]
          simp
      _ ≤ (N : ℝ) * (1 / z) + s := by
          gcongr
          · exact w155514 z s hz
          · exact_mod_cast (Nat.card_Ioc z s).le.trans (Nat.sub_le s z)
      _ ≤ (N : ℝ) / z + Real.sqrt (N + g) := by
          have : (s : ℝ) ≤ Real.sqrt ((N + g : ℕ) : ℝ) := Real.nat_sqrt_le_real_sqrt
          push_cast at this
          rw [mul_one_div]
          linarith
  calc ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ ∃ i ≤ g, ∃ p : ℕ, p.Prime ∧ z < p ∧ p ^ 2 ∣ m + i}.ncard : ℝ)
      ≤ T.card := by
        exact_mod_cast (Set.ncard_le_ncard hsub T.finite_toSet).trans (Set.ncard_coe_finset T).le
    _ ≤ ∑ i ∈ range (g + 1), ∑ p ∈ Ioc z s,
        (((Icc 1 N).filter (fun m => p ^ 2 ∣ m + i)).card : ℝ) := w990578
    _ ≤ ∑ i ∈ range (g + 1), ((N : ℝ) / z + Real.sqrt (N + g)) := sum_le_sum fun i _ => hinner i
    _ = (g + 1) * ((N : ℝ) / z + Real.sqrt (N + g)) := by
        simp only [sum_const, card_range, nsmul_eq_mul]
        push_cast
        ring

end w457500

end w439130.w409989
