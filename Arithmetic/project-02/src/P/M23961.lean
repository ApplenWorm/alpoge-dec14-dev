import P.M84505

namespace w439130.v240138.w692647
open Finset
open scoped LaurentSeries

namespace w295842
variable {K : Type} [Field K] {n : ℕ}

theorem w114375 {x : K⸨X⸩} (h : ∀ l < 0, x.coeff l = 0) :
    x = HahnSeries.ofPowerSeries ℤ K (PowerSeries.mk fun l => x.coeff (l : ℤ)) := by
  ext l
  rw [PowerSeries.coeff_coe]
  split_ifs with e
  · exact h l e
  · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (not_lt.1 e)]

theorem v542387 {x y : K⸨X⸩} (h : ∀ l < 0, x.coeff l = 0) (h' : ∀ l < 0, y.coeff l = 0) :
    (x * y).coeff (-1) = 0 ∧ ∀ l : ℕ, (x * y).coeff l = ∑ k ∈ range (l + 1), x.coeff k * y.coeff (l - k : ℕ) := by
  have e := congrArg₂ (· * ·) (w114375 h) (w114375 h')
  rw [← map_mul] at e
  refine ⟨by rw [e, PowerSeries.coeff_coe, ite_eq_left (by norm_num)], fun l => ?_⟩
  rw [e, LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk]

theorem v791119 {ρ : K} {c : Fin n → K} {q : Fin n → Fin n → Fin n → K} {w : Fin n → K⸨X⸩}
    (s : w528823 (HahnSeries.single 1 ρ) c q w) (h : ∀ i, ∀ l < 0, (w i).coeff l = 0) (i : Fin n) :
    (w i).coeff (0 : ℕ) = c i ∧ ∀ l : ℕ, (w i).coeff (l + 1 : ℕ) =
      ρ * ∑ a, ∑ a', q i a a' * ∑ k ∈ range (l + 1), (w a).coeff k * (w a').coeff (l - k : ℕ) := by
  have e : ∀ l : ℤ, (w i).coeff l = (HahnSeries.single (0 : ℤ) (c i)).coeff l +
      ρ * ∑ a, ∑ a', q i a a' * (w a * w a').coeff (l - 1) := fun l => by
    have t := congrArg (fun x : K⸨X⸩ => x.coeff l) (s i)
    simp only [Algebra.smul_def, LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_add,
      HahnSeries.coeff_single_mul, HahnSeries.coeff_sum, sub_zero] at t
    exact t
  refine ⟨?_, fun l => ?_⟩
  · rw [e]
    simp [(v542387 (h _) (h _)).1]
  · rw [e, HahnSeries.coeff_single_of_ne (by omega), zero_add, Nat.cast_succ, add_sub_cancel_right]
    simp only [(v542387 (h _) (h _)).2]

theorem w394100 (R : Subring K) (N : ℕ) (q : Fin n → Fin n → Fin n → K) (f : Fin n → ℕ → K)
    (h0 : ∀ i, N * f i 0 ∈ R) (hq : ∀ i a a', N * q i a a' ∈ R) (hf : ∀ i l, f i (l + 1) =
      N ^ 3 * ∑ a, ∑ a', q i a a' * ∑ k ∈ range (l + 1), f a k * f a' (l - k)) (l : ℕ) : ∀ i, f i (l + 1) ∈ R := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    have b : ∀ k ≤ l, ∀ a, N * f a k ∈ R := fun k hk a => by
      rcases k with _ | k
      · exact h0 a
      · exact mul_mem (natCast_mem R N) (ih k hk a)
    intro i
    simp only [hf i l, mul_sum]
    refine sum_mem fun a _ => sum_mem fun a' _ => sum_mem fun k hk => ?_
    convert mul_mem (hq i a a') (mul_mem (b k (Nat.lt_succ_iff.1 (mem_range.1 hk)) a) (b (l - k) (Nat.sub_le ..) a'))
      using 1
    ring

theorem w257306 (m : ℕ) (f g : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k) :
    ∑ l ∈ range m, ∑ k ∈ range (l + 1), f k * g (l - k) ≤ (∑ k ∈ range m, f k) * ∑ k ∈ range m, g k := by
  rw [sum_range_diag_flip m fun a b => f a * g b, sum_mul]
  refine sum_le_sum fun k _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le ..)) fun _ _ _ => hg _) (hf k)

theorem w671452 (N : ℝ) (h1 : 1 ≤ N) (hn : n ≤ N) (f : Fin n → ℕ → ℝ) (p : ∀ i l, 0 ≤ f i l) (h0 : ∀ i, f i 0 ≤ N)
    (hf : ∀ i l, f i (l + 1) ≤ (8 * N ^ 5)⁻¹ * ∑ a, ∑ a', N * ∑ k ∈ range (l + 1), f a k * f a' (l - k)) (i : Fin n)
    (l : ℕ) : f i (l + 1) ≤ 1 := by
  have key : ∀ m, (∀ a, ∑ k ∈ range m, f a k ≤ 2 * N) → ∀ i, ∑ l ∈ range m, f i (l + 1) ≤ 1 := fun m h i => by
    refine (sum_le_sum fun l _ => hf i l).trans ?_
    rw [← mul_sum, inv_mul_le_iff₀ (by positivity), sum_comm]
    have t : ∀ a, ∑ l ∈ range m, ∑ a', N * ∑ k ∈ range (l + 1), f a k * f a' (l - k) ≤ n * (N * (2 * N * (2 * N))) :=
      fun a => by
        rw [sum_comm]
        refine (sum_le_sum (g := fun _ => N * (2 * N * (2 * N))) fun a' _ => ?_).trans (by simp)
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ((w257306 m _ _ (p a) (p a')).trans ?_) (by positivity)
        exact mul_le_mul (h a) (h a') (sum_nonneg fun _ _ => p _ _) (by positivity)
    refine (sum_le_sum fun a _ => t a).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (n : ℝ) * (n * (N * (2 * N * (2 * N)))) ≤ N * (N * (N * (2 * N * (2 * N)))) := by gcongr
      _ = 4 * N ^ 5 := by ring
      _ ≤ _ := by have : 0 ≤ N ^ 5 := by positivity
                  linarith
  have all : ∀ m a, ∑ k ∈ range m, f a k ≤ 2 * N := fun m => by
    induction m with
    | zero => intro a; simp; linarith
    | succ m ih =>
      intro a
      rw [sum_range_succ']
      linarith [key m ih a, h0 a]
  exact (single_le_sum (f := fun l => f i (l + 1)) (fun _ _ => p _ _) (self_mem_range_succ l)).trans
    (key _ (all _) i)

end w295842
open w295842

theorem w312770 (_h : w177331) : w692647.w316885 := by
  intro K _ _ n N ρ c q w hN s h
  have cs : ∀ l : ℤ, l ≠ 0 → l < 0 ∨ ∃ k : ℕ, l = (k + 1 : ℕ) := fun l hl => by
    rcases lt_or_gt_of_ne hl with e | e
    · exact .inl e
    · exact .inr ⟨(l - 1).toNat, by omega⟩
  refine ⟨fun R hρ hc hq i l hl => ?_, fun χ hρ hn hc hq i l hl => ?_⟩
  · rcases cs l hl with e | ⟨k, rfl⟩
    · exact h i l e ▸ zero_mem R
    · exact w394100 R N q (fun i l => (w i).coeff l) (fun i => by simpa only [(v791119 s h i).1] using hc i) hq
        (fun i l => hρ ▸ (v791119 s h i).2 l) k i
  · rcases cs l hl with e | ⟨k, rfl⟩
    · simp [h i l e]
    · refine w671452 N (by exact_mod_cast hN) (by exact_mod_cast hn) (fun i l => ‖χ ((w i).coeff l)‖)
        (fun _ _ => norm_nonneg _) (fun i => by simpa only [(v791119 s h i).1] using hc i) (fun i l => ?_) i k
      have e : ‖χ ρ‖ = (8 * (N : ℝ) ^ 5)⁻¹ := by simp [hρ, map_ofNat]
      rw [(v791119 s h i).2 l, map_mul, norm_mul, e, map_sum]
      refine mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun a _ => ?_) (by positivity)
      rw [map_sum]
      refine norm_sum_le_of_le _ fun a' _ => ?_
      rw [map_mul, norm_mul, map_sum]
      exact mul_le_mul (hq i a a') (norm_sum_le_of_le _ fun k _ => by rw [map_mul, norm_mul]) (norm_nonneg _)
        (by positivity)

end w439130.v240138.w692647
