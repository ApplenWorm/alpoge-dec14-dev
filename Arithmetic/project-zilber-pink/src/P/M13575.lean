module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

noncomputable section

namespace w439130.w056416

open Finset

private lemma w422963 (x : ℝ) {a : ℝ} (ha : 0 < a) : -a * x ^ 2 + 2 * x ≤ 1 / a := by
  rw [le_div_iff₀ ha]
  nlinarith [sq_nonneg (a * x - 1)]

private lemma w475580 :
    HasSum (fun n : ℤ => Real.exp (-2 * |(n : ℝ)|))
      ((1 - Real.exp (-2))⁻¹ + Real.exp (-2) * (1 - Real.exp (-2))⁻¹) := by
  have h0 : 0 ≤ Real.exp (-2) := (Real.exp_pos _).le
  have h1 : Real.exp (-2) < 1 := (Real.exp_lt_exp.mpr (by norm_num : (-2 : ℝ) < 0)).trans_eq Real.exp_zero
  have hg := hasSum_geometric_of_lt_one h0 h1
  refine HasSum.of_nat_of_neg_add_one ?_ ?_
  · convert hg using 1
    funext k
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    rw [abs_of_nonneg k.cast_nonneg]
    ring
  · convert hg.mul_left (Real.exp (-2)) using 1
    funext k
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    push_cast
    rw [abs_of_nonpos (by linarith)]
    ring

private lemma w784539 :
    (1 - Real.exp (-2))⁻¹ + Real.exp (-2) * (1 - Real.exp (-2))⁻¹ ≤ 3 := by
  have hr : Real.exp (-2) ≤ 1 / 2 := by
    have := Real.add_one_le_exp 2
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
    norm_num
    linarith
  have hr0 : 0 < 1 - Real.exp (-2) := by linarith
  have hs : (1 - Real.exp (-2))⁻¹ * (1 - Real.exp (-2)) = 1 := inv_mul_cancel₀ hr0.ne'
  have hs0 : 0 ≤ (1 - Real.exp (-2))⁻¹ := (inv_pos.mpr hr0).le
  nlinarith [mul_nonneg hs0 (by linarith : (0 : ℝ) ≤ 1 / 2 - Real.exp (-2))]

private lemma w439395 (D : ℕ) (hD : 0 < D) :
    (16 * D ^ 2 + 1) * 3 ^ (2 * D ^ 2) + 3 ≤ 3 ^ (1 + 16 * D ^ 2) := by
  have h1 : 14 * D ^ 2 < 3 ^ (14 * D ^ 2) := Nat.lt_pow_self (by norm_num)
  have h2 : 1 ≤ 3 ^ (2 * D ^ 2) := Nat.one_le_pow _ _ (by norm_num)
  have w750152 : 1 ≤ D ^ 2 := Nat.one_le_pow _ _ hD
  rw [show 1 + 16 * D ^ 2 = 1 + 2 * D ^ 2 + 14 * D ^ 2 by ring, pow_add, pow_add, pow_one]
  nlinarith [Nat.mul_le_mul_left (3 * 3 ^ (2 * D ^ 2)) h1]

private lemma w715462 (D : ℕ) (hD : 0 < D) {a : ℝ}
    (ha : 1 / (2 * (D : ℝ) ^ 2) ≤ a) (t : Finset ℤ) :
    ∑ n ∈ t, Real.exp (-a * (n : ℝ) ^ 2 + 2 * |(n : ℝ)|) ≤ (3 : ℝ) ^ (1 + 16 * D ^ 2) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have w065424 : (0 : ℝ) < 2 * (D : ℝ) ^ 2 := by positivity
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have w350689 : 1 ≤ a * (2 * (D : ℝ) ^ 2) := by rwa [div_le_iff₀ w065424] at ha
  have hinv : 1 / a ≤ 2 * (D : ℝ) ^ 2 := by
    rw [div_le_iff₀ ha0]
    linarith
  have w354342 : Real.exp (2 * (D : ℝ) ^ 2) ≤ (3 : ℝ) ^ (2 * D ^ 2) := by
    rw [show 2 * (D : ℝ) ^ 2 = ((2 * D ^ 2 : ℕ) : ℝ) * 1 by push_cast; ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le _
  rw [← sum_filter_add_sum_filter_not t (fun n : ℤ => |n| < 8 * (D : ℤ) ^ 2)]
  have hcard : #(t.filter fun n : ℤ => |n| < 8 * (D : ℤ) ^ 2) ≤ 16 * D ^ 2 + 1 := by
    calc #(t.filter fun n : ℤ => |n| < 8 * (D : ℤ) ^ 2)
        ≤ #(Icc (-(8 * (D : ℤ) ^ 2)) (8 * (D : ℤ) ^ 2)) := by
          refine card_le_card fun n hn => ?_
          have := abs_lt.mp (mem_filter.mp hn).2
          rw [mem_Icc]
          constructor <;> linarith
      _ = 16 * D ^ 2 + 1 := by
          rw [Int.card_Icc, show 8 * (D : ℤ) ^ 2 + 1 - -(8 * (D : ℤ) ^ 2) = ((16 * D ^ 2 + 1 : ℕ) : ℤ) by
            push_cast; ring, Int.toNat_natCast]
  have w740289 : ∑ n ∈ t.filter (fun n : ℤ => |n| < 8 * (D : ℤ) ^ 2),
      Real.exp (-a * (n : ℝ) ^ 2 + 2 * |(n : ℝ)|) ≤ ((16 * D ^ 2 + 1 : ℕ) : ℝ) * (3 : ℝ) ^ (2 * D ^ 2) := by
    calc _ ≤ ∑ n ∈ t.filter (fun n : ℤ => |n| < 8 * (D : ℤ) ^ 2), (3 : ℝ) ^ (2 * D ^ 2) := by
          refine sum_le_sum fun n _ => le_trans (Real.exp_le_exp.mpr ?_) w354342
          have := w422963 |(n : ℝ)| ha0
          rw [sq_abs] at this
          linarith
      _ = (#(t.filter fun n : ℤ => |n| < 8 * (D : ℤ) ^ 2) : ℝ) * (3 : ℝ) ^ (2 * D ^ 2) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by gcongr
  have w619423 : ∑ n ∈ t.filter (fun n : ℤ => ¬|n| < 8 * (D : ℤ) ^ 2),
      Real.exp (-a * (n : ℝ) ^ 2 + 2 * |(n : ℝ)|) ≤ 3 := by
    calc _ ≤ ∑ n ∈ t.filter (fun n : ℤ => ¬|n| < 8 * (D : ℤ) ^ 2), Real.exp (-2 * |(n : ℝ)|) := by
          refine sum_le_sum fun n hn => Real.exp_le_exp.mpr ?_
          have hn : 8 * (D : ℤ) ^ 2 ≤ |n| := not_lt.mp (mem_filter.mp hn).2
          have hx : 8 * (D : ℝ) ^ 2 ≤ |(n : ℝ)| := by
            rw [← Int.cast_abs]
            exact_mod_cast hn
          have hx0 : 0 ≤ |(n : ℝ)| := abs_nonneg _
          have h4 : 4 ≤ a * |(n : ℝ)| := by nlinarith
          have hsq : (n : ℝ) ^ 2 = |(n : ℝ)| * |(n : ℝ)| := by rw [← sq, sq_abs]
          rw [hsq]
          nlinarith [mul_le_mul_of_nonneg_left h4 hx0]
      _ ≤ 3 := (sum_le_hasSum _ (fun _ _ => (Real.exp_pos _).le)
          w475580).trans w784539
  have w083233 : ((16 * D ^ 2 + 1 : ℕ) : ℝ) * (3 : ℝ) ^ (2 * D ^ 2) + 3 ≤ (3 : ℝ) ^ (1 + 16 * D ^ 2) := by
    exact_mod_cast w439395 D hD
  linarith

theorem w447425 (g D : ℕ) (hD : 0 < D) {a : ℝ} (ha : 1 / (2 * (D : ℝ) ^ 2) ≤ a) :
    ∑' k : Fin g → ℤ, Real.exp (-a * ∑ j, (k j : ℝ) ^ 2 + 2 * ∑ j, |(k j : ℝ)|) ≤
      (3 : ℝ) ^ (g + 16 * g * D ^ 2) := by
  have w220495 : ∀ k : Fin g → ℤ, Real.exp (-a * ∑ j, (k j : ℝ) ^ 2 + 2 * ∑ j, |(k j : ℝ)|) =
      ∏ j, Real.exp (-a * (k j : ℝ) ^ 2 + 2 * |(k j : ℝ)|) := by
    intro k
    rw [← Real.exp_sum, mul_sum, mul_sum, ← sum_add_distrib]
  simp only [w220495]
  refine Real.tsum_le_of_sum_le (fun k => prod_nonneg fun j _ => (Real.exp_pos _).le) fun s => ?_
  have hsub : s ⊆ Fintype.piFinset fun _ : Fin g => s.biUnion fun k => univ.image k := by
    intro k hk
    rw [Fintype.mem_piFinset]
    exact fun j => mem_biUnion.mpr ⟨k, hk, mem_image_of_mem k (mem_univ j)⟩
  calc ∑ k ∈ s, ∏ j, Real.exp (-a * (k j : ℝ) ^ 2 + 2 * |(k j : ℝ)|)
      ≤ ∑ k ∈ Fintype.piFinset (fun _ : Fin g => s.biUnion fun k => univ.image k),
          ∏ j, Real.exp (-a * (k j : ℝ) ^ 2 + 2 * |(k j : ℝ)|) :=
        sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => prod_nonneg fun j _ => (Real.exp_pos _).le
    _ = ∏ _j : Fin g, ∑ n ∈ s.biUnion (fun k => univ.image k),
          Real.exp (-a * (n : ℝ) ^ 2 + 2 * |(n : ℝ)|) :=
        (prod_univ_sum (fun _ => s.biUnion fun k => univ.image k)
          fun _ n => Real.exp (-a * (n : ℝ) ^ 2 + 2 * |(n : ℝ)|)).symm
    _ ≤ ∏ _j : Fin g, (3 : ℝ) ^ (1 + 16 * D ^ 2) := by
        gcongr
        exact w715462 D hD ha _
    _ = (3 : ℝ) ^ (g + 16 * g * D ^ 2) := by
        rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul]
        ring_nf

end w439130.w056416
