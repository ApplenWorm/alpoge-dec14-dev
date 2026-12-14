module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

open Finset

private lemma w461033 {t : ℝ} (ht : 0 ≤ t) :
    t * Real.exp (-t) ≤ Real.exp (-t / 2) * (1 - Real.exp (-t)) := by
  have h := Real.self_le_sinh_iff.2 (by linarith : 0 ≤ t / 2)
  rw [Real.sinh_eq] at h
  have h' : t ≤ Real.exp (t / 2) - Real.exp (-(t / 2)) := by linarith
  calc t * Real.exp (-t) ≤ (Real.exp (t / 2) - Real.exp (-(t / 2))) * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right h' (Real.exp_pos _).le
    _ = Real.exp (t / 2 + -t) - Real.exp (-(t / 2) + -t) := by
        rw [sub_mul, ← Real.exp_add, ← Real.exp_add]
    _ = Real.exp (-t / 2) * (1 - Real.exp (-t)) := by
        rw [mul_sub, mul_one, ← Real.exp_add]
        congr 2 <;> ring

private lemma w489309 {c : ℝ} (hc : 0 < c) :
    Real.exp (-(1 / (2 * c))) ≤ 2 * c * (1 - Real.exp (-(1 / (2 * c)))) := by
  set u := 1 / (2 * c) with hu
  have h1 : u + 1 ≤ Real.exp u := Real.add_one_le_exp u
  have h2 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have h3 : 2 * c * u = 1 := by rw [hu]; field_simp
  have h4 : (u + 1) * Real.exp (-u) ≤ 1 :=
    (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq h2
  nlinarith [mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 2 * c)]

theorem ArithmeticFunction.w856036 {c : ℝ} (hc : 0 < c) (M : ℕ) :
    ∑ m ∈ range M, (ArithmeticFunction.sigma 1 m : ℝ) * Real.exp (-(m : ℝ) / c) ≤ 2 * c ^ 2 := by
  set x := Real.exp (-1 / c) with w099048
  set z := Real.exp (-(1 / (2 * c))) with w080598
  have hx : ∀ n : ℕ, x ^ n = Real.exp (-((n : ℝ) / c)) := by
    intro n; rw [w099048, ← Real.exp_nat_mul]; congr 1; ring
  have hz : ∀ n : ℕ, z ^ n = Real.exp (-((n : ℝ) / c) / 2) := by
    intro n; rw [w080598, ← Real.exp_nat_mul]; congr 1; field_simp
  have w333658 : 0 < z := Real.exp_pos _
  have w922698 : z < 1 := by
    have : 0 < 1 / (2 * c) := by positivity
    exact Real.exp_lt_one_iff.2 (by linarith)
  have hswap : ∑ m ∈ range M, (ArithmeticFunction.sigma 1 m : ℝ) * Real.exp (-(m : ℝ) / c) =
      ∑ d ∈ Ico 1 M, ∑ m ∈ (range M).filter (fun m => d ∣ m ∧ m ≠ 0), (d : ℝ) * x ^ m := by
    simp_rw [ArithmeticFunction.sigma_one_apply, Nat.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm' (t' := Ico 1 M) (s' := fun d => (range M).filter (fun m => d ∣ m ∧ m ≠ 0))]
    · refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun m _ => ?_
      rw [hx, neg_div]
    · intro m d
      simp only [mem_range, Nat.mem_divisors, mem_Ico, mem_filter]
      constructor
      · rintro ⟨hm, hdm, hm0⟩
        exact ⟨⟨hm, hdm, hm0⟩, Nat.pos_of_dvd_of_pos hdm (Nat.pos_of_ne_zero hm0),
          (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdm).trans_lt hm⟩
      · rintro ⟨⟨hm, hdm, hm0⟩, -⟩
        exact ⟨hm, hdm, hm0⟩
  rw [hswap]
  have hd : ∀ d ∈ Ico 1 M,
      ∑ m ∈ (range M).filter (fun m => d ∣ m ∧ m ≠ 0), (d : ℝ) * x ^ m ≤ c * z ^ d := by
    intro d hdmem
    have w110546 : 1 ≤ d := (mem_Ico.1 hdmem).1
    set y := x ^ d with w198322
    have hsub : (range M).filter (fun m => d ∣ m ∧ m ≠ 0) ⊆
        (range M).image (fun k => d * (k + 1)) := by
      intro m hm
      simp only [mem_filter, mem_range] at hm
      obtain ⟨hmM, ⟨j, rfl⟩, hm0⟩ := hm
      have hj : 1 ≤ j := Nat.pos_of_ne_zero (by rintro rfl; simp at hm0)
      refine mem_image.2 ⟨j - 1, mem_range.2 ?_, by rw [Nat.sub_add_cancel hj]⟩
      have : j ≤ d * j := Nat.le_mul_of_pos_left j w110546
      omega
    have hinj : Set.InjOn (fun k => d * (k + 1)) (range M : Set ℕ) := by
      intro a _ b _ hab
      have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) hab
      omega
    have hS : ∑ m ∈ (range M).filter (fun m => d ∣ m ∧ m ≠ 0), x ^ m ≤
        (∑ k ∈ range M, y ^ k) * y := by
      calc ∑ m ∈ (range M).filter (fun m => d ∣ m ∧ m ≠ 0), x ^ m
          ≤ ∑ m ∈ (range M).image (fun k => d * (k + 1)), x ^ m :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = ∑ k ∈ range M, y ^ k * y := by
            rw [Finset.sum_image hinj]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [w198322, ← pow_succ, ← pow_mul]
        _ = (∑ k ∈ range M, y ^ k) * y := by rw [Finset.sum_mul]
    have w969259 : (1 - y) * ∑ k ∈ range M, y ^ k ≤ 1 := by
      rw [mul_neg_geom_sum]
      have : 0 ≤ y ^ M := by positivity
      linarith
    have w453131 : 0 ≤ ∑ k ∈ range M, y ^ k := by positivity
    have w036682 : (d : ℝ) * y ≤ c * z ^ d * (1 - y) := by
      rw [w198322, hx, hz]
      have h := w461033 (by positivity : (0 : ℝ) ≤ (d : ℝ) / c)
      calc (d : ℝ) * Real.exp (-((d : ℝ) / c)) = c * ((d / c) * Real.exp (-((d : ℝ) / c))) := by
            field_simp
        _ ≤ c * (Real.exp (-((d : ℝ) / c) / 2) * (1 - Real.exp (-((d : ℝ) / c)))) :=
            mul_le_mul_of_nonneg_left h hc.le
        _ = _ := by ring
    have hcz : 0 ≤ c * z ^ d := by positivity
    rw [← Finset.mul_sum]
    have hy0 : 0 ≤ y := by positivity
    calc (d : ℝ) * ∑ m ∈ (range M).filter (fun m => d ∣ m ∧ m ≠ 0), x ^ m
        ≤ (d : ℝ) * ((∑ k ∈ range M, y ^ k) * y) :=
          mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg d)
      _ ≤ c * z ^ d := by
          nlinarith [mul_le_mul_of_nonneg_left w036682 w453131, mul_le_mul_of_nonneg_left w969259 hcz]
  have w530123 : ∑ d ∈ Ico 1 M, z ^ d ≤ 2 * c := by
    have hle : ∑ d ∈ Ico 1 M, z ^ d ≤ ∑ d ∈ Ico 1 (M + 1), z ^ d :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
        fun _ _ _ => by positivity
    have hg := geom_sum_Ico_mul_neg z (by omega : 1 ≤ M + 1)
    have w926280 : 0 ≤ z ^ (M + 1) := by positivity
    have hnn : 0 ≤ ∑ d ∈ Ico 1 (M + 1), z ^ d := by positivity
    have w100591 := w489309 hc
    rw [← w080598] at w100591
    have h1 : (∑ d ∈ Ico 1 (M + 1), z ^ d) * (1 - z) ≤ 2 * c * (1 - z) := by
      rw [hg, pow_one]; linarith
    have := le_of_mul_le_mul_right h1 (by linarith)
    linarith
  calc ∑ d ∈ Ico 1 M, ∑ m ∈ (range M).filter (fun m => d ∣ m ∧ m ≠ 0), (d : ℝ) * x ^ m
      ≤ ∑ d ∈ Ico 1 M, c * z ^ d := Finset.sum_le_sum hd
    _ = c * ∑ d ∈ Ico 1 M, z ^ d := by rw [Finset.mul_sum]
    _ ≤ c * (2 * c) := mul_le_mul_of_nonneg_left w530123 hc.le
    _ = 2 * c ^ 2 := by ring
