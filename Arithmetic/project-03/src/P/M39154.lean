module

public import P.M86713

@[expose] public section

namespace w439130.V.w121505

open Finset

private def w711103 (x : ℕ) : ℕ := (x + 3) / 2

private lemma w845282 (x : ℕ) : 1 ≤ w711103 x := by unfold w711103; omega

private lemma w058987 (x : ℕ) : x ≤ 2 * (w711103 x - 1) := by
  unfold w711103; omega

private lemma w810569 {x ν : ℕ} (h : x + 2 ≤ 2 * ν) : w711103 x ≤ ν := by
  unfold w711103; omega

private lemma w152178 {ι : Type*} (s : Finset ι) (g : ι → ℕ)
    (hg : ∀ i, 1 ≤ g i) : ∑ i ∈ s, (g i - 1) + 1 ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    obtain ⟨k, hk⟩ : ∃ k, g a = k + 1 := ⟨g a - 1, by have := hg a; omega⟩
    rw [hk, Nat.add_sub_cancel, add_mul, one_mul]
    have hP : 1 ≤ ∏ i ∈ s, g i := by omega
    have := Nat.mul_le_mul_left k hP
    omega

private lemma w450253 {c n : ℕ} (a : Fin c → ℕ) (h : ∏ j, w711103 (a j) ≤ n) :
    ∑ j, a j ≤ 2 * n := by
  have h1 := w152178 univ (fun j => w711103 (a j))
    (fun j => w845282 _)
  calc ∑ j, a j ≤ ∑ j, 2 * (w711103 (a j) - 1) :=
        sum_le_sum fun j _ => w058987 _
    _ = 2 * ∑ j, (w711103 (a j) - 1) := by rw [mul_sum]
    _ ≤ 2 * n := by omega

private lemma w112956 {x : ℕ} (hx : 1 ≤ x) :
    (1 : ℝ) / (w711103 x : ℝ) ^ 4 ≤ 1 / x - 1 / (x + 1) := by
  have hq : x + 2 ≤ 2 * w711103 x := by unfold w711103; omega
  have w255358 : (x : ℝ) + 2 ≤ 2 * w711103 x := by exact_mod_cast hq
  have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have w376869 : 8 * (x : ℝ) ≤ ((x : ℝ) + 2) ^ 2 := by nlinarith [sq_nonneg ((x : ℝ) - 2)]
  have h2 : 2 * ((x : ℝ) + 1) ≤ ((x : ℝ) + 2) ^ 2 := by nlinarith
  have h4 : 16 * ((x : ℝ) * (x + 1)) ≤ ((x : ℝ) + 2) ^ 4 := by
    have := mul_le_mul w376869 h2 (by positivity) (by positivity)
    nlinarith
  have hp : ((x : ℝ) + 2) ^ 4 ≤ (2 * (w711103 x : ℝ)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) w255358 4
  have w137697 : (x : ℝ) * (x + 1) ≤ (w711103 x : ℝ) ^ 4 := by nlinarith
  have hpos : (0 : ℝ) < x * (x + 1) := by positivity
  rw [show (1 : ℝ) / x - 1 / (x + 1) = 1 / (x * (x + 1)) by field_simp; ring]
  exact one_div_le_one_div_of_le hpos w137697

private lemma w197055 (M : ℕ) :
    ∑ x ∈ range (M + 1), (1 : ℝ) / (w711103 x : ℝ) ^ 4 ≤ 2 - 1 / (M + 1) := by
  induction M with
  | zero => norm_num [w711103]
  | succ M ih =>
    rw [sum_range_succ]
    have := w112956 (x := M + 1) (by omega)
    push_cast at this ⊢
    linarith

private lemma w311251 (M : ℕ) :
    ∑ x ∈ range M, (1 : ℝ) / (w711103 x : ℝ) ^ 4 ≤ 2 := by
  rcases M with _ | M
  · simp
  · have := w197055 M
    have : (0 : ℝ) ≤ 1 / ((M : ℝ) + 1) := by positivity
    linarith

theorem w529924 : w413019 := by
  intro n c
  classical
  let t : Fin c → Finset ℕ := fun _ => range (2 * n + 1)
  let 𝒜 := (Fintype.piFinset t).filter (fun a => ∏ j, w711103 (a j) ≤ n)
  refine ⟨𝒜, ?_, fun a ha => w450253 a (mem_filter.1 ha).2, ?_⟩
  · have key : ∀ a ∈ 𝒜, (1 : ℝ) ≤ (n : ℝ) ^ 4 * ∏ j, 1 / (w711103 (a j) : ℝ) ^ 4 := by
      intro a ha
      have hn : ∏ j, w711103 (a j) ≤ n := (mem_filter.1 ha).2
      have h1 : 0 < ∏ j, w711103 (a j) := prod_pos fun j _ => w845282 _
      have hP : (1 : ℝ) ≤ ∏ j, (w711103 (a j) : ℝ) := by exact_mod_cast h1
      have w773064 : ∏ j, (w711103 (a j) : ℝ) ≤ n := by exact_mod_cast hn
      have w462571 : (∏ j, (w711103 (a j) : ℝ)) ^ 4 ≤ (n : ℝ) ^ 4 :=
        pow_le_pow_left₀ (by positivity) w773064 4
      rw [show ∏ j, 1 / (w711103 (a j) : ℝ) ^ 4 = 1 / (∏ j, (w711103 (a j) : ℝ)) ^ 4 by
        simp [one_div, prod_inv_distrib, prod_pow]]
      rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
      exact w462571
    have hR : (𝒜.card : ℝ) ≤ 2 ^ c * (n : ℝ) ^ 4 := by
      calc (𝒜.card : ℝ) = ∑ a ∈ 𝒜, (1 : ℝ) := by simp
        _ ≤ ∑ a ∈ 𝒜, (n : ℝ) ^ 4 * ∏ j, 1 / (w711103 (a j) : ℝ) ^ 4 := sum_le_sum key
        _ ≤ ∑ a ∈ Fintype.piFinset t, (n : ℝ) ^ 4 * ∏ j, 1 / (w711103 (a j) : ℝ) ^ 4 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
        _ = (n : ℝ) ^ 4 * ∏ j, ∑ x ∈ t j, 1 / (w711103 x : ℝ) ^ 4 := by
          rw [prod_univ_sum, mul_sum]
        _ ≤ (n : ℝ) ^ 4 * ∏ _j : Fin c, (2 : ℝ) :=
          mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => by positivity)
            fun _ _ => w311251 _) (by positivity)
        _ = 2 ^ c * (n : ℝ) ^ 4 := by simp [mul_comm]
    exact_mod_cast hR
  · intro ν a hν ha
    have hle : ∏ j, w711103 (a j) ≤ n :=
      (prod_le_prod fun j _ => w810569 (ha j)).trans hν
    have hsum := w450253 a hle
    refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun j => mem_range.2 ?_, hle⟩
    have := single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ j)
    omega

end w439130.V.w121505
