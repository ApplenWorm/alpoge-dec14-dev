import P.M79129
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

open Complex Finset
open scoped Real

namespace w403962

variable {ι : Type} [Fintype ι] {Λ : AddSubgroup (ι → ℤ)} {U B : ℕ}

open scoped Classical in
private noncomputable def w488119 (Λ : AddSubgroup (ι → ℤ)) (U : ℕ) : Finset (ι → ℤ) :=
  (Fintype.piFinset fun _ : ι => Ico (0 : ℤ) U).filter (· ∈ Λ)

private theorem w094646 {v : ι → ℤ} :
    v ∈ w488119 Λ U ↔ (∀ i, 0 ≤ v i ∧ v i < U) ∧ v ∈ Λ := by
  classical
  simp [w488119, Fintype.mem_piFinset]

private def w698263 (U : ℕ) (w v : ι → ℤ) : ι → ℤ := fun i => (v i + w i) % U

omit [Fintype ι] in
private theorem w295094 (U : ℕ) (w v : ι → ℤ) :
    w698263 U w v = v + w - (U : ℤ) • fun i => (v i + w i) / U := by
  funext i
  simp [w698263, Int.emod_def]

private theorem w259996 (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ) {w v : ι → ℤ}
    (hw : w ∈ Λ) (w573381 : v ∈ w488119 Λ U) : w698263 U w v ∈ w488119 Λ U := by
  rw [w094646] at w573381 ⊢
  have hU' : (0 : ℤ) < U := by exact_mod_cast hU
  refine ⟨fun i => ⟨Int.emod_nonneg _ hU'.ne', Int.emod_lt_of_pos _ hU'⟩, ?_⟩
  rw [w295094]
  exact Λ.sub_mem (Λ.add_mem w573381.2 hw) (hΛ _)

private theorem w603334 {w w' v : ι → ℤ} (h : w + w' = 0) (w573381 : v ∈ w488119 Λ U) :
    w698263 U w' (w698263 U w v) = v := by
  rw [w094646] at w573381
  funext i
  have hi : w i + w' i = 0 := congrFun h i
  simp only [w698263]
  rw [Int.emod_add_emod, add_assoc, hi, add_zero, Int.emod_eq_of_lt (w573381.1 i).1 (w573381.1 i).2]

private noncomputable def w774099 (U : ℕ) (n : ℤ) : ℂ := exp (2 * π * I * n / U)

private theorem w724955 (U : ℕ) (a b : ℤ) : w774099 U (a + b) = w774099 U a * w774099 U b := by
  simp only [w774099, ← exp_add]
  congr 1
  push_cast
  ring

private theorem w026906 (hU : U ≠ 0) (a q : ℤ) : w774099 U (a - U * q) = w774099 U a := by
  have hU' : (U : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hU
  have h : 2 * π * I * ((a - U * q : ℤ) : ℂ) / U
      = 2 * π * I * a / U + ((-q : ℤ) : ℂ) * (2 * π * I) := by
    push_cast
    field_simp
    ring
  rw [w774099, h, exp_add, exp_int_mul_two_pi_mul_I, mul_one, w774099]

private theorem w854303 (hU : U ≠ 0) {m : ℤ} (h : w774099 U m = 1) : (U : ℤ) ∣ m := by
  have hU' : (U : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hU
  obtain ⟨n, hn⟩ := exp_eq_one_iff.mp h
  rw [div_eq_iff hU'] at hn
  have h2 : (2 * π * I) * ((m : ℂ) - n * U) = 0 := by linear_combination hn
  have h3 : (m : ℂ) = n * U := by
    linear_combination (mul_eq_zero.mp h2).resolve_left two_pi_I_ne_zero
  exact ⟨n, by rw [mul_comm]; exact_mod_cast h3⟩

private theorem w614546 (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ)
    (μ w : ι → ℤ) (hw : w ∈ Λ) (w953384 : ¬ (U : ℤ) ∣ ∑ i, μ i * w i) :
    ∑ v ∈ w488119 Λ U, w774099 U (∑ i, μ i * v i) = 0 := by
  set S := ∑ v ∈ w488119 Λ U, w774099 U (∑ i, μ i * v i) with hS
  have h1 : ∑ v ∈ w488119 Λ U, w774099 U (∑ i, μ i * w698263 U w v i) = S :=
    sum_nbij' (w698263 U w) (w698263 U (-w)) (fun _ w573381 => w259996 hU hΛ hw w573381)
      (fun _ w573381 => w259996 hU hΛ (neg_mem hw) w573381)
      (fun _ w573381 => w603334 (by simp) w573381) (fun _ w573381 => w603334 (by simp) w573381)
      (fun _ _ => rfl)
  have hshift : S = w774099 U (∑ i, μ i * w i) * S := by
    conv_lhs => rw [← h1]
    rw [hS, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    have e : ∑ i, μ i * w698263 U w v i
        = (∑ i, μ i * v i + ∑ i, μ i * w i) - U * ∑ i, μ i * ((v i + w i) / U) := by
      rw [w295094, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e, w026906 hU.ne', w724955, mul_comm]
  by_contra hS0
  exact w953384 (w854303 hU.ne' ((mul_eq_right₀ hS0).mp hshift.symm))

private noncomputable def w977007 (U : ℕ) (c : ι → ℝ) (v : ι → ℤ) (i : ι) : ℂ :=
  exp (↑(2 * π * ((v i : ℝ) / U - c i)) * I)

private theorem w236794 (U : ℕ) (c : ι → ℝ) (v μ : ι → ℤ) :
    ∏ i, w977007 U c v i ^ μ i
      = w774099 U (∑ i, μ i * v i) * exp (-(2 * π * I * ∑ i, (μ i : ℂ) * c i)) := by
  simp only [w977007, ← exp_int_mul, ← exp_sum, w774099, ← exp_add]
  congr 1
  push_cast
  simp only [mul_sum, sum_div, ← sum_neg_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

private theorem w762069 {α : Type} (hU : 0 < U)
    (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ) (w637352 : w473657 Λ U B) (c : ι → ℝ)
    (T : ι → Finset α) (a : ι → α → ℂ) (d : α → ℤ) (hd : ∀ i, ∀ p ∈ T i, |d p| ≤ B) :
    ∑ v ∈ w488119 Λ U, ∏ i, ∑ p ∈ T i, a i p * w977007 U c v i ^ d p
      = #(w488119 Λ U) * ∏ i, ∑ p ∈ T i, if d p = 0 then a i p else 0 := by
  classical
  simp_rw [prod_univ_sum, prod_mul_distrib]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [← mul_sum, prod_ite_zero, mul_comm]
  have hx' : ∀ i, |d (x i)| ≤ B := fun i => hd i _ (Fintype.mem_piFinset.mp hx i)
  by_cases h : ∀ i ∈ univ, d (x i) = 0
  · simp [h]
  · obtain ⟨w, hw, hnd⟩ : ∃ w ∈ Λ, ¬ (U : ℤ) ∣ ∑ i, d (x i) * w i := by
      by_contra hcon
      push Not at hcon
      exact h fun i _ => congrFun (w637352 _ hx' hcon) i
    simp only [h, ↓reduceIte, mul_zero, w236794, ← sum_mul,
      w614546 hU hΛ _ w hw hnd, zero_mul]

omit [Fintype ι] in
private theorem w986202 (U : ℕ) (c : ι → ℝ) (v : ι → ℤ) (i : ι) :
    (starRingEnd ℂ) (w977007 U c v i) = (w977007 U c v i)⁻¹ := by
  rw [w977007, ← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg, exp_neg]

private def w687682 (p : ℕ × ℕ) : ℤ := p.1 - p.2

private theorem w499837 {w : ℂ} (hw : (starRingEnd ℂ) w = w⁻¹) (hw0 : w ≠ 0) (B : ℕ) :
    (normSq (∑ k ∈ range B, w ^ k) : ℂ) = ∑ p ∈ range B ×ˢ range B, w ^ w687682 p := by
  rw [← mul_conj, map_sum, sum_mul_sum, sum_product]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [map_pow, hw, w687682, zpow_sub₀ hw0, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]

private def w754792 (B : ℕ) : Finset (ℕ × ℕ) := {(0, 0), (B, 0), (0, B)}

private def w789032 (p : ℕ × ℕ) : ℂ := if p = (0, 0) then 2 else -1

private theorem w937260 {p : ℕ × ℕ} (hp : p ∈ range B ×ˢ range B ∨ p ∈ w754792 B) :
    |w687682 p| ≤ B := by
  simp only [w754792, mem_product, mem_range, mem_insert, mem_singleton] at hp
  rcases hp with hp | rfl | rfl | rfl <;> simp only [w687682] <;> rw [abs_le] <;> omega

private theorem w073116 {w : ℂ} (hw : (starRingEnd ℂ) w = w⁻¹) (hw0 : w ≠ 0)
    (hB : 0 < B) : ((normSq (∑ k ∈ range B, w ^ k) * normSq (1 - w) : ℝ) : ℂ)
      = ∑ p ∈ w754792 B, w789032 p * w ^ w687682 p := by
  have h1 : (∑ k ∈ range B, w ^ k) * (1 - w) = 1 - w ^ B := by
    linear_combination -geom_sum_mul w B
  have h2 : w ^ B * w⁻¹ ^ B = 1 := by rw [← mul_pow, mul_inv_cancel₀ hw0, one_pow]
  rw [← normSq_mul, h1, ← mul_conj, map_sub, map_one, map_pow, hw, w754792,
    sum_insert (by simp [hB.ne]), sum_insert (by simp [hB.ne, hB.ne']), sum_singleton]
  simp only [w789032, w687682, Nat.cast_zero, sub_zero, zero_sub, zpow_neg, zpow_natCast]
  simp [hB.ne']
  linear_combination h2

private theorem w592660 (B : ℕ) :
    (∑ p ∈ range B ×ˢ range B, if w687682 p = 0 then (1 : ℂ) else 0) = B := by
  rw [sum_product, sum_congr rfl (g := fun _ => (1 : ℂ))] <;> simp_all [w687682, sub_eq_zero]

private theorem w036313 (hB : 0 < B) :
    (∑ p ∈ w754792 B, if w687682 p = 0 then w789032 p else 0) = 2 := by
  rw [w754792, sum_insert (by simp [hB.ne]), sum_insert (by simp [hB.ne, hB.ne']), sum_singleton]
  simp [w789032, w687682, hB.ne']

private noncomputable def kernel (U B : ℕ) (c : ι → ℝ) (v : ι → ℤ) : ℝ :=
  ∏ i, normSq (∑ k ∈ range B, w977007 U c v i ^ k)

private theorem w176852 (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ)
    (w637352 : w473657 Λ U B) (c : ι → ℝ) :
    ∑ v ∈ w488119 Λ U, kernel U B c v = #(w488119 Λ U) * (B : ℝ) ^ Fintype.card ι := by
  have h := w762069 hU hΛ w637352 c (fun _ => range B ×ˢ range B)
    (fun _ _ => (1 : ℂ)) w687682 (fun _ _ hp => w937260 (.inl hp))
  simp only [one_mul, w592660, prod_const, card_univ] at h
  apply ofReal_injective
  push_cast [kernel]
  simp_rw [w499837 (w986202 U c _ _) (exp_ne_zero _)]
  exact h

private theorem w553114 (hU : 0 < U) (hB : 0 < B)
    (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ) (w637352 : w473657 Λ U B) (c : ι → ℝ) (j : ι) :
    B * ∑ v ∈ w488119 Λ U, kernel U B c v * normSq (1 - w977007 U c v j)
      = 2 * #(w488119 Λ U) * (B : ℝ) ^ Fintype.card ι := by
  classical
  let T : ι → Finset (ℕ × ℕ) := fun i => if i = j then w754792 B else range B ×ˢ range B
  let a : ι → ℕ × ℕ → ℂ := fun i p => if i = j then w789032 p else 1
  have h := w762069 hU hΛ w637352 c T a w687682 fun i p hp => by
    by_cases hij : i = j <;> simp only [T, hij, ↓reduceIte] at hp
    exacts [w937260 (.inr hp), w937260 (.inl hp)]
  have w220495 : ∀ v, ((kernel U B c v * normSq (1 - w977007 U c v j) : ℝ) : ℂ)
      = ∏ i, ∑ p ∈ T i, a i p * w977007 U c v i ^ w687682 p := by
    intro v
    rw [kernel, ← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase univ _ (mem_univ j),
      mul_right_comm]
    push_cast
    rw [← ofReal_mul, w073116 (w986202 U c _ _) (exp_ne_zero _) hB]
    congr 1
    · simp [T, a]
    · refine prod_congr rfl fun i hi => ?_
      simp [T, a, ne_of_mem_erase hi, w499837 (w986202 U c _ _) (exp_ne_zero _)]
  have hconst : ∀ i, (∑ p ∈ T i, if w687682 p = 0 then a i p else 0)
      = if i = j then 2 else (B : ℂ) := by
    intro i
    by_cases hij : i = j
    · simp [T, a, hij, w036313 hB]
    · simpa [T, a, hij] using w592660 B
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one.mpr (Fintype.card_pos_iff.mpr ⟨j⟩)
  apply ofReal_injective
  rw [ofReal_mul, ofReal_sum]
  simp_rw [w220495]
  rw [h, prod_congr rfl fun i _ => hconst i, ← mul_prod_erase univ _ (mem_univ j), ite_eq_left rfl,
    prod_congr rfl fun i hi => ite_eq_right (ne_of_mem_erase hi), prod_const, card_erase_of_mem
    (mem_univ j), card_univ, hm, Nat.add_sub_cancel]
  push_cast
  ring

private theorem w362022 (t : ℝ) :
    4 * |t - round t| ≤ ‖1 - exp (↑(2 * π * t) * I)‖ := by
  have e : (↑(2 * π * t) * I : ℂ)
      = I * ↑(2 * π * (t - round t)) + (round t : ℤ) * (2 * π * I) := by
    push_cast
    ring
  have h2 : 2 * π * (t - round t) / 2 = π * (t - round t) := by ring
  have hπ : |π * (t - round t)| = π * |t - round t| := by rw [abs_mul, abs_of_pos Real.pi_pos]
  have w841675 := Real.mul_abs_le_abs_sin (x := π * (t - round t))
    (by rw [hπ]; nlinarith [Real.pi_pos, abs_sub_round t])
  rw [hπ, ← mul_assoc, div_mul_cancel₀ _ Real.pi_pos.ne'] at w841675
  rw [e, exp_add, exp_int_mul_two_pi_mul_I, mul_one, norm_sub_rev, norm_exp_I_mul_ofReal_sub_one,
    h2, Real.norm_eq_abs, abs_mul, abs_two]
  linarith

private theorem w702772 {β : Type} (s : Finset β) (P f : β → ℝ) (t : ℝ)
    (hP : ∀ v ∈ s, 0 ≤ P v) (hpos : 0 < ∑ v ∈ s, P v)
    (h : ∑ v ∈ s, P v * f v ≤ t * ∑ v ∈ s, P v) : ∃ v ∈ s, f v ≤ t := by
  by_contra! hcon
  obtain ⟨v₀, hv₀, hP₀⟩ := exists_lt_of_sum_lt (s := s) (f := fun _ => (0 : ℝ))
    (g := P) (by simpa using hpos)
  have := sum_lt_sum (fun v w573381 => mul_le_mul_of_nonneg_left (hcon v w573381).le (hP v w573381))
    ⟨v₀, hv₀, mul_lt_mul_of_pos_left (hcon v₀ hv₀) hP₀⟩
  rw [← sum_mul, mul_comm] at this
  linarith

theorem w334263 : w873464 := by
  intro ι _ Λ U B hU hB hΛ w637352 c
  classical
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hN : 0 < #(w488119 Λ U) := card_pos.mpr ⟨0, by simp [w094646, hU, zero_mem]⟩
  have hK := w176852 hU hΛ w637352 c
  have hswap : ∑ v ∈ w488119 Λ U, kernel U B c v * ∑ j, normSq (1 - w977007 U c v j)
      = ∑ j, ∑ v ∈ w488119 Λ U, kernel U B c v * normSq (1 - w977007 U c v j) := by
    simp_rw [mul_sum]
    exact sum_comm
  obtain ⟨v, w573381, hle⟩ := w702772 (w488119 Λ U) (kernel U B c)
    (fun v => ∑ j, normSq (1 - w977007 U c v j)) (2 * Fintype.card ι / B)
    (fun v _ => prod_nonneg fun i _ => normSq_nonneg _) (by rw [hK]; positivity) <| by
      rw [hK, div_mul_eq_mul_div, le_div_iff₀ hB', mul_comm, hswap, mul_sum]
      simp only [w553114 hU hB hΛ w637352 c, sum_const, card_univ, nsmul_eq_mul]
      linarith
  rw [w094646] at w573381
  refine ⟨v - (U : ℤ) • fun i => round ((v i : ℝ) / U - c i), Λ.sub_mem w573381.2 (hΛ _), fun i => ?_⟩
  set s := (v i : ℝ) / U - c i - round ((v i : ℝ) / U - c i)
  have w306891 : 16 * s ^ 2 ≤ 2 * Fintype.card ι / B := by
    have h4 := w362022 ((v i : ℝ) / U - c i)
    have hi := single_le_sum (fun j _ => normSq_nonneg (1 - w977007 U c v j)) (mem_univ i)
    rw [w977007, normSq_eq_norm_sq] at hi
    nlinarith [abs_nonneg s, sq_abs s]
  have habs : |2 * s| ≤ √(Fintype.card ι / B) := by
    apply Real.abs_le_sqrt
    rw [le_div_iff₀ hB'] at w306891 ⊢
    nlinarith
  have hU' : (0 : ℝ) < U := by exact_mod_cast hU
  calc |((v - (U : ℤ) • fun i => round ((v i : ℝ) / U - c i)) i : ℝ) - U * c i|
      = U * |s| := by
        rw [← abs_of_pos hU', ← abs_mul, abs_of_pos hU']
        congr 1
        simp only [s, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        field_simp
        ring
    _ ≤ U * (√(Fintype.card ι / B) / 2) := by
        rw [abs_mul, abs_two] at habs
        gcongr
        linarith

end w403962
