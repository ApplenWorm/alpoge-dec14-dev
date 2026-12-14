module
public import P.M71243
public import P.M79224
public import P.M10417
public import P.M60464

@[expose] public section

noncomputable section

open w563048.V w655421 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [w523590 k K]

omit [IsAlgClosed k] [w523590 k K] in
private theorem w188603 {t : K} {ι : Type} {a : ι → k} (ha : Function.Injective a) (P : v921748 k K)
    {i j : ι} (hi : P.1 (t - algebraMap k K (a i)) < 1) (hj : P.1 (t - algebraMap k K (a j)) < 1) : i = j := by
  refine ha (sub_eq_zero.mp (by_contra fun hij => ?_))
  have h2 : algebraMap k K (a i - a j) = (t - algebraMap k K (a j)) - (t - algebraMap k K (a i)) := by
    rw [map_sub]; ring
  have h3 := lt_of_le_of_lt (Valuation.map_sub P.1 _ _) (max_lt hj hi)
  rw [← h2, P.2.2 _ hij] at h3
  exact lt_irrefl _ h3

omit [IsAlgClosed k] [w523590 k K] in
private theorem w245975 (P : v921748 k K) {t : K} {n : ℤ} (hn : 0 ≤ n) (ht : P.1 t ≤ WithZero.exp n)
    {E : k[X]} {p : ℕ} (hE : E.natDegree ≤ p) : P.1 (aeval t E) ≤ WithZero.exp (p * n) := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hE)]
  refine P.1.map_sum_le fun i hi => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  refine (mul_le_of_le_one_left' (w425345 P _)).trans ((pow_le_pow_left₀ zero_le ht i).trans ?_)
  rw [← WithZero.exp_nsmul, WithZero.exp_le_exp, nsmul_eq_mul]
  have hip : (i : ℤ) ≤ p := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  exact mul_le_mul_of_nonneg_right hip hn

theorem w609803.w565711.w850859 {σ : v088177} {β : w609803 σ} {ξ : K} {sec : σ.w380327 → K}
    {π : k[X]} {a : Fin β.r → k} (h : β.w565711 ξ sec π a) (hξ : w903725 k ξ) (hd : (β.d : k) ≠ 0) {p : ℕ}
    {f : K} (hf : f ∈ w943667 k ξ (p + 1)) {E : k[X]} (hE : E.natDegree ≤ p) :
    ∑ i, w081683 k (aeval ξ π) (w222366 (aeval ξ π) (a i)
      (f / w093574 k ξ (aeval ξ π) ^ (p + 1) * aeval (aeval ξ π) E)) = 0 := by
  classical
  set t := aeval ξ π with w467053
  have ht : w903725 k t := h.w346957
  have hD : w093574 k ξ t ≠ 0 := (w646193 hξ).1 ht
  have w846707 : ∀ c : k, t - algebraMap k K c ≠ 0 := fun c e =>
    ht.1 (by rw [sub_eq_zero.1 e]; exact isAlgebraic_algebraMap c)
  have w448513 : ∀ P : v921748 k K, w963748 k t P = w963748 k ξ P + P.v121985 (w093574 k ξ t) := fun P => by
    have := congrArg (fun D : w385141 k K => D P) (w101210 hξ ht)
    simpa only [Finsupp.add_apply, w042603] using this
  have hf' : f ∈ w169090 (((p + 1 : ℕ) : ℤ) • w963748 k ξ) := hf
  have hq : ∀ P : v921748 k K, P.1 (f / w093574 k ξ t ^ (p + 1)) ≤ WithZero.exp (((p : ℤ) + 1) * w963748 k t P) := by
    intro P
    rcases eq_or_ne f 0 with rfl | w029106
    · simp
    have w462571 : (w093574 k ξ t ^ (p + 1))⁻¹ = w093574 k ξ t ^ (-((p + 1 : ℕ) : ℤ)) := by
      rw [zpow_neg, zpow_natCast]
    have w713276 : (w093574 k ξ t ^ (p + 1))⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hD)
    have w472461 : P.v121985 (f / w093574 k ξ t ^ (p + 1)) = P.v121985 f - ((p : ℤ) + 1) * P.v121985 (w093574 k ξ t) := by
      rw [div_eq_mul_inv, P.v232594 w029106 w713276, w462571, P.w674486]; push_cast; ring
    have hfP := (w904456 w029106).1 hf' P
    simp only [Finsupp.smul_apply, smul_eq_mul] at hfP
    push_cast at hfP
    rw [P.w719894 (div_ne_zero w029106 (pow_ne_zero _ hD)), WithZero.exp_le_exp, w472461, w448513 P]
    nlinarith [hfP]
  set g := f / w093574 k ξ t ^ (p + 1) * aeval t E with w697879
  have w363801 : ∀ P : v921748 k K, (∀ i, ¬P.1 (t - algebraMap k K (a i)) < 1) →
      P.1 g ≤ WithZero.exp (w963748 k t P) := by
    intro P hP
    rw [w697879, map_mul]
    by_cases w202950 : P.1 ξ ≤ 1
    · have h0 : w963748 k t P = 0 := by rw [w038727 ht]; exact h.w595605 P w202950 hP
      have w400209 : P.1 (aeval t E) ≤ 1 := w814209 P (w814209 P w202950 π) E
      have w681560 := hq P
      rw [h0, mul_zero, WithZero.exp_zero] at w681560
      rw [h0, WithZero.exp_zero]
      exact mul_le_one' w681560 w400209
    · obtain ⟨-, w795580⟩ := h.infinity P w202950
      have htne : t ≠ 0 := fun e => ht.1 (e ▸ isAlgebraic_zero)
      have hn : ((P.v121985 t : ℤ) : k) ≠ 0 := by rw [w795580]; push_cast; exact neg_ne_zero.2 hd
      have hW : w963748 k t P = -(β.d : ℤ) - 1 := by
        rw [w038727 ht, w084503, (w603569 P htne hn).2, w795580]
      have w960514 : P.1 (aeval t E) ≤ WithZero.exp (p * (β.d : ℤ)) :=
        w245975 P (Int.natCast_nonneg _) (by rw [P.w719894 htne, w795580, neg_neg]) hE
      refine (mul_le_mul' (hq P) w960514).trans ?_
      rw [← WithZero.exp_add, WithZero.exp_le_exp, hW]
      nlinarith [Int.natCast_nonneg p]
  have hmem : ∀ i, w222366 t (a i) g ∈ w365380 k K := fun i =>
    w929163 ((v926655 (w846707 (a i))).subset fun P hP => by
      simp only [Set.mem_ofPred_eq] at hP ⊢
      intro h1
      apply hP
      simp only [w222366, h1, lt_irrefl, ↓reduceIte, map_zero, zero_le])
  have hsum : (∑ i, w222366 t (a i) g) ∈ w365380 k K := Submodule.sum_mem _ fun i _ => hmem i
  have w220781 : ((fun _ => g) - ∑ i, w222366 t (a i) g) ∈ w691908 (w963748 k t) := by
    show ∀ P, _
    intro P
    simp only [Pi.sub_apply, Finset.sum_apply]
    by_cases hP : ∃ i, P.1 (t - algebraMap k K (a i)) < 1
    · obtain ⟨i, hi⟩ := hP
      rw [Finset.sum_eq_single i (fun j _ hji => by
          simp only [w222366, show ¬P.1 (t - algebraMap k K (a j)) < 1 from
            fun hj => hji (w188603 h.injective P hj hi), ↓reduceIte])
        (fun hi' => absurd (Finset.mem_univ i) hi')]
      simp only [w222366, hi, ↓reduceIte, sub_self, map_zero, zero_le]
    · rw [not_exists] at hP
      rw [Finset.sum_eq_zero fun i _ => by simp only [w222366, hP i, ↓reduceIte], sub_zero]
      exact w363801 P hP
  have key := w020672 ht (w726293 g) hsum
  rw [w333774 ht w220781, w196726 ht] at key
  rw [← w283468 ht _ fun i _ => hmem i]
  linear_combination key

end w439130.w250134
