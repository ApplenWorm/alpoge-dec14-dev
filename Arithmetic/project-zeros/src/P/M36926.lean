module

public import P.M44361

@[expose] public section

open Finset Polynomial

namespace w357961.w266676

noncomputable def v757872 (D : ℕ) (a : ℚ) : ℚ[X] := ∑ i ∈ range (D + 1), C (a ^ i) * X ^ (D - i)

theorem w260815 {D : ℕ} (a : ℚ) {R : ℚ[X]} (hR : R.natDegree ≤ D) :
    (R * v757872 D a).coeff D = R.eval a := by
  rw [v757872, mul_sum, finset_sum_coeff, eval_eq_sum_range' (Nat.lt_succ_of_le hR)]
  refine sum_congr rfl fun i hi => ?_
  rw [← mul_assoc, coeff_mul_X_pow', if_pos (Nat.sub_le _ _),
    Nat.sub_sub_self (Nat.lt_succ_iff.mp (mem_range.mp hi)), coeff_mul_C]

variable {V : Type} [DecidableEq V] {M : ℕ}

noncomputable def v467792 (D : ℕ) (s₀ s : V) (j : Fin M) : ℚ[X] :=
  if s = s₀ then v757872 D (v272779 j) else w891608 j

theorem w407377 {S : Finset V} {s₀ : V} (h : s₀ ∈ S) (D : ℕ) (j : V → Fin M) :
    ∏ s ∈ S, v467792 D s₀ s (j s) = (∏ s ∈ S.erase s₀, w891608 (j s)) * v757872 D (v272779 (j s₀)) := by
  rw [← prod_erase_mul S _ h]
  congr 1
  · exact prod_congr rfl fun s hs => by rw [v467792, if_neg (ne_of_mem_erase hs)]
  · rw [v467792, if_pos rfl]

omit [DecidableEq V] in
theorem w385137 (S : Finset V) (j : V → Fin M) :
    (∏ s ∈ S, w891608 (j s)).natDegree ≤ S.card * M :=
  (natDegree_prod_le _ _).trans <|
    (sum_le_card_nsmul _ _ _ fun s _ => w424178 (j s)).trans_eq (smul_eq_mul _ _)

theorem w633808 {S : Finset V} {s₀ : V} (h : s₀ ∈ S) (j : V → Fin M) :
    (∏ s ∈ S, v467792 ((S.erase s₀).card * M) s₀ s (j s)).natDegree ≤
      2 * ((S.erase s₀).card * M) := by
  rw [w407377 h, two_mul, v757872]
  refine natDegree_mul_le.trans (add_le_add (w385137 _ j) ?_)
  exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)

theorem w762471 {S : Finset V} {s₀ : V} (h : s₀ ∈ S) (j : V → Fin M) :
    (∏ s ∈ S, v467792 ((S.erase s₀).card * M) s₀ s (j s)).coeff ((S.erase s₀).card * M) =
      if ∀ u ∈ S, ∀ v ∈ S, j u = j v then 1 else 0 := by
  rw [w407377 h, w260815 _ (w385137 _ j), eval_prod]
  simp_rw [w695692]
  rw [prod_ite_zero, prod_const_one]
  refine if_congr ⟨fun H u hu v w573381 => ?_, fun H s hs => H s (mem_of_mem_erase hs) s₀ h⟩ rfl rfl
  have key : ∀ w ∈ S, j w = j s₀ := fun w hw =>
    (eq_or_ne w s₀).elim (· ▸ rfl) fun e => H w (mem_erase.mpr ⟨e, hw⟩)
  rw [key u hu, key v w573381]

theorem w268921 {M D τ h w : ℕ} (hτ : τ ≤ M) (hh : h ≤ M) (hw : h + D = τ + w) :
    (((M - h) ^ 2 + τ * (M + 2 * D + (M - τ)) + 2 * (M - τ) * w : ℕ) : ℤ) =
      (2 * M * D + M ^ 2 : ℕ) + ((h : ℤ) - τ) ^ 2 := by
  zify [hτ, hh] at hw ⊢
  linear_combination (-2 * ((M : ℤ) - τ)) * hw

theorem w572821 {N τ : ℕ} (k a b m : ℕ) (Q : ℚ[X]) (hQ : τ + Q.natDegree < N) :
    ∑ ρ : Fin N, C ((w891608 ρ).coeff k) * X ^ a *
        (C (v272779 ρ ^ τ) * X ^ b * Q.comp (C (v272779 ρ) * X ^ m)) =
      ∑ w ∈ range (Q.natDegree + 1),
        if k = τ + w then C (Q.coeff w) * X ^ (a + b + m * w) else 0 := by
  simp_rw [comp, eval₂_eq_sum_range, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w hw => ?_
  trans ∑ ρ : Fin N, C ((w891608 ρ).coeff k * v272779 ρ ^ (τ + w)) * (C (Q.coeff w) * X ^ (a + b + m * w))
  · refine sum_congr rfl fun ρ _ => ?_
    simp only [mul_pow, ← C_pow, ← pow_mul, C_mul, pow_add]
    ring
  rw [← sum_mul, ← map_sum, w341239 (by have := mem_range.mp hw; omega)]
  split_ifs <;> simp

theorem w963588 {N M D τ h : ℕ} (hτ : τ ≤ M) (hh : h ≤ M) (Q : ℚ[X])
    (hQ : τ + Q.natDegree < N) {i : ℕ} (hi : i ≤ 2 * M * D + M ^ 2) :
    (∑ ρ : Fin N, C ((w891608 ρ).coeff (h + D)) * X ^ (M - h) ^ 2 *
        (C (v272779 ρ ^ τ) * X ^ (τ * (M + 2 * D + (M - τ))) *
          Q.comp (C (v272779 ρ) * X ^ (2 * (M - τ))))).coeff i =
      if i = 2 * M * D + M ^ 2 then if τ = h then Q.coeff D else 0 else 0 := by
  rw [w572821 _ _ _ _ Q hQ, finset_sum_coeff]
  by_cases w673009 : τ = h
  · subst h
    rw [if_pos rfl, sum_eq_single D]
    · have hE := w268921 hτ hh (w := D) rfl
      rw [sub_self, zero_pow two_ne_zero, add_zero, Nat.cast_inj] at hE
      rw [if_pos rfl, coeff_C_mul_X_pow, hE]
    · intro w _ hw
      rw [if_neg (by omega), coeff_zero]
    · intro hD
      rw [if_pos rfl, coeff_C_mul_X_pow,
        coeff_eq_zero_of_natDegree_lt (by simp at hD; omega), ite_self]
  · rw [if_neg w673009, ite_self]
    refine sum_eq_zero fun w _ => ?_
    split_ifs with hw
    · rw [coeff_C_mul_X_pow, if_neg]
      intro heq
      have h2 := w268921 hτ hh hw
      have hp : 0 < ((h : ℤ) - τ) ^ 2 :=
        sq_pos_iff.mpr (sub_ne_zero.mpr (by exact_mod_cast Ne.symm w673009))
      rw [← heq] at h2
      omega
    · exact coeff_zero i

end w357961.w266676
