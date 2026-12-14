module

public import P.M44361

@[expose] public section

open Finset Polynomial

namespace w357961.w266676

noncomputable def v757872 (D : ℕ) (a : ℚ) : ℚ[X] := ∑ i ∈ range (D + 1), C (a ^ i) * X ^ (D - i)

theorem w821412 (D : ℕ) (a : ℚ) : (v757872 D a).natDegree ≤ D :=
  natDegree_sum_le_of_forall_le _ _ fun _ _ => (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)

theorem w260815 {D : ℕ} (a : ℚ) {R : ℚ[X]} (hR : R.natDegree ≤ D) : (R * v757872 D a).coeff D = R.eval a := by
  rw [v757872, mul_sum, finsetSum_coeff, eval_eq_sum_range' (Nat.lt_succ_of_le hR)]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ D := Nat.lt_succ_iff.1 (mem_range.1 hi)
  rw [← mul_assoc, coeff_mul_X_pow', ite_eq_left (Nat.sub_le _ _), coeff_mul_C, Nat.sub_sub_self hi']

variable {V : Type} [DecidableEq V] {M : ℕ}

noncomputable def v467792 (D : ℕ) (s₀ s : V) (j : Fin M) : ℚ[X] := if s = s₀ then v757872 D (v272779 j) else w891608 j

theorem w407377 {S : Finset V} {s₀ : V} (h : s₀ ∈ S) (D : ℕ) (j : V → Fin M) :
    ∏ s ∈ S, v467792 D s₀ s (j s) = (∏ s ∈ S.erase s₀, w891608 (j s)) * v757872 D (v272779 (j s₀)) := by
  rw [← prod_erase_mul _ _ h, v467792, ite_eq_left rfl]
  congr 1
  exact prod_congr rfl fun s hs => ite_eq_right (ne_of_mem_erase hs)

omit [DecidableEq V] in
theorem w385137 (S : Finset V) (j : V → Fin M) : (∏ s ∈ S, w891608 (j s)).natDegree ≤ S.card * M :=
  (natDegree_prod_le _ _).trans ((sum_le_sum fun _ _ => w424178 _).trans (by simp))

theorem w633808 {S : Finset V} {s₀ : V} (h : s₀ ∈ S) (j : V → Fin M) :
    (∏ s ∈ S, v467792 ((S.erase s₀).card * M) s₀ s (j s)).natDegree ≤ 2 * ((S.erase s₀).card * M) := by
  rw [w407377 h, two_mul]
  exact natDegree_mul_le.trans (add_le_add (w385137 _ _) (w821412 _ _))

theorem w762471 {S : Finset V} {s₀ : V} (h : s₀ ∈ S) (j : V → Fin M) :
    (∏ s ∈ S, v467792 ((S.erase s₀).card * M) s₀ s (j s)).coeff ((S.erase s₀).card * M) =
      if ∀ u ∈ S, ∀ v ∈ S, j u = j v then 1 else 0 := by
  rw [w407377 h, w260815 _ (w385137 _ _), eval_prod]
  simp only [w695692, prod_ite_zero, prod_const_one]
  refine if_congr ⟨fun H => ?_, fun H s hs => H s (mem_of_mem_erase hs) s₀ h⟩ rfl rfl
  have H' : ∀ s ∈ S, j s = j s₀ := fun s hs => by
    by_cases e : s = s₀
    · rw [e]
    · exact H s (mem_erase.2 ⟨e, hs⟩)
  exact fun u hu v w573381 => (H' u hu).trans (H' v w573381).symm

theorem w268921 {M D τ h w : ℕ} (hτ : τ ≤ M) (hh : h ≤ M) (hw : h + D = τ + w) :
    (((M - h) ^ 2 + τ * (M + 2 * D + (M - τ)) + 2 * (M - τ) * w : ℕ) : ℤ) =
      (2 * M * D + M ^ 2 : ℕ) + ((h : ℤ) - τ) ^ 2 := by
  have hw' : (w : ℤ) = h + D - τ := by omega
  push_cast [Nat.cast_sub hτ, Nat.cast_sub hh]
  rw [hw']
  ring

theorem w572821 {N τ : ℕ} (k a b m : ℕ) (Q : ℚ[X]) (hQ : τ + Q.natDegree < N) :
    ∑ ρ : Fin N, C ((w891608 ρ).coeff k) * X ^ a * (C (v272779 ρ ^ τ) * X ^ b * Q.comp (C (v272779 ρ) * X ^ m)) =
      ∑ w ∈ range (Q.natDegree + 1), if k = τ + w then C (Q.coeff w) * X ^ (a + b + m * w) else 0 := by
  simp only [comp_eq_sum_left, sum_over_range Q (f := fun e a => C a * _ ^ e) (by simp), mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w hw => ?_
  have hw' : τ + w < N := by have := mem_range.1 hw; omega
  have key := congrArg (fun r : ℚ => C r * (C (Q.coeff w) * X ^ (a + b + m * w))) (w341239 hw' k)
  simp only [map_sum, sum_mul, apply_ite C, ite_mul, map_one, map_zero, one_mul, zero_mul] at key
  rw [← key]
  refine sum_congr rfl fun ρ _ => ?_
  simp only [map_mul, map_pow, mul_pow, pow_add, ← pow_mul]
  ring

theorem w963588 {N M D τ h : ℕ} (hτ : τ ≤ M) (hh : h ≤ M) (Q : ℚ[X]) (hQ : τ + Q.natDegree < N) {i : ℕ}
    (hi : i ≤ 2 * M * D + M ^ 2) :
    (∑ ρ : Fin N, C ((w891608 ρ).coeff (h + D)) * X ^ (M - h) ^ 2 *
        (C (v272779 ρ ^ τ) * X ^ (τ * (M + 2 * D + (M - τ))) * Q.comp (C (v272779 ρ) * X ^ (2 * (M - τ))))).coeff i =
      if i = 2 * M * D + M ^ 2 then if τ = h then Q.coeff D else 0 else 0 := by
  rw [w572821 _ _ _ _ Q hQ, finsetSum_coeff]
  by_cases e : τ = h
  · subst e
    have hE := w268921 hτ hτ (rfl : τ + D = τ + D)
    rw [sub_self, zero_pow two_ne_zero, add_zero, Nat.cast_inj] at hE
    rw [sum_eq_single D, ite_eq_left rfl, ite_eq_left rfl, hE, coeff_C_mul_X_pow]
    · intro w _ hw
      rw [ite_eq_right (by omega), coeff_zero]
    · intro hD
      rw [ite_eq_left rfl, coeff_eq_zero_of_natDegree_lt (p := Q) (by simpa using hD)]
      simp
  · rw [ite_eq_right e, ite_self]
    refine sum_eq_zero fun w _ => ?_
    split_ifs with hw
    · have hE := w268921 hτ hh hw
      have hpos : 0 < ((h : ℤ) - τ) ^ 2 := sq_pos_of_ne_zero (by omega)
      rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
    · exact coeff_zero _

end w357961.w266676
