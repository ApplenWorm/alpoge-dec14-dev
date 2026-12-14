import P.M02387
import P.M77648
import P.M79497
import P.M96097
import P.M83681
import P.M39125
import P.M99687
import P.M80029

noncomputable section
namespace w403962.w180618
open w439130
open D

section w075803
variable {F : Type} [Field F] [NumberField F]

private theorem w552000 (x : F) : 0 ≤ w351061.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem w658758 : w351061.ht (1 : F) = 0 := by
  rw [w351061.ht, Height.logHeight₁_one, zero_div]

private theorem w229109 (n : ℕ) : w351061.ht (n : F) ≤ n := by
  have h := w897473.w041655 (0 : F) n
  have h0 : w351061.ht (0 : F) = 0 := by rw [w351061.ht, Height.logHeight₁_zero, zero_div]
  rw [zero_add, h0, zero_add] at h
  have hl : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

private theorem w834171 {σ : Type} (c : F) : v088786 (MvPolynomial.C c : MvPolynomial σ F) ≤
    w351061.ht c := by
  classical
  unfold v088786
  by_cases hc : c = 0
  · subst hc
    simp [w552000]
  · simp [MvPolynomial.support_C, hc]

private theorem w893037 {σ : Type} (P : MvPolynomial σ F) : 0 ≤ v088786 P :=
  Finset.sum_nonneg fun _ _ => w552000 _

end w075803

theorem w836797 : w479620 (fun N => 100 * (N + 1) ^ 6) := by
  intro N F _ _ hN G hS
  have w736210 : G ≠ 0 := by
    rintro rfl
    obtain ⟨i, hi⟩ := hS.2 (fun _ => 1) fun h => one_ne_zero (congrFun h 0)
    simp at hi
  obtain ⟨u, v, hu, w573381, hc⟩ := w683542.w060488 hS.1 w736210
  obtain ⟨j, hj, hR⟩ := w683542.w053365 hN hS hc
  have hH := w683542.w593523 (F := F) hS.1 hu w573381
  have hA := w893037 G
  set A := v088786 G with w948971
  set Q : ℝ := ((N : ℝ) + 1) ^ 6 with w880091
  have w146387 : (1 : ℝ) ≤ Q := one_le_pow₀ (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have w376242 : ((N : ℝ) + 1) ^ 2 ≤ Q := pow_le_pow_right₀ hN1 (by norm_num)
  have w853793 : ((N : ℝ) + 1) ^ 3 ≤ Q := pow_le_pow_right₀ hN1 (by norm_num)
  have w556976 : 0 ≤ Q * A := mul_nonneg (by linarith) hA
  refine ⟨w683542.w043798 G u v, 1, j, MvPolynomial.C ((j : F) ^ 2),
    ⟨le_rfl, by omega, w683542.w616339 hS.1 hc, MvPolynomial.isHomogeneous_C _ _,
      w683542.w712710 hS hc, hR⟩, ?_, ?_⟩
  · have hj1 : (j : ℝ) ≤ 2 * Q := by
      have : j ≤ 2 * (N + 1) ^ 6 :=
        hj.trans (Nat.mul_le_mul_left 2 ((Nat.pow_le_pow_left (Nat.le_succ N) 3).trans
          (Nat.pow_le_pow_right (Nat.succ_pos N) (by norm_num))))
      rw [w880091]
      exact_mod_cast this
    have hj2 : ((j ^ 2 : ℕ) : ℝ) ≤ 4 * Q := by
      have : j ^ 2 ≤ 4 * (N + 1) ^ 6 := by
        calc j ^ 2 ≤ (2 * N ^ 3) ^ 2 := Nat.pow_le_pow_left hj 2
          _ = 4 * N ^ 6 := by ring
          _ ≤ 4 * (N + 1) ^ 6 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.le_succ N) 6)
      rw [w880091]
      exact_mod_cast this
    have h3 := w229109 (F := F) j
    have h4 : v088786 (MvPolynomial.C ((j : F) ^ 2) : w387038 F) ≤ ((j ^ 2 : ℕ) : ℝ) := by
      refine (w834171 _).trans ?_
      have := w229109 (F := F) (j ^ 2)
      rwa [Nat.cast_pow] at this
    rw [w658758]
    push_cast
    nlinarith
  · intro P _ hPG i k hi
    push_cast
    rcases w683542.w035785 hS.1 hu w573381 hc hPG hi with h | ⟨s, t, hst, h⟩
    · left
      nlinarith
    · right
      refine ⟨s, t, hst, ?_⟩
      have hT := w552000 t
      have h5 : 3 * ((N : ℝ) + 1) ^ 3 * (1 + w351061.ht t) ≤ 3 * Q * (1 + w351061.ht t) := by
        gcongr
      have w869645 : 0 ≤ Q * w351061.ht t := mul_nonneg (by linarith) hT
      nlinarith

end w403962.w180618
