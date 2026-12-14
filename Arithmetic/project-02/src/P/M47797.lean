module
public import P.M69999

@[expose] public section

noncomputable section
namespace w439130.w250134.w925180
open Polynomial
variable {T : Type*} [CommRing T] (Φ : w925180 T)

private theorem w551755 [Nontrivial T] {w : ℕ} {D : T[X]} (hm : D.Monic)
    (hD : D ∈ (Φ.w562024 w).F (w * D.natDegree) 0) (n : ℕ) :
    ∀ {a : ℤ} {b : ℕ} {N : T[X]}, N.degree < n → N ∈ (Φ.w562024 w).F a b →
      ∃ q r : T[X], q ∈ (Φ.w562024 w).F (a - w * D.natDegree) b ∧ r ∈ (Φ.w562024 w).F a b ∧
        r + D * q = N ∧ r.degree < D.degree := by
  induction n with
  | zero =>
    intro a b N hN hNF
    have h0 : N = 0 := by
      rw [← degree_eq_bot]
      exact WithBot.lt_coe_bot.mp hN
    subst h0
    exact ⟨0, 0, zero_mem _, zero_mem _, by simp, by
      rw [degree_zero, bot_lt_iff_ne_bot, Ne, degree_eq_bot]; exact hm.ne_zero⟩
  | succ n ih =>
    intro a b N hN hNF
    by_cases hlt : N.degree < D.degree
    · exact ⟨0, N, zero_mem _, hNF, by simp, hlt⟩
    rw [not_lt] at hlt
    have w595136 : N ≠ 0 := by
      rintro rfl
      simp [hm.ne_zero] at hlt
    have hmn : D.natDegree ≤ N.natDegree := natDegree_le_natDegree hlt
    set k := N.natDegree - D.natDegree with hk
    set P : T[X] := C N.leadingCoeff * X ^ k with hP
    have hlc : N.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr w595136
    have w224487 : P ∈ (Φ.w562024 w).F (a - w * D.natDegree) b := by
      have h1 := (Φ.w562024 w).mul_mem (Φ.w040966 w ((Φ.w123251.1 hNF) N.natDegree))
        ((Φ.w562024 w).v027533 (Φ.w435218 w) k)
      convert h1 using 2
      · rw [hk, Nat.cast_sub hmn]; ring
      · simp
    have w883164 : P * D ∈ (Φ.w562024 w).F a b := by
      convert (Φ.w562024 w).mul_mem w224487 hD using 2
      simp
    have w795580 : (P * D).degree = N.degree := by
      rw [hm.degree_mul, hP, degree_C_mul_X_pow k hlc, degree_eq_natDegree w595136,
        degree_eq_natDegree hm.ne_zero, hk]
      norm_cast
      omega
    have hsub : (N - P * D).degree < N.degree := by
      apply degree_sub_lt_left w795580.symm w595136
      rw [leadingCoeff_mul_monic hm, hP, leadingCoeff_C_mul_X_pow]
    have hle : N.degree ≤ n := by
      rw [degree_eq_natDegree w595136] at hN ⊢
      exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast hN)
    obtain ⟨q, r, hq, hr, hrq, hrd⟩ := ih (hsub.trans_le hle) (sub_mem hNF w883164)
    refine ⟨q + P, r, add_mem hq w224487, hr, ?_, hrd⟩
    rw [mul_add, ← add_assoc, hrq]
    ring

theorem w584967 {w : ℕ} {a : ℤ} {b : ℕ} {D N : T[X]} (hm : D.Monic)
    (hD : D ∈ (Φ.w562024 w).F (w * D.natDegree) 0) (hN : N ∈ (Φ.w562024 w).F a b) :
    N %ₘ D ∈ (Φ.w562024 w).F a b := by
  cases subsingleton_or_nontrivial T
  · rwa [Subsingleton.elim (N %ₘ D) N]
  have w795580 : N.degree < (N.natDegree + 1 : ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _)
  obtain ⟨q, r, -, hr, hrq, hrd⟩ := Φ.w551755 hm hD (N.natDegree + 1) w795580 hN
  rwa [(div_modByMonic_unique q r hm ⟨hrq, hrd⟩).2]

theorem w098066 {w : ℕ} {a : ℤ} {b : ℕ} {D N : T[X]} (hm : D.Monic)
    (hD : D ∈ (Φ.w562024 w).F (w * D.natDegree) 0) (hN : N ∈ (Φ.w562024 w).F a b) :
    N /ₘ D ∈ (Φ.w562024 w).F (a - w * D.natDegree) b := by
  cases subsingleton_or_nontrivial T
  · rw [Subsingleton.elim (N /ₘ D) 0]; exact zero_mem _
  have w795580 : N.degree < (N.natDegree + 1 : ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _)
  obtain ⟨q, r, hq, -, hrq, hrd⟩ := Φ.w551755 hm hD (N.natDegree + 1) w795580 hN
  rwa [(div_modByMonic_unique q r hm ⟨hrq, hrd⟩).1]

end w439130.w250134.w925180
