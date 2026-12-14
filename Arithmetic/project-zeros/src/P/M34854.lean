module

public import P.M51817

@[expose] public section

noncomputable section
open scoped BigOperators

namespace w920300.v349236.w785909.v776857

open w357961 w357961.w080701 w883580.Field w920300.v349236.w785909

variable (S : w923560)

theorem w086207 : 0 < S.P := by
  have := S.w538069
  omega

theorem w287948 (j : ℕ) : S.N j = S.P * S.w997774 j := by
  obtain ⟨r', hr⟩ : ∃ r', S.r = r' + 1 := ⟨S.r - 1, by have := S.w879364; omega⟩
  simp only [w923560.N, w923560.w997774, w923560.Ω, hr, Nat.add_sub_cancel]
  ring

theorem w747782 (j : ℕ) (hj : j < S.r) : S.N j = S.P * S.P ^ S.υ * S.N (j + 1) := by
  have h : S.r - j = (S.r - (j + 1)) + 1 := by omega
  simp only [w923560.N, h]
  ring

theorem w410180 : S.N 0 = S.Ω * S.w211167 := by
  simp [w923560.N, w923560.w211167]

theorem w136500 (j : ℕ) (a T : ℤ) : v219170 S.P j a T % S.P = T % S.P := by
  unfold v219170
  split_ifs
  · have h := (Int.mod_modEq (T + a % S.P) S.P).sub_right (a % S.P)
    simp only [add_sub_cancel_right] at h
    exact h
  · have h := (Int.mod_modEq (a % S.P - T) S.P).sub_left (a % S.P)
    simp only [sub_sub_cancel] at h
    exact h

theorem w624651 {P q r : ℤ} (hP : 0 < P) (h0 : 0 ≤ r) (h1 : r < P) : (P * q + r) / P = q := by
  rw [add_comm, Int.add_mul_ediv_left _ _ hP.ne', Int.ediv_eq_zero_of_lt h0 h1, zero_add]

theorem w275311 (j : ℕ) (a T : ℤ) : (a + w524161 j * v219170 S.P j a T) / S.P = a / S.P := by
  have hP : (0 : ℤ) < S.P := by exact_mod_cast w086207 S
  have ha := Int.emod_def a S.P
  unfold v219170 w524161
  split_ifs with hj
  · rw [hj.neg_one_pow, one_mul]
    have e : a + ((T + a % S.P) % S.P - a % S.P) = S.P * (a / S.P) + (T + a % S.P) % S.P := by
      linarith
    rw [e, w624651 hP (Int.emod_nonneg _ hP.ne') (Int.emod_lt_of_pos _ hP)]
  · rw [(Nat.not_even_iff_odd.1 hj).neg_one_pow]
    have e : a + -1 * (a % S.P - (a % S.P - T) % S.P) = S.P * (a / S.P) + (a % S.P - T) % S.P := by
      linarith
    rw [e, w624651 hP (Int.emod_nonneg _ hP.ne') (Int.emod_lt_of_pos _ hP)]

theorem w824407 (j : ℕ) (a T : ℤ) : |v219170 S.P j a T| < S.P := by
  have hP : (0 : ℤ) < S.P := by exact_mod_cast w086207 S
  unfold v219170
  rw [abs_lt]
  split_ifs
  · have h1 := Int.emod_nonneg (T + a % S.P) hP.ne'
    have h2 := Int.emod_lt_of_pos (T + a % S.P) hP
    have h3 := Int.emod_nonneg a hP.ne'
    have h4 := Int.emod_lt_of_pos a hP
    constructor <;> linarith
  · have h1 := Int.emod_nonneg (a % S.P - T) hP.ne'
    have h2 := Int.emod_lt_of_pos (a % S.P - T) hP
    have h3 := Int.emod_nonneg a hP.ne'
    have h4 := Int.emod_lt_of_pos a hP
    constructor <;> linarith

variable {S} {D : Type} [Fintype D] [DecidableEq D] (L : w673210 S D)

theorem w852530 (j : ℕ) (ω : w131897) (c : D) : |L.T j ω c| ≤ S.Ω := by
  have hP : (0 : ℤ) < S.P := by exact_mod_cast w086207 S
  have w976298 : (1 : ℤ) ≤ S.Ω := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne S.Ω)
  induction j with
  | zero =>
    simp only [w673210.T]
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast (ZMod.val_lt (L.w110366 ω c)).le
  | succ j ih =>
    simp only [w673210.T]
    set t := v219170 S.P j (L.w627666 j ω c) (L.T j ω c)
    have hd : (S.P : ℤ) ∣ L.T j ω c - t := by
      refine Int.dvd_of_emod_eq_zero ?_
      rw [Int.sub_emod, w136500, sub_self, Int.zero_emod]
    obtain ⟨q, hq⟩ := hd
    rw [hq, Int.mul_ediv_cancel_left _ hP.ne']
    have ht : |t| < S.P := w824407 S j (L.w627666 j ω c) (L.T j ω c)
    have h1 : |(S.P : ℤ) * q| ≤ S.Ω + S.P - 1 := by
      rw [← hq]
      have := abs_sub (L.T j ω c) t
      omega
    rw [abs_mul, abs_of_pos hP] at h1
    nlinarith [abs_nonneg q]

theorem w913647 (j : ℕ) (ω : w131897) : w249855 S.P (L.X' j ω) = L.δ j ω := by
  have hdvd : S.P ∣ S.N j := ⟨S.w997774 j, w287948 S j⟩
  funext c
  simp only [w249855, w673210.X', w673210.δ, w673210.X]
  rw [← ZMod.cast_eq_val, ZMod.cast_add hdvd, ZMod.cast_mul hdvd, ZMod.cast_natCast hdvd,
    ZMod.cast_intCast hdvd, ZMod.natCast_self, zero_mul, add_zero]

theorem w943960 : w704569 (fun ω (j : Fin S.r) => L.H j ω) (fun ω => (L.V ω, L.A ω)) := by
  intro ω ω' h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hV, hA⟩ := h
  funext j c
  simp only [w673210.H, w673210.w627666, hV, hA]

end w920300.v349236.w785909.v776857
