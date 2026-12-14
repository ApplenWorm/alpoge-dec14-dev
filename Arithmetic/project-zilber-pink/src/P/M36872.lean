import Mathlib
import P.M98554

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.w556726.w772494

open Polynomial

noncomputable section

theorem w363986 (L : PeriodPair) (m n : ℤ) (h : (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂ = 0) :
    m = 0 ∧ n = 0 := by
  have := LinearIndependent.pair_iff.mp L.indep (m : ℝ) (n : ℝ)
    (by simpa [Complex.real_smul] using h)
  exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩

theorem w026040 (L : PeriodPair) : L.ω₁ ≠ 0 := by
  intro h
  have := w363986 L 1 0 (by simp [h])
  exact one_ne_zero this.1

theorem w767905 (L : PeriodPair) : L.ω₂ ≠ 0 := by
  intro h
  have := w363986 L 0 1 (by simp [h])
  exact one_ne_zero this.2

theorem w817366 (L L' : PeriodPair) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (h0 : L.ω₁ = (M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂)
    (h1 : L.ω₂ = (M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂) :
    ((M.det : ℤ) : ℂ) * L'.ω₁ = (M 1 1 : ℂ) * L.ω₁ - (M 0 1 : ℂ) * L.ω₂ ∧
      ((M.det : ℤ) : ℂ) * L'.ω₂ = -(M 1 0 : ℂ) * L.ω₁ + (M 0 0 : ℂ) * L.ω₂ := by
  rw [Matrix.det_fin_two]
  push_cast
  constructor
  · rw [h0, h1]; ring
  · rw [h0, h1]; ring

theorem w783438 (L L' : PeriodPair) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (h0 : L.ω₁ = (M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂)
    (h1 : L.ω₂ = (M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂) : M.det ≠ 0 := by
  intro hd
  obtain ⟨a1, a2⟩ := w817366 L L' M h0 h1
  rw [hd] at a1 a2
  push_cast at a1 a2
  obtain ⟨w341140, w704676⟩ := w363986 L (M 1 1) (-(M 0 1)) (by push_cast; linear_combination -a1)
  obtain ⟨w931234, w614099⟩ := w363986 L (-(M 1 0)) (M 0 0) (by push_cast; linear_combination -a2)
  have : L.ω₁ = 0 := by
    have ha : M 0 0 = 0 := w614099
    have hb : M 0 1 = 0 := by omega
    rw [h0, ha, hb]; simp
  exact w026040 L this

theorem w576069 (L L' : PeriodPair) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (h0 : L.ω₁ = (M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂)
    (h1 : L.ω₂ = (M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂) (k : ℤ) (hk : k ≠ 0)
    (N : Matrix (Fin 2) (Fin 2) ℤ) (hN : ∀ i j, M i j = k * N i j) :
    ∀ w ∈ L'.lattice, ((k * N.det : ℤ) : ℂ) * w ∈ L.lattice := by
  obtain ⟨a1, a2⟩ := w817366 L L' M h0 h1
  have w557112 : M.det = k ^ 2 * N.det := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two, hN 0 0, hN 0 1, hN 1 0, hN 1 1]; ring
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  rw [w557112] at a1 a2
  simp only [hN] at a1 a2
  push_cast at a1 a2
  have w747348 : ((k * N.det : ℤ) : ℂ) * L'.ω₁ = (N 1 1 : ℂ) * L.ω₁ - (N 0 1 : ℂ) * L.ω₂ := by
    apply mul_left_cancel₀ hk'; push_cast; linear_combination a1
  have w583709 : ((k * N.det : ℤ) : ℂ) * L'.ω₂ = -(N 1 0 : ℂ) * L.ω₁ + (N 0 0 : ℂ) * L.ω₂ := by
    apply mul_left_cancel₀ hk'; push_cast; linear_combination a2
  generalize ((k * N.det : ℤ) : ℂ) = c at w747348 w583709 ⊢
  intro w hw
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hw
  rw [PeriodPair.mem_lattice]
  refine ⟨m * N 1 1 - n * N 1 0, -(m * N 0 1) + n * N 0 0, ?_⟩
  push_cast
  linear_combination (-(m : ℂ)) * w747348 - (n : ℂ) * w583709

theorem w221766 (L L' : PeriodPair) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (h0 : L.ω₁ = (M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂)
    (h1 : L.ω₂ = (M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂)
    (hw : ∃ w ∈ L'.lattice, ∀ k : ℕ, 0 < k → (k : ℂ) * w ∈ L.lattice → M.det.natAbs ≤ k) :
    ∀ k : ℕ, (∀ i j, (k : ℤ) ∣ M i j) → k = 1 := by
  intro k hk
  have hd := w783438 L L' M h0 h1
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin 2) (Fin 2) ℤ, ∀ i j, M i j = (k : ℤ) * N i j :=
    ⟨fun i j => (hk i j).choose, fun i j => (hk i j).choose_spec⟩
  have w532320 : k ≠ 0 := by
    rintro rfl
    apply hd
    have : M = 0 := by ext i j; simp [hN i j]
    simp [this]
  obtain ⟨w, w188908, w159613⟩ := hw
  have w557112 : M.det = (k : ℤ) ^ 2 * N.det := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two, hN 0 0, hN 0 1, hN 1 0, hN 1 1]; ring
  have w595136 : N.det ≠ 0 := by rintro h; rw [h] at w557112; simp at w557112; exact hd w557112
  have hmem := w576069 L L' M h0 h1 k (by exact_mod_cast w532320) N hN w w188908
  set m : ℕ := ((k : ℤ) * N.det).natAbs with hm
  have hm0 : 0 < m := by
    rw [hm]; exact Int.natAbs_pos.mpr (mul_ne_zero (by exact_mod_cast w532320) w595136)
  have w799507 : (m : ℂ) * w ∈ L.lattice := by
    rcases Int.natAbs_eq ((k : ℤ) * N.det) with h | h
    · have : ((m : ℤ) : ℂ) = (((k : ℤ) * N.det : ℤ) : ℂ) := by rw [hm, ← h]
      rw [← Int.cast_natCast, this]; exact hmem
    · have : ((m : ℤ) : ℂ) = -(((k : ℤ) * N.det : ℤ) : ℂ) := by
        rw [hm]; nth_rewrite 2 [h]; push_cast; ring
      rw [← Int.cast_natCast, this, neg_mul]; exact L.lattice.neg_mem hmem
  have hle := w159613 m hm0 w799507
  rw [w557112, hm, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow] at hle
  simp only [Int.natAbs_natCast] at hle
  have hN1 : 1 ≤ N.det.natAbs := Int.natAbs_pos.mpr w595136
  have : k ^ 2 * N.det.natAbs ≤ k * N.det.natAbs := hle
  have w578897 : k ≤ 1 := by
    by_contra hc
    push Not at hc
    have : k * N.det.natAbs < k ^ 2 * N.det.natAbs := by
      apply Nat.mul_lt_mul_of_pos_right _ (by omega)
      nlinarith
    omega
  omega

theorem w037934 (L : PeriodPair) (β : ℂ) (h : ∀ z ∈ L.lattice, β * z ∈ L.lattice) : IsIntegral ℤ β := by
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp (h _ L.ω₁_mem_lattice)
  obtain ⟨c, e, hce⟩ := PeriodPair.mem_lattice.mp (h _ L.ω₂_mem_lattice)
  have key : ((β - a) * (β - e) - b * c) * L.ω₁ = 0 := by
    linear_combination (-(β - (e : ℂ))) * hab - (b : ℂ) * hce
  have hq : (β - a) * (β - e) - b * c = 0 := by
    rcases mul_eq_zero.mp key with h | h
    · exact h
    · exact absurd h (w026040 L)
  refine ⟨X ^ 2 - C (a + e) * X + C (a * e - b * c), ?_, ?_⟩
  · monicity!
  · simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
    push_cast
    linear_combination hq

end

end w733392.w556726.w772494

namespace w733392.w556726

theorem w866937 : w733392.w556726.U.w223738 := by
  intro L L' M h0 h1 hw
  exact w772494.w221766 L L' M h0 h1 hw

theorem w349532 : w733392.w556726.U.w464547 := by
  intro L β h
  exact w772494.w037934 L β h

end w733392.w556726

