module
public import P.M22568

public section

noncomputable section

namespace w387988

open Real

private theorem w723861 (α β : ℝ) (hβ : β ≠ 0) :
    ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧ ((m : ℝ) + n * α) ^ 2 + (n * β) ^ 2 ≤ 2 * |β| := by
  have hb : 0 < |β| := abs_pos.mpr hβ
  rcases le_or_gt 1 |β| with h1 | h1
  · exact ⟨1, 0, Or.inl one_ne_zero, by norm_num; linarith⟩
  set s := √|β| with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hb
  have hss : s ^ 2 = |β| := Real.sq_sqrt hb.le
  have hs1 : s < 1 := by
    rw [hs, Real.sqrt_lt' one_pos]; simpa using h1
  set Q : ℕ := ⌊s⁻¹⌋₊ with hQ
  have w332728 : 0 < Q := by
    rw [hQ, Nat.floor_pos]; exact (one_le_inv₀ hs0).mpr hs1.le
  have w227398 : (Q : ℝ) * s ≤ 1 := by
    have := Nat.floor_le (inv_nonneg.mpr hs0.le) (a := s⁻¹)
    rw [← hQ] at this
    calc (Q : ℝ) * s ≤ s⁻¹ * s := by gcongr
      _ = 1 := inv_mul_cancel₀ hs0.ne'
  have w486810 : 1 < ((Q : ℝ) + 1) * s := by
    have := Nat.lt_floor_add_one s⁻¹
    rw [← hQ] at this
    calc (1 : ℝ) = s⁻¹ * s := (inv_mul_cancel₀ hs0.ne').symm
      _ < ((Q : ℝ) + 1) * s := by gcongr
  obtain ⟨j, k, w532320, w699658, hjk⟩ := Real.exists_int_int_abs_mul_sub_le α w332728
  refine ⟨-j, k, Or.inr w532320.ne', ?_⟩
  have w146387 : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
  have w860464 : ((-j : ℤ) + (k : ℝ) * α) ^ 2 ≤ s ^ 2 := by
    have hlt : 1 / ((Q : ℝ) + 1) < s := by
      rw [div_lt_iff₀ w146387]; linarith
    have habs : |((-j : ℤ) : ℝ) + (k : ℝ) * α| ≤ s := by
      have : ((-j : ℤ) : ℝ) + (k : ℝ) * α = (k : ℝ) * α - j := by push_cast; ring
      rw [this]; linarith
    calc ((-j : ℤ) + (k : ℝ) * α) ^ 2 = |((-j : ℤ) : ℝ) + (k : ℝ) * α| ^ 2 := (sq_abs _).symm
      _ ≤ s ^ 2 := by gcongr
  have h2' : ((k : ℝ) * β) ^ 2 ≤ s ^ 2 := by
    have hk : (k : ℝ) ≤ Q := by exact_mod_cast w699658
    have w037248 : (0 : ℝ) ≤ k := by exact_mod_cast w532320.le
    have w777486 : (k : ℝ) * |β| ≤ s := by
      calc (k : ℝ) * |β| = (k : ℝ) * s * s := by rw [mul_assoc, ← sq, hss]
        _ ≤ Q * s * s := by gcongr
        _ ≤ 1 * s := by gcongr
        _ = s := one_mul s
    calc ((k : ℝ) * β) ^ 2 = ((k : ℝ) * |β|) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
      _ ≤ s ^ 2 := by gcongr
  rw [← hss]; linarith

private theorem w610047 (L : PeriodPair) :
    ∃ v ∈ L.lattice, v ≠ 0 ∧ ‖v‖ ^ 2 ≤ 2 * w584664 L := by
  have hω₁ : L.ω₁ ≠ 0 := by simpa using L.indep.ne_zero 0
  set z := L.ω₂ / L.ω₁ with hz
  have hω₂ : L.ω₂ = z * L.ω₁ := by rw [hz, div_mul_cancel₀ _ hω₁]
  have w588651 : z.im ≠ 0 := by
    intro h0
    have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h0])
    have := (LinearIndependent.pair_iff.mp L.indep) z.re (-1) (by
      rw [hω₂, hzr]; simp [Complex.real_smul])
    norm_num at this
  obtain ⟨m, n, hmn, hle⟩ := w723861 z.re z.im w588651
  have w573381 : (m : ℂ) * L.ω₁ + n * L.ω₂ = ((m : ℂ) + n * z) * L.ω₁ := by rw [hω₂]; ring
  have w795422 : ((m : ℂ) + n * z).re = (m : ℝ) + n * z.re := by simp
  have hIm : ((m : ℂ) + n * z).im = n * z.im := by simp
  have w035544 : w584664 L = |z.im| * Complex.normSq L.ω₁ := by
    have : (L.ω₁ * (starRingEnd ℂ) L.ω₂).im = -(z.im * Complex.normSq L.ω₁) := by
      rw [hω₂]; simp [Complex.normSq_apply, Complex.mul_im, Complex.mul_re]; ring
    rw [w584664, this, abs_neg, abs_mul, abs_of_nonneg (Complex.normSq_nonneg _)]
  refine ⟨(m : ℂ) * L.ω₁ + n * L.ω₂, L.mem_lattice.mpr ⟨m, n, rfl⟩, ?_, ?_⟩
  · rw [w573381]
    refine mul_ne_zero (fun h ↦ ?_) hω₁
    have h1 := congrArg Complex.im h
    have h2 := congrArg Complex.re h
    rw [hIm, Complex.zero_im] at h1
    rw [w795422, Complex.zero_re] at h2
    have hn : (n : ℝ) = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · exact h
      · exact absurd h w588651
    have hm : (m : ℝ) = 0 := by rw [hn] at h2; simpa using h2
    rcases hmn with h | h
    · exact h (by exact_mod_cast hm)
    · exact h (by exact_mod_cast hn)
  · rw [w573381, norm_mul, mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, w795422, hIm,
      w035544]
    have := Complex.normSq_nonneg L.ω₁
    nlinarith

theorem w339344 : w318742 := by
  intro hS W L hL
  obtain ⟨v, w263956, w961853, w213830⟩ := w610047 L
  have hsize : 0 ≤ w019674 W := le_max_of_le_left (by positivity)
  have hρ := hS W L hL v w263956 w961853
  have hsq : w019674 W ^ (-(1 / 6 : ℝ)) = (w019674 W ^ (-(1 / 12 : ℝ))) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hsize]; norm_num
  have h0 : 0 ≤ w019674 W ^ (-(1 / 12 : ℝ)) := Real.rpow_nonneg hsize _
  have : (w019674 W ^ (-(1 / 12 : ℝ))) ^ 2 ≤ ‖v‖ ^ 2 := by gcongr
  rw [hsq]; linarith

end w387988
