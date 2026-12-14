module
public import P.M84541
public import P.M94054
public import P.M07643

@[expose] public section

namespace w387988

open UpperHalfPlane

theorem w533782 : ModularForm.E₆ UpperHalfPlane.I = 0 := by
  have h := w535463 UpperHalfPlane.I
  rw [w308344, sub_self, eq_comm, div_eq_zero_iff] at h
  rcases h with h | h
  · exact pow_eq_zero_iff (two_ne_zero) |>.mp h
  · exact absurd h (ModularForm.discriminant_ne_zero _)

theorem w968681 : ModularForm.E₄ UpperHalfPlane.I ≠ 0 := by
  intro h
  have h1 := w308344
  rw [w949631, h] at h1
  norm_num at h1

theorem w956565 : ¬ w182528 (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ) := by
  intro h
  set c : ℂ := (2 * (Real.pi : ℂ)) ^ 4 * ModularForm.E₄ UpperHalfPlane.I / 48 with hc
  have hc0 : c ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [hc]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero hpi)) w968681)
      (by norm_num)
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq c (by norm_num : 0 < 4)
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    exact hc0 (by simpa using hμ.symm)
  set L := w508455 UpperHalfPlane.I μ hμ0 with hL
  have hper : w266749
      ((⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ).map (algebraMap ℚ ℂ)) L := by
    refine ⟨?_, ?_⟩
    · rw [hL, w080046, WeierstrassCurve.map_c₄, hμ, hc]
      simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hE := w968681
      push_cast
      field_simp
      norm_num
    · rw [hL, w311070, WeierstrassCurve.map_c₆, w533782]
      simp [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  have hmul : ∀ ω ∈ L.lattice, Complex.I * ω ∈ L.lattice := by
    intro ω hω
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hω
    refine PeriodPair.mem_lattice.mpr ⟨-n, m, ?_⟩
    have h1 : L.ω₁ = μ := rfl
    have h2 : L.ω₂ = μ * Complex.I := rfl
    rw [h1, h2]
    push_cast
    linear_combination -(n : ℂ) * μ * Complex.I_sq
  obtain ⟨n, hn⟩ := h (algebraMap ℚ ℂ) L hper Complex.I hmul
  have w588651 := congrArg Complex.im hn
  simp at w588651

end w387988
