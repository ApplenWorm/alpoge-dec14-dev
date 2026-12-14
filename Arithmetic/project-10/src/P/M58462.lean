module
public import P.M62182

@[expose] public section

namespace w387988

open w351061 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private lemma w371580 (τ : ℍ) (j : ℕ) : (ModularGroup.T ^ j • τ).re = τ.re + j := by
  rw [← zpow_natCast, ModularGroup.re_T_zpow_smul]
  simp

private lemma w616661 (τ : ℍ) (j : ℕ) : (ModularGroup.T ^ j • τ).im = τ.im := by
  rw [← zpow_natCast, ModularGroup.im_T_zpow_smul]

private lemma w001953 (j : ℕ) (Y : ℝ) :
    (fun τ ↦ (ModularGroup.T ^ j) • τ) '' v815277 1 Y =
      {τ : ℍ | (j : ℝ) ≤ τ.re ∧ τ.re < j + 1 ∧ Y ≤ τ.im} := by
  ext τ
  constructor
  · rintro ⟨σ, ⟨h0, h1, h2⟩, rfl⟩
    simp only [Set.mem_ofPred_eq, w371580, w616661]
    exact ⟨by linarith, by linarith, h2⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨ModularGroup.T ^ (-(j : ℤ)) • τ, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [ModularGroup.re_T_zpow_smul]
      push_cast
      linarith
    · rw [ModularGroup.re_T_zpow_smul]
      push_cast
      linarith
    · rwa [ModularGroup.im_T_zpow_smul]
    · simp only [smul_smul, ← zpow_natCast, ← zpow_add, add_neg_cancel, zpow_zero, one_smul]

private lemma w215028 (M : ℕ) (Y : ℝ) :
    v815277 M Y = ⋃ j ∈ Finset.range M, (fun τ ↦ (ModularGroup.T ^ j) • τ) '' v815277 1 Y := by
  simp only [w001953]
  ext τ
  simp only [v815277, Set.mem_iUnion, Finset.mem_range, exists_prop, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨⌊τ.re⌋₊, (Nat.floor_lt h0).2 h1, Nat.floor_le h0, Nat.lt_floor_add_one _, h2⟩
  · rintro ⟨j, hj, h0, h1, h2⟩
    have hM : (j : ℝ) + 1 ≤ M := by exact_mod_cast hj
    exact ⟨(Nat.cast_nonneg j).trans h0, by linarith, h2⟩

private lemma w622003 (j : ℕ) (Y : ℝ) :
    MeasurableSet (((↑) : ℍ → ℂ) '' ((fun τ ↦ (ModularGroup.T ^ j) • τ) '' v815277 1 Y)) := by
  have e : ((↑) : ℍ → ℂ) '' {τ : ℍ | (j : ℝ) ≤ τ.re ∧ τ.re < j + 1 ∧ Y ≤ τ.im} =
      {z : ℂ | 0 < z.im ∧ (j : ℝ) ≤ z.re ∧ z.re < j + 1 ∧ Y ≤ z.im} := by
    ext z
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨τ.im_pos, hτ⟩
    · rintro ⟨hz, hp⟩
      exact ⟨⟨z, hz⟩, hp, rfl⟩
  rw [w001953, e]
  exact (measurableSet_lt measurable_const Complex.continuous_im.measurable).inter
    ((measurableSet_le measurable_const Complex.continuous_re.measurable).inter
      ((measurableSet_lt Complex.continuous_re.measurable measurable_const).inter
        (measurableSet_le measurable_const Complex.continuous_im.measurable)))

private lemma w198006 (M : ℕ) (Y : ℝ) :
    Set.PairwiseDisjoint (↑(Finset.range M))
      (fun j : ℕ ↦ ((↑) : ℍ → ℂ) '' ((fun τ ↦ (ModularGroup.T ^ j) • τ) '' v815277 1 Y)) := by
  intro i _ j _ hij
  refine (Set.disjoint_image_iff UpperHalfPlane.coe_injective).2 ?_
  rw [w001953, w001953, Set.disjoint_left]
  rintro τ ⟨w802658, hi1, -⟩ ⟨hj0, hj1, -⟩
  have a : (i : ℝ) < j + 1 := w802658.trans_lt hj1
  have b : (j : ℝ) < i + 1 := hj0.trans_lt hi1
  have a' : i < j + 1 := by exact_mod_cast a
  have b' : j < i + 1 := by exact_mod_cast b
  exact hij (by omega)

theorem w172643 (g : ℍ → ℂ) (M : ℕ) (Y : ℝ) :
    w570503 g (v815277 M Y) =
      ∑ j ∈ Finset.range M, w570503 g ((fun τ ↦ (ModularGroup.T ^ j) • τ) '' v815277 1 Y) := by
  unfold w570503
  rw [w215028, Set.image_iUnion₂]
  exact lintegral_biUnion_finset (w198006 M Y)
    (fun j _ ↦ w622003 j Y) _

end w387988
