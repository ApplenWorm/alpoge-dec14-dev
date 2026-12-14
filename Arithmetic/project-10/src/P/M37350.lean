module
public import P.M21722
public import P.M06415
public import P.M17117
public import P.M79350

@[expose] public section

namespace w387988

open w351061 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem w486528 : w868615 := by
  intro w351038 w371800 M p f a hp hf w350689 hap
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨N, rfl⟩ : p ∣ M := w371800 M p f a 0 hp hf w350689 (by simpa using hap)
  by_cases w237598 : p ∣ N
  · obtain ⟨K, rfl⟩ := w237598
    exact ⟨K, by ring⟩
  exfalso
  obtain ⟨y, x, hxy⟩ : IsCoprime (p : ℤ) (N : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hp).mpr w237598)
  let β : SL(2, ℤ) := ⟨!![1, x; -(N : ℤ), p * y], by simp [Matrix.det_fin_two]; linarith⟩
  have w814361 : β 0 0 = 1 := rfl
  have w195375 : β 1 0 = -N := rfl
  have w746267 : (p : ℤ) ∣ β 1 1 := ⟨y, rfl⟩
  have w621846 : (N : ℤ) ∣ β 1 0 := ⟨-1, by rw [w195375]; ring⟩
  set h : ℍ → ℂ := ⇑f ∣[(2 : ℤ)] w970226 p with hh
  set g : ℍ → ℂ := h ∣[(2 : ℤ)] β⁻¹ with hg
  have w494443 : ∀ γ ∈ Gamma0 (p * N), (⇑f : ℍ → ℂ) ∣[(2 : ℤ)] γ = ⇑f := fun γ hγ =>
    SlashInvariantForm.slash_action_eqn f _ (Subgroup.mem_map_of_mem _ hγ)
  have w549444 : ∀ γ ∈ Gamma0 (p * N), g ∣[(2 : ℤ)] γ = g := by
    intro γ hγ
    obtain ⟨h1, h2⟩ := w883831 β w621846 w746267 hγ
    have e : g ∣[(2 : ℤ)] γ = (h ∣[(2 : ℤ)] (β⁻¹ * γ * β)) ∣[(2 : ℤ)] β⁻¹ := by
      simp only [hg, ← SlashAction.slash_mul]
      group
    rw [e, hh, w035867 _ w494443 h1 h2]
  have hsum : ∑ j ∈ Finset.range p, g ∣[(2 : ℤ)] (β * ModularGroup.T ^ j) = 0 := by
    simp only [hg, ← SlashAction.slash_mul, inv_mul_cancel_left]
    exact w407885 hp f a hf hap
  have w238666 := w351038 N p g β hp w814361 w195375 w746267 w549444
  simp only [hsum, add_zero] at w238666
  have w312361 : g ∣[(2 : ℤ)] β = h := by
    rw [hg, ← SlashAction.slash_mul, inv_mul_cancel, SlashAction.slash_one]
  have w408032 : β ∈ Gamma0 N := by
    rw [Gamma0_mem, w195375]
    simp
  have w467158 : ModularGroup.T ∈ Gamma0 N := by
    rw [Gamma0_mem]
    simp [ModularGroup.T]
  have hT : h ∣[(2 : ℤ)] ModularGroup.T = h := by
    calc h ∣[(2 : ℤ)] ModularGroup.T = g ∣[(2 : ℤ)] (β * ModularGroup.T) := by
          rw [← w312361, SlashAction.slash_mul]
      _ = g := w238666 _ (Subgroup.mul_mem _ w408032 w467158)
      _ = h := by rw [← w312361, w238666 _ w408032]
  exact w350689 (w559777 hp f a hf hT)

end w387988
