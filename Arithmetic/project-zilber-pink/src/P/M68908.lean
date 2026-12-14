import P.M49271

noncomputable section
namespace w439130.w906888.w487073.w451509
open w439130.V w439130.w906888 NumberField

namespace w563477

theorem w062378 {F : Type} [Field F] [NumberField F] {ι κ : Type} [Fintype ι] [Fintype κ] {n s k Q Q₁ : ℕ}
    {J : ℝ} (h : w509073 F ι κ n s k Q J) (hQ : Q ≤ Q₁) : w509073 F ι κ n s k Q₁ J := by
  intro z ρ u g τ γ M h1 h2 h3 h4 h5
  refine h z ρ u g τ γ M h1 (fun i => ⟨⟨(h2 i).1.1, fun a => ?_⟩, (h2 i).2⟩) h3 h4 h5
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (v896959.w779849 _)).trans ((h2 i).1.2 a)

theorem w397912 (B : ℕ → ℕ) : w618655.w767388 (w347205 B) := by
  refine ⟨fun a b hab => ?_, fun b => Nat.le_add_right _ _⟩
  unfold w347205
  refine Nat.add_le_add ?_ (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega)))
  exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem w208142 (B : ℕ → ℕ) (k : ℕ) : B k ≤ w347205 B k := by
  unfold w347205
  exact (Finset.single_le_sum (f := B) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ k)).trans
    (Nat.le_add_left _ _)

end w563477

open w563477 in
theorem w451582 : w563477 := by
  intro hL B hB
  refine ⟨w397912 B, ?_⟩
  intro F _ _ ι κ _ _ n s k J h1 h2 h3 h4 h5 w513829
  have hk := w208142 B k
  exact w062378 (hB F ι κ n s k J h1 h2 h3 h4 h5 (((hL F).2.1 _ _ hk).trans w513829)) hk

end w439130.w906888.w487073.w451509
