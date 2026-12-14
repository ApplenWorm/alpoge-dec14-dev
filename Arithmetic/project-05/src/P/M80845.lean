module
public import P.M12791

@[expose] public section

noncomputable section
namespace w439130.V.w214750.v131027
open w439130.V.w214750 w439130.V.w214750.w289150

private def w052690 (X : w289150) : w289150.v938478 X X where
  j := RingHom.id X.K
  e := Function.Embedding.refl _
  coord _ := rfl
  const _ hx := hx
  size _ _ hx := hx
  val _ hx := ⟨hx, rfl⟩

private theorem w908186 {K ι : Type} [Field K] [CharZero K] {S : Set K}
    {v : ι → Derivation ℚ K K} (w573381 : ∀ a, ∀ x ∈ S, v a x = 0) {u : Derivation ℚ K K}
    (hu : u ∈ Submodule.span K (Set.range v)) : ∀ x ∈ S, u x = 0 := by
  intro x hx
  induction hu using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    exact w573381 a x hx
  | zero => exact Derivation.zero_apply x
  | add y z _ _ hy hz => rw [Derivation.add_apply, hy, hz, add_zero]
  | smul c y _ hy => rw [Derivation.smul_apply, hy, smul_zero]

private theorem w255744 (X : w289150) (g r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
    (w573381 : X.w026923 g v) : w732250 (w052690 X) v v := by
  intro u
  constructor
  · intro hu
    refine ⟨w908186 (S := (X.κ : Set X.K)) w573381.1 hu, ?_⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun X.K).1 hu
    exact ⟨c, fun x => by simp [w052690]⟩
  · rintro ⟨-, c, hc⟩
    have hu : u = ∑ a, c a • v a := by
      ext x
      have hx := hc x
      simp only [w052690, RingHom.id_apply] at hx
      simp [hx]
    rw [hu]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

theorem w036114 : w485187 := by
  intro G w609506 X E Φ Φ' r g v J hX hΦ w763155 hsub w573381
  exact w609506 X X (w052690 X) E Φ Φ' r r g g v v J le_rfl hX hX hΦ w763155
    (fun f hf => hsub hf) w573381 w573381 (w255744 X g r v w573381)

end w439130.V.w214750.v131027
