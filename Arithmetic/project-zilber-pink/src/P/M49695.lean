import P.M32688
import P.M96979
import P.M59550

set_option autoImplicit false
noncomputable section
namespace w581521.H.w328453
open Matrix w581521.v783488 w581521.L

theorem w081639 (lv : F.w249175) (w485162 : F.w814132) (w589918 : w832119) (w143956 : w511764) (w088828 : w424230) : w847444 := by
  intro D g P d e _ _ h S Γ j hcov hconn
  obtain ⟨-, R, r1, r2⟩ := w581521.w399875.w026501.w396272 w589918 w088828 P j
  have hX : ∀ x ∈ S, x.2.1 ∈ g.X := fun x hx => (hcov.mem x hx).2 1 (one_mem _)
  refine w610521.w539153 w485162 D (fun γ : w467740 g => (P.ρ j γ).1) (hconn.1.image _)
    (Set.image_subset_iff.2 fun x hx => (P.mem j _ (hX x hx)).1) ?_ ?_
  · rintro _ ⟨γ, hγ, rfl⟩
    refine ⟨(((lv D 3).1 _).1 (P.ρ j γ).2).1, ?_, ?_⟩
    · rintro _ ⟨δ, hδ, rfl⟩
      exact ⟨γ * δ, mul_mem hγ hδ, congrArg Subtype.val (map_mul (P.ρ j) γ δ)⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, hcov.w050415 γ hγ x hx, (P.mem j _ (hX x hx)).2 γ⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    obtain ⟨s, t, w747348, w583709⟩ := w143956 _ d e h S Γ hcov hconn _ R x hx x' hx'
    refine ⟨s, fun i => 2⁻¹ * t i, fun i hi => ⟨i, w747348 i hi, rfl⟩, fun b => ?_⟩
    have := congrArg ((2 : ℝ)⁻¹ • ·) (w583709 b)
    simp only [r1, r2 _ (hX x hx), r2 _ (hX x' hx'), ← smul_sub, ← w550753, smul_mul_assoc, mul_smul_comm,
      inv_smul_smul₀ (two_ne_zero' ℝ), Finset.smul_sum, map_inv (P.ρ j)] at this
    exact this.trans (Finset.sum_congr rfl fun i _ => smul_smul _ _ _)

end w581521.H.w328453
