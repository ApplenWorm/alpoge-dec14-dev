import P.M90938
import P.M19029
import P.M00680
import P.M08586
import P.M18404

noncomputable section
namespace w439130.w906888.w487073.w451509
open w439130.V w439130.w906888 NumberField

namespace w563477

theorem w062378 {F : Type} [Field F] [NumberField F] {ι κ : Type} [Fintype ι] [Fintype κ]
    {n s k Q Q₁ : ℕ}
    {J : ℝ} (h : w509073 F ι κ n s k Q J) (hQ : Q ≤ Q₁) : w509073 F ι κ n s k Q₁ J := by
  intro z ρ u g τ γ M h1 h2 h3 h4 h5
  refine h z ρ u g τ γ M h1 (fun i => ⟨⟨(h2 i).1.1, fun a => ?_⟩, (h2 i).2⟩) h3 h4 h5
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (v896959.w779849 _)).trans ((h2 i).1.2 a)

end w563477

end w439130.w906888.w487073.w451509
