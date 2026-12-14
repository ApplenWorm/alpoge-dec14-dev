import P.M93984
import P.M32107

set_option autoImplicit false

namespace w675311.B
theorem w294610 : w639336 → w519087 := by
  intro _ K Ω R _ _ _ _ _ _ _ _ _ T 𝓕 w942729 f _ h u
  obtain ⟨M, _, hM⟩ := w942729 Ω T (Nat.card (R ≃ₐ[Ω] R)) f
  exact v999912.w361913 (fun W m => v999912.ex (h W m).2.1 (h W m).2.2) (I := fun σ => ∃ O : ValuationSubring Ω, (∀ t ∈ T, algebraMap K Ω t ∈ O) ∧ w341306.w827422 O σ)
    (fun W m W' m' σ α β ⟨O, a, b⟩ l l' => u W m W' m' O σ α β a b (fun c => ⟨l.1 c, l'.1 c⟩) l.2 l'.2) M fun y d v => hM y d fun O a σ b => v σ ⟨O, a, b⟩
end w675311.B
