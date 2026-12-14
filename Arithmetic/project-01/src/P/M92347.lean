import P.M17918
import P.M32107
import P.M68150
set_option autoImplicit false

namespace w675311.C
open w675311.B

theorem w474125 : w725441 → w463117 := by
  intro _ K Ω R _ _ _ _ _ _ _ _ _ T 𝓕 c 𝓛 hL hc h u
  obtain ⟨_, hc⟩ := w003379.fin hc
  have ex := fun W m => v999912.ex (h W m).2.1 (h W m).2.2
  exact w003379.w361913 (V := fun σ α => ∀ a, α (algebraMap Ω R a) = algebraMap Ω R (σ a)) (fun σ τ α β p q a => (congrArg β (p a)).trans (q _))
    (fun W m => (ex W m).1.elim fun κ p => p.elim fun B b => ⟨κ, B, b, fun σ α l => v999912.co B b l⟩) (fun W m => (ex W m).2) (fun W W' σ α β l l' => v999912.w309973 (W := W) (W' := W') l l')
    (I := fun σ => ∃ O : ValuationSubring Ω, (∀ t ∈ T, algebraMap K Ω t ∈ O) ∧ w341306.w827422 O σ)
    (fun W m W' m' σ α β ⟨O, a, b⟩ l l' => u W m W' m' O σ α β a b (fun c => ⟨l.1 c, l'.1 c⟩) l.2 l'.2) hc fun L d v => hL L d fun y n O a σ b => v y n σ ⟨O, a, b⟩
end w675311.C
