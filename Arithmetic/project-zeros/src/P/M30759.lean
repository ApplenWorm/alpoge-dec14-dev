import Mathlib
import P.M33870
import P.M20871
import P.M51919
import P.M73507

namespace v648205.w538264.w107924.w568910

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem w836323 (p : Ideal (𝓞 K)) (hp : p.IsMaximal) :
    ∃ g : Kˣ →* Multiplicative ℤ, g.ker ≤ w507089.w836705.w186004 K p 0 := by
  obtain ⟨φ, -, w441061, -⟩ := w507089.w836705.v349236.w938644.w585352 (K := K) (M := K) 1 p hp
    (Equiv.refl _) (fun Q => by ext x; simp [Ideal.mem_comap])
  have hsub : ∀ Q : {Q : Ideal (𝓞 K) // Q.IsMaximal ∧ Q.under (𝓞 K) = p}, Q.1 = p := by
    intro Q
    have h := Q.2.2
    simpa [Ideal.under] using h
  let w828684 : {Q : Ideal (𝓞 K) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} :=
    ⟨p, hp, by simp [Ideal.under]⟩
  refine ⟨(Pi.evalMonoidHom (fun _ => Multiplicative ℤ) w828684).comp φ, ?_⟩
  intro x hx
  have hQ : ∀ Q, Q = w828684 := fun Q => Subtype.ext (hsub Q)
  have h1 : φ x = 1 := by
    funext Q
    rw [hQ Q]
    exact MonoidHom.mem_ker.mp hx
  exact (w441061 x).1 h1 w828684

end

end v648205.w538264.w107924.w568910
