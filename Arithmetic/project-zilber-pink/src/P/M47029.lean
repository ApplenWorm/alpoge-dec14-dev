import Mathlib
import P.M33870
import P.M96595

namespace v648205

namespace w507089

namespace w836705

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem w925137 (J : Ideal (𝓞 M)) (w513829 : J ≠ ⊥) (q : Ideal (𝓞 K)) (hq : q.IsPrime)
    (h : Ideal.relNorm (𝓞 K) J ≤ q) :
    ∃ Q : Ideal (𝓞 M), Q.IsMaximal ∧ J ≤ Q ∧ Q.under (𝓞 K) = q := by
  have := hq
  induction J using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl w513829
  | h₂ x hx =>
    exfalso
    rw [Ideal.isUnit_iff.mp hx, Ideal.relNorm_top] at h
    exact hq.ne_top (top_le_iff.mp h)
  | h₃ a P ha hP ih =>
    rw [map_mul] at h
    rcases hq.mul_le.mp h with h1 | h2
    · have hPb : P ≠ ⊥ := hP.ne_zero
      have hPp : P.IsPrime := (Ideal.prime_iff_isPrime hPb).mp hP
      have w022361 : P.IsMaximal := hPp.isMaximal hPb
      have : P.IsMaximal := w022361
      have : (P.under (𝓞 K)).IsMaximal := inferInstance
      have : P.LiesOver (P.under (𝓞 K)) := inferInstance
      obtain ⟨s, hs⟩ := Ideal.exists_relNorm_eq_pow_of_isPrime P (P.under (𝓞 K))
      rw [hs] at h1
      have hle : P.under (𝓞 K) ≤ q := Ideal.IsPrime.le_of_pow_le h1
      refine ⟨P, w022361, Ideal.mul_le_left, ?_⟩
      exact Ideal.IsMaximal.eq_of_le inferInstance hq.ne_top hle
    · obtain ⟨Q, w544475, hQ, hQq⟩ := ih ha h2
      exact ⟨Q, w544475, le_trans Ideal.mul_le_right hQ, hQq⟩

end w836705

end w507089

end v648205
