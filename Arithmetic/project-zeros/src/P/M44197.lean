import Mathlib
import P.M33870
import P.M96595
import P.M43736
import P.M86658
import P.M10642
import P.M10454
import P.M09938
import P.M49796
import P.M94425

namespace v648205

namespace w507089

open NumberField NumberField.InfinitePlace

theorem w075810
    (h : ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
      [IsGalois K M] (ψ : Gal(M/K) →* ℂˣ), Function.Injective ψ → w173839 K M ψ) :
    w590000 := by
  intro K L _ _ _ _ _ _ ψ
  classical
  obtain ⟨m, hm, w092302, w477261⟩ :=
    h K (v900284.w599111 ψ) (v900284.w612681 ψ) (v900284.w145345 ψ)
  obtain ⟨c, w672386, w652731, hc⟩ := v900284.w180857 (v900284.w612681 ψ) hm w477261
  refine ⟨c, ?_, ?_⟩
  · intro Q _ σ hσ
    have hpu : (Q.under (𝓞 (v900284.w599111 ψ))).under (𝓞 K) = Q.under (𝓞 K) :=
      Ideal.under_under (A := 𝓞 K) (B := 𝓞 (v900284.w599111 ψ)) Q
    have hp : (Q.under (𝓞 K)).IsMaximal := inferInstance
    have hp0 : Q.under (𝓞 K) ≠ ⊥ :=
      Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)
    rw [hc]
    by_cases hI : ∀ g ∈ Q.inertia Gal(L/K), ψ g = 1
    · rw [if_pos hI]
      have hbot := (v900284.w547748 ψ Q).1 hI
      have hnr : ¬ w988379 K (v900284.w599111 ψ) (Q.under (𝓞 K)) := by
        rw [← hpu, v900284.w435617]
        exact not_not.2 hbot
      have hnle : ¬ m ≤ Q.under (𝓞 K) := fun hle => hnr ((w092302 _ hp).1 hle)
      have hcop : IsCoprime (Q.under (𝓞 K)) m := by
        rw [Ideal.isCoprime_iff_sup_eq]
        by_contra w713276
        exact hnle (le_sup_right.trans (hp.eq_of_le w713276 le_sup_left).ge)
      rw [if_pos ⟨hp0, hcop⟩, w737408 _ hp hp0]
      have hfr := v900284.w702693 (K := K) (M := v900284.w599111 ψ) (v900284.w612681 ψ)
        (Q := Q.under (𝓞 (v900284.w599111 ψ)))
        (τ := AlgEquiv.restrictNormalHom (v900284.w599111 ψ) σ) (by rwa [hpu])
        (v900284.w694091 (v900284.w599111 ψ) hσ)
      rw [hpu] at hfr
      rw [hfr, v900284.w614903]
    · rw [if_neg hI]
      have hr : w988379 K (v900284.w599111 ψ) (Q.under (𝓞 K)) := by
        rw [← hpu, v900284.w435617]
        exact fun hb => hI ((v900284.w547748 ψ Q).2 hb)
      have hle := (w092302 _ hp).2 hr
      rw [if_neg]
      rintro ⟨-, hcop⟩
      rw [Ideal.isCoprime_iff_sup_eq, sup_eq_left.2 hle] at hcop
      exact hp.ne_top hcop
  · intro v φ τ hφ hτ
    rw [w652731]
    exact v900284.w821742 ψ v φ τ hφ hτ

end w507089

end v648205
