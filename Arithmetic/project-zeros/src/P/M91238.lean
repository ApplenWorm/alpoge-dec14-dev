import Mathlib
import P.M33870
import P.M96595
import P.M51919
import P.M63087
import P.M98006
import P.M23518
import P.M26493
import P.M56309

namespace v648205

namespace w507089

namespace w836705

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem w492374 (hcyc : IsCyclic Gal(M/K)) (p : Ideal (𝓞 K)) (hp : p.IsMaximal) :
    (∃ κ : ℕ, ∀ k, κ ≤ k → Module.finrank K M / w308719 K M p ≤ w111975 K M p k) ∧
      (¬ w988379 K M p → ∀ k, Module.finrank K M / w308719 K M p ≤ w111975 K M p k) := by
  refine ⟨?_, fun hunr k => v349236.w149654 p hp hunr k⟩
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
    ⟨p, hp.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hp
      (NumberField.RingOfIntegers.not_isField K)⟩
  obtain ⟨κ, hκ⟩ := v349236.w394664 (K := K) (M := M) (v := v) hcyc
  refine ⟨κ, fun k hk => ?_⟩
  have hH : ∀ y : Mˣ, Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K)
      (Units.map (Algebra.norm K : M →* K) y) ∈ v349236.w390714 K M v := by
    intro y
    let f : M →* TensorProduct K (v.adicCompletion K) M :=
      (Algebra.TensorProduct.includeRight (R := K) (A := v.adicCompletion K) (B := M)).toMonoidHom
    apply Subgroup.subset_closure
    refine ⟨Units.map f y, ?_⟩
    have hf : ((Units.map f y : (TensorProduct K (v.adicCompletion K) M)ˣ) : TensorProduct K (v.adicCompletion K) M) =
        TensorProduct.tmul K (1 : v.adicCompletion K) (y : M) := rfl
    rw [hf, v349236.w709322]
    rfl
  have h1 := (v349236.w494170 (M := M) v k (v349236.w390714 K M v) hH).1
  rw [sup_eq_right.mpr (hκ k hk), v349236.w686960 hcyc] at h1
  exact h1

end w836705

end w507089

end v648205
