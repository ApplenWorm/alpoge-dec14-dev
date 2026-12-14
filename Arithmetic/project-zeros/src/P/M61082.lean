import Mathlib
import P.M33870
import P.M96595
import P.M51919
import P.M46498
import P.M88299

namespace v648205

namespace w507089

namespace w836705

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem w237961 (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (T : Finset (Ideal (𝓞 K)))
    (hT : ∀ p ∈ T, p.IsMaximal ∧ ¬ m ≤ p)
    (w092302 : ∀ p : Ideal (𝓞 K), p.IsMaximal → w988379 K M p → m ≤ p)
    (hM : w853607 M fun Q => Q.under (𝓞 K) ∈ T) :
    (∏ p ∈ T ∪ v928440 K m, w111975 K M p (v490912 K m p)) * 2 ^ (w685162 K M).card ≤
      w618426 K M m *
        (w375808 K M (T ∪ v928440 K m) (v490912 K m)).relIndex (w066961 K (T ∪ v928440 K m)) := by
  classical
  set S := T ∪ v928440 K m with w677583
  set W := w375808 K M S (v490912 K m) with hW
  set E := w066961 K S with hE
  have hS : ∀ p ∈ S, p.IsMaximal := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact (hT p h).1
    · have hp' : p ∈ UniqueFactorizationMonoid.normalizedFactors m := Multiset.mem_toFinset.mp h
      have hpr : Prime p := UniqueFactorizationMonoid.prime_of_normalized_factor p hp'
      have hpi : p.IsPrime := (Ideal.prime_iff_isPrime hpr.ne_zero).mp hpr
      exact hpi.isMaximal hpr.ne_zero
  have h1 := w952104 (M := M) S hS (v490912 K m)
  have h2 := w525795 (M := M) m hm T (fun p h => ⟨(hT p h).1, (hT p h).2⟩) hM
  have h3 : W.relIndex (W ⊔ E) * (W ⊔ E).index = W.index :=
    Subgroup.relIndex_mul_index le_sup_left
  have h4 : W.relIndex (W ⊔ E) = W.relIndex E := Subgroup.relIndex_sup_left E W
  rw [h4] at h3
  calc (∏ p ∈ S, w111975 K M p (v490912 K m p)) * 2 ^ (w685162 K M).card ≤ W.index := h1
    _ = W.relIndex E * (W ⊔ E).index := h3.symm
    _ ≤ W.relIndex E * w618426 K M m := Nat.mul_le_mul_left _ h2
    _ = w618426 K M m * W.relIndex E := Nat.mul_comm _ _

end w836705

end w507089

end v648205
