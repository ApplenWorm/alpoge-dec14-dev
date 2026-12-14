import Mathlib
import P.M33870
import P.M96595
import P.M51919
import P.M28329
import P.M62106
import P.M57210

namespace v648205

namespace w507089

namespace w836705

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem w355823 (hcyc : IsCyclic Gal(M/K)) (S : Finset (Ideal (𝓞 K)))
    (hS : ∀ p ∈ S, p.IsMaximal) (hK : w853607 K (· ∈ S))
    (w092302 : ∀ p : Ideal (𝓞 K), p.IsMaximal → w988379 K M p → p ∈ S) (k : Ideal (𝓞 K) → ℕ) :
    Module.finrank K M * (w375808 K M S k).relIndex (w066961 K S) ≤
      (∏ p ∈ S, Module.finrank K M / w308719 K M p) * 2 ^ (w685162 K M).card := by
  obtain ⟨σ, hσ⟩ := hcyc.exists_generator
  have hn : 0 < Module.finrank K M := Module.finrank_pos
  obtain ⟨hfin, hq⟩ := v502187.w176658 σ hσ S hS
  have h2 := v502187.w601393 σ hσ S hS hK w092302
  have h3 := v502187.w927712 σ hσ S hS k hfin.1
  unfold w413431.w020314 at hq
  rw [h2, Nat.cast_one, div_one] at hq
  have hn' : (Module.finrank K M : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have key : Module.finrank K M * Nat.card (w413431.v019152 (v502187.w749650 (v502187.w552129 K M σ)
      (v502187.w891744 K M S) (v502187.w965983 S σ)) (Module.finrank K M)) =
      (∏ p ∈ S, Module.finrank K M / w308719 K M p) * 2 ^ (w685162 K M).card := by
    have : ((Module.finrank K M : ℕ) : ℚ) * (Nat.card (w413431.v019152 (v502187.w749650 (v502187.w552129 K M σ)
      (v502187.w891744 K M S) (v502187.w965983 S σ)) (Module.finrank K M)) : ℚ) =
      ((∏ p ∈ S, Module.finrank K M / w308719 K M p : ℕ) : ℚ) * 2 ^ (w685162 K M).card := by
      rw [hq]; field_simp
    exact_mod_cast this
  rw [← key]
  exact Nat.mul_le_mul_left _ h3

end w836705

end w507089

end v648205
