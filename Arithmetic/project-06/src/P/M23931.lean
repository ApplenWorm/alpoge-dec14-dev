module
public import P.M86215
import all P.M58801

@[expose] public section

namespace w439130.w966260.w451509
open w357961.w560388.w846893

theorem w488105 : w713551 := by
  intro S
  induction S with
  | zero =>
    intro N₁ p _ _ K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN
    have h1 : ∀ l, dep l = 1 := fun l => by
      have := (Finset.single_le_sum (f := fun l => dep l - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans hS
      have := h0 l
      omega
    obtain ⟨h, δ, hh, hδ, w646079, rfl⟩ := w708363 h1 hQ hγ
    exact ⟨h, δ, hh, hδ, Nat.cast_le.1 (w646079.trans_le hN), w846084.w772659 (by positivity) _⟩
  | succ S ih =>
    intro N₁ p _ hp K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN
    change max N₁ (w016447 S ((N₁ + 1) * N₁)) < p at hp
    change ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ max N₁ (w016447 S ((N₁ + 1) * N₁)) ∧ _
    by_cases h1 : ∀ l, dep l = 1
    · obtain ⟨h, δ, hh, hδ, w646079, rfl⟩ := w708363 h1 hQ hγ
      exact ⟨h, δ, hh, hδ, le_max_of_le_left (Nat.cast_le.1 (w646079.trans_le hN)), w846084.w772659 (by positivity) _⟩
    obtain ⟨l, hl⟩ := not_forall.1 h1
    have w667311 : 2 ≤ dep l := by have := h0 l; omega
    obtain ⟨Q', γ', hQ', hγ', hN', hD⟩ := w985290 w667311 hQ hγ hN ((le_max_left _ _).trans_lt hp)
    obtain ⟨hle, w918091, hS'⟩ := w846084.w456006 h0 w667311 hS
    obtain ⟨h, δ, hh, hδ, w407098, hb⟩ := ih ((N₁ + 1) * N₁) p ((le_max_right _ _).trans_lt hp) K ι _ Q' γ' w918091 hS' hQ'
      hγ' hN'
    refine ⟨h, δ, hh, hδ, le_max_of_le_right w407098, ?_⟩
    have h2 : (2 * (S + 1 : ℕ) : ℝ) = 2 + 2 * S := by push_cast; ring
    rw [← w856641 hle w918091 h, h2]
    exact w067411 hD (w930522 hle hb)

end w439130.w966260.w451509
