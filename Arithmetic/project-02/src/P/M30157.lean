import P.M14858

noncomputable section

namespace w439130.w902588.w526801

open Module Finset
open scoped NNReal Classical

theorem w045950 : w828352 := by
  intro hS hK hP w965514 hB hL hW L _ S G e ζ lam D w619423 w373821
  obtain ⟨-, -, -, w965006, w357076, -, -⟩ := hS L S
  have hf : ∀ β ∈ S.w076362, S.w278090 (S.w278090 β) = β ∧ S.w278090 β ∈ S.w076362 := fun β hβ =>
    have hn := (mem_filter.1 hβ).1
    have h := (w357076 D.w093986 β hn).2 hβ
    ⟨(w965006 β hn h.1).2.2.1, h.2⟩
  have w308160 : ∀ β, 0 ≤ w282760 S e lam β := fun β => by unfold w282760; positivity
  have w318442 := fun p => hW L S (w282760 S e lam) p D.w093986 fun β hβ =>
    ⟨w308160 β, by unfold w282760; rw [(hf β hβ).1, add_comm]⟩
  have w671926 : 0 ≤ G.A e ζ := by
    unfold v298013.A v662275
    positivity
  by_cases hA : 2 ≤ G.A e ζ
  · exact ⟨w318442 _ (.inl (by linarith)), .inl hA⟩
  obtain ⟨-, -, w641148, w099964⟩ := hP L S G e ζ lam D
  have small : ∀ i, G.v050344 i ∨ S.d i < 5000 := fun i => by
    by_contra h
    push Not at h
    exact hA (w641148 i h.1 h.2)
  have sh := w965514 L S G e ζ lam D
  obtain ⟨l1, w079641, w166225, w285968⟩ := hL L S D.w093986 D.conn
  by_cases w264725 : ∃ i, ¬G.v050344 i ∧ 0 < S.d i
  · by_cases hsome : ∃ i, G.v050344 i ∧ 0 < S.d i
    · obtain ⟨β, hβ, h1, h2⟩ := l1 {i | G.v050344 i} hsome w264725
      have w713276 : (S.w278090 β).1 ≠ β.1 := fun h => h1 (h ▸ h2)
      refine ⟨?_, .inr ⟨β, hβ, (sh β hβ).2.2 (fun h => (mem_filter.1 h).2.1 ((sh β hβ).2.1 h2)) (small _) (small _)⟩⟩
      rcases hB L S G e ζ lam D β hβ h1 h2 with h | ⟨g1, d1, h⟩ | ⟨h, β', hβ', e1, e2, h'⟩
      · exact w318442 _ (.inr (.inr (.inl ⟨β, hβ, .inl w713276, by linarith⟩)))
      · exact .inr ⟨β, hβ, g1, d1, by linarith⟩
      · exact w318442 _ (.inr (.inr (.inr ⟨β, hβ, β', hβ', w713276, e1, e2, by linarith⟩)))
    · have hd : ∀ i, S.d i < 5000 := fun i => (small i).elim
        (fun h => lt_of_le_of_lt (not_lt.1 fun h' => hsome ⟨i, h, h'⟩) (by norm_num)) id
      have hc := w619423.trans (w285968 5000 hd (le_trans (by norm_num) w619423))
      have hc' : (10 : ℝ) ^ 20 ≤ 5000 * S.w076362.card := by exact_mod_cast hc
      have hsub : G.w043798 ⊆ S.w076362 := filter_subset _ _
      have hcard : ((S.w076362 \ G.w043798).card : ℝ) + G.w043798.card = S.w076362.card := by
        exact_mod_cast card_sdiff_add_card_eq_card hsub
      have w916552 : ∀ β ∈ S.w076362 \ G.w043798, 1 / 10 ^ 11 ≤ w282760 S e lam β := fun β hβ =>
        (sh β (mem_sdiff.1 hβ).1).2.2 (mem_sdiff.1 hβ).2 (small _) (small _)
      have hsum := (card_nsmul_le_sum _ _ _ w916552).trans
        (sum_le_sum_of_subset_of_nonneg sdiff_subset fun β _ _ => w308160 β)
      rw [nsmul_eq_mul] at hsum
      push Not at hA
      obtain ⟨β, hβ⟩ : (S.w076362 \ G.w043798).Nonempty := by
        rw [← card_pos, ← Nat.cast_pos (α := ℝ)]
        linarith
      exact ⟨w318442 _ (.inr (.inl (by linarith))), .inr ⟨β, (mem_sdiff.1 hβ).1, w916552 β hβ⟩⟩
  · have hfix : ∀ i, 0 < S.d i → G.v050344 i := fun i hi => by_contra fun h => w264725 ⟨i, h, hi⟩
    have hn : S.v259673 ≠ ∅ := fun h => w373821.elim (fun h' => h' h) fun h' =>
      h' ((hK L S G e ζ lam D).2.2.2.2.2.2.2 fun i => hfix i (w079641 h i))
    obtain ⟨β, hβ, h⟩ := w166225 hn
    have h1 := (sh β hβ).1 (hfix _ (mem_filter.1 hβ).2) (hfix _ (mem_filter.1 (hf β hβ).2).2)
    exact ⟨w318442 _ (.inr (.inr (.inl ⟨β, hβ, h.imp_right fun h => by omega, by linarith⟩))),
      .inr ⟨β, hβ, le_trans (by norm_num) h1⟩⟩

end w439130.w902588.w526801
