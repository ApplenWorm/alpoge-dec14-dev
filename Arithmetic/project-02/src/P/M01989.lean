import P.M36065
import P.M85140

noncomputable section

namespace w439130.w902588.w281130

open Module
open scoped NNReal Classical

theorem w978465 : w783778 := by
  intro G K hT hP L Ω F _ _ _ _ _ _ t hB X b S M hM T hL
  let s := S.v259673.filter fun β => (S.w224517 β).1 ∈ T ∧ S.val (S.w224517 β).1 = 2
  have w278090 : ∀ β ∈ s, S.w278090 β ∈ s ∧ S.w278090 β ≠ β ∧ S.w278090 (S.w278090 β) = β := by
    intro β hβ
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hβ
    obtain ⟨f1, f2, w207706, w816711⟩ := (K.skel L S).2.2.2.1 β h1 h2.2
    exact ⟨Finset.mem_filter.mpr ⟨f1, by rwa [(w816711 _ (S.w093545.mpr f1)).mpr (.inr rfl)]⟩, f2, w207706⟩
  obtain ⟨r, hr, r1, -⟩ := w939607 S.w278090 s (fun β h => (w278090 β h).1) (fun β h => (w278090 β h).2.2)
    (fun β h => (w278090 β h).2.1) (fun _ => True) fun _ _ => .inl trivial
  have A : ∀ β ∈ s, ∃ (p p' : F) (c : Ω), M.w678714 β p ∧ M.w678714 (S.w278090 β) p' ∧ c ≠ 0 ∧ w553964 (b.1 c) = M.v113546 β ∧
      p * p' = algebraMap Ω F c := fun β hβ =>
    have h := Finset.mem_filter.mp hβ
    hP L Ω F t hB X b S M hM β h.1 h.2.2 (hL.small _ h.2.1).1 (hL.w076362 β h.1 h.2.1 (w278090 β hβ).2.1)
  have B : ∀ β ∈ S.v259673, (S.w224517 β).1 ∈ T → ∃ p, M.w678714 β p := fun β hβ h =>
    (hT L Ω F t hB X b S M hM β hβ).1 (hL.small _ h).1
  choose! p p' c h1 h2 h3 h4 h5 using A
  choose! q hq using B
  have lt : ∀ β ∈ s, b.1 (c β) < 1 := fun β hβ => (w607921 ((map_ne_zero _).mpr (h3 β hβ))).mp (by
    rw [h4 β hβ]
    exact add_pos ((K.coord L Ω F t hB X b S M hM β).2.2.2 (Finset.mem_filter.mp hβ).1).1
      ((K.coord L Ω F t hB X b S M hM _).2.2.2 (Finset.mem_filter.mp (w278090 β hβ).1).1).1)
  refine ⟨fun β => if β ∈ r then p β else if β ∈ s then p' (S.w278090 β) else q β, fun β hβ w813904 => ?_⟩
  by_cases hs : β ∈ s
  · obtain ⟨f1, -, w207706⟩ := w278090 β hs
    by_cases h : β ∈ r
    · simp only [if_pos h, if_neg ((r1 β hs).mp h), if_pos f1, w207706]
      exact ⟨h1 β hs, fun _ => ⟨c β, h3 β hs, lt β hs, h4 β hs, h5 β hs⟩⟩
    · simp only [if_neg h, if_pos hs, if_pos (not_not.mp ((r1 β hs).not.mp h))]
      refine ⟨by simpa only [w207706] using h2 _ f1, fun _ => ⟨c _, h3 _ f1, lt _ f1, ?_, (mul_comm _ _).trans (h5 _ f1)⟩⟩
      rw [h4 _ f1, w289150.v113546, w289150.v113546, w207706, add_comm]
  · simp only [if_neg hs, if_neg fun h => hs (hr h)]
    refine ⟨hq β hβ w813904, fun hf => (hs (Finset.mem_filter.mpr ⟨hβ, w813904, ((hL.small _ w813904).2.resolve_left ?_)⟩)).elim⟩
    intro h1
    unfold w753444.w278090 at hf
    split_ifs at hf with h
    · obtain ⟨γ, g1, g2, w731638⟩ := h
      exact g2 (S.w818513 (Finset.card_le_one.mp h1.le _ (Finset.mem_filter.mpr ⟨S.w093545.mpr g1, w731638⟩) _
        (Finset.mem_filter.mpr ⟨S.w093545.mpr hβ, rfl⟩)))
    · exact hf rfl

end w439130.w902588.w281130
