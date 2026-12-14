import P.M82316
import P.M33241
import P.M32220
import P.M18351

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem w749277 : w031680 := by
  intro hC hK w436837 hG L Ω F _ _ _ _ _ _ b S V hb hV f hn
  have k := hK L Ω F b S V hb hV
  have ch := w436837 L Ω F b S V hb hV f hn.full
  let e := Fintype.equivFin S.ι
  let B := S.v259673.filter fun β => e β.1 < e (S.w224517 β).1
  have w734432 : ∀ β, β ∈ B ↔ β ∈ S.v259673 ∧ e β.1 < e (S.w224517 β).1 := fun β => Finset.mem_filter
  have w881442 : ∀ β ∈ S.v259673, β ∉ B ↔ S.w224517 β ∈ B := fun β hβ => by
    have := e.injective.ne (S.other β (S.w842525.1 hβ))
    rw [w734432, w734432, S.w093545, S.w460929]
    simp only [hβ, true_and]
    omega
  have card : S.v259673.card = 2 * B.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := S.v259673) fun β => e β.1 < e (S.w224517 β).1
    have h2 : (S.v259673.filter fun β => ¬e β.1 < e (S.w224517 β).1) = B.image S.w224517 := by
      ext β
      rw [Finset.mem_filter, Finset.mem_image]
      refine ⟨fun h => ⟨S.w224517 β, (w881442 β h.1).1 fun hh => h.2 ((w734432 β).1 hh).2, S.w460929 β⟩, ?_⟩
      rintro ⟨γ, hγ, rfl⟩
      have h3 := (w734432 γ).1 hγ
      exact ⟨S.w093545.2 h3.1, by rw [S.w460929]; exact h3.2.not_gt⟩
    rw [h2, Finset.card_image_of_injective _ S.w818513] at h1
    exact h1.symm.trans (two_mul _).symm
  obtain ⟨h1, h2⟩ := hG L Ω F b S V hb hV f B S.w224517 hn.full fun β hβ =>
    ⟨hn.glue β ((w734432 β).1 hβ).1, fun h => (w881442 β ((w734432 β).1 hβ).1).2 h hβ⟩
  have h3 := hn.count
  have w069986 := fun q hq (h : ∀ β ∈ S.v259673, β.2.val (q β.1) = (S.w224517 β).2.val (q (S.w224517 β).1)) =>
    h2 (by omega) q hq fun β hβ => h β ((w734432 β).1 hβ).1
  refine ⟨by omega, w069986, fun β β' hβ => ⟨fun h => by_contra fun w713276 => ?_, ?_⟩⟩
  · let χ : S.w931005 → L := fun γ => if γ = β ∨ γ = S.w224517 β then 1 else 0
    let T : Finset S.w931005 := insert β (insert β' S.v259673)
    have w294984 : ∀ γ ∈ T, V.w799124 f γ := fun γ hγ => by
      rcases Finset.mem_insert.1 hγ with rfl | hγ
      · exact hβ
      rcases Finset.mem_insert.1 hγ with rfl | hγ
      · exact h.2.1
      · exact (hn.glue γ hγ).1
    have : ∀ i, ∃ q : S.K i, (∀ P, V.w799124 f ⟨i, P⟩ → P.v494659 0 q) ∧ ∀ P, ⟨i, P⟩ ∈ T → P.val q = χ ⟨i, P⟩ := fun i => by
      obtain ⟨Q, hQ⟩ := w735181 hC ((k.w290733 i f).1 (ch.w290733 i)).2
      obtain ⟨q, w087246, w105579⟩ := hC.w803016 L (S.K i) (T.preimage (fun P => (⟨i, P⟩ : S.w931005))
        (sigma_mk_injective (β := fun i => w877358 L (S.K i))).injOn) Q
        (fun P => algebraMap L _ (χ ⟨i, P⟩)) (fun _ => 1) fun hh => hQ (w294984 ⟨i, Q⟩ (Finset.mem_preimage.1 hh))
      simp only [Finset.mem_preimage, w263539 hC] at w087246 w105579
      refine ⟨q, fun P hP => ?_, fun P hP => (w087246 P hP).2⟩
      by_cases hT : ⟨i, P⟩ ∈ T
      · exact (w087246 P hT).1
      · exact w105579 P hT (by rintro rfl; exact hQ hP)
    choose q w087246 w105579 using this
    obtain ⟨a, ha, hq⟩ := w069986 q (fun γ hγ => w087246 _ _ hγ) fun γ hγ => by
      rw [w105579 _ _ (by simp [T, hγ]), w105579 _ _ (by simp [T, S.w093545.2 hγ])]
      refine if_congr (or_comm.trans (or_congr ?_ S.w818513.eq_iff.symm)) rfl rfl
      exact ⟨fun h => by rw [show γ = _ from h]; exact S.w460929 β, fun h => by rw [← h]; exact (S.w460929 γ).symm⟩
    have h4 := h.2.2 a ha
    unfold w815563.ev at h4
    rw [hq, hq, w105579 _ _ (by simp [T]), w105579 _ _ (by simp [T])] at h4
    simp [χ, w713276] at h4
  · rintro (rfl | rfl)
    · exact w890668 V hβ
    · by_cases h : β ∈ S.v259673
      · exact hn.glue β h
      · rw [S.w104225.1 h]; exact w890668 V hβ

end w439130.w902588.w984841
