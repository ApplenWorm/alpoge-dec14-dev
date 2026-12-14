module

public import P.M97387
public import P.M59638
public import P.M27767
public import P.M82141

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace w920300.w379801.w976278
open w357961 w903466 v767560 w080701 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {c : v916385 h.toExt} {p : v921748 L}
  (S : w379801 h c p)

theorem w455550 {u u' u'' α β β' : h.W.M.F} (hu : v690086.w950391 h u) (hu' : v690086.w950391 h u')
    (hu'' : v690086.w950391 h u'') (w013774 : w560912.w880964 u u') (w946359 : w560912.w880964 u u'') (hα : w560912.w746031 u u' α)
    (hβ' : w560912.w746031 u u' β') (hβ : w560912.w746031 u u'' β) {o : ℝ} (hd : dist (β ⊞₂ u) (β' ⊞₂ u) ≤ o) :
    w530770 (S.v040221 α) (S.v040221 β) ≤ w530770 (S.v040221 α) (S.v040221 β') + w225675 α * o := by
  obtain ⟨-, -, hb⟩ := w300501.w965826 S hu hu'' w946359 hβ
  obtain ⟨w131320, -, hb'⟩ := w300501.w965826 S hu hu' w013774 hβ'
  obtain ⟨hka, -, -⟩ := w300501.w965826 S hu hu' w013774 hα
  have hr' := w300501.w382473 S hu hu' w013774
  have hd' : dist (S.v040221 (β ⊞₂ u)) (S.v040221 (β' ⊞₂ u)) ≤ o := (w507421.w429674 S.res _ _).trans hd
  rw [hb, hb'] at hd'
  have h1 : w530770 (S.v040221 β ⊞₂ S.v040221 u) (S.v040221 α) - w530770 (S.v040221 β' ⊞₂ S.v040221 u) (S.v040221 α) ≤
      dist (S.v040221 β ⊞₂ S.v040221 u) (S.v040221 β' ⊞₂ S.v040221 u) * w225675 (S.v040221 α) :=
    w883580.w000746 (S.v040221 β ⊞₂ S.v040221 u) (S.v040221 β' ⊞₂ S.v040221 u) (S.v040221 α)
  have hn : w225675 (S.v040221 α) = w225675 α := (w507421.w194888 S.res α).2
  have h2 : w530770 (S.v040221 α) (S.v040221 β' ⊞₂ S.v040221 u) = w530770 (S.v040221 α) (S.v040221 β') + w530770 (S.v040221 α) (S.v040221 u) :=
    hr'.w828581 w131320 hka
  have h3 : w530770 (S.v040221 α) (S.v040221 β) + w530770 (S.v040221 α) (S.v040221 u) ≤ w530770 (S.v040221 α) (S.v040221 β ⊞₂ S.v040221 u) :=
    w903466.w828581 (S.v040221 α) (S.v040221 β) (S.v040221 u)
  have h4 : dist (S.v040221 β ⊞₂ S.v040221 u) (S.v040221 β' ⊞₂ S.v040221 u) * w225675 α ≤ o * w225675 α :=
    mul_le_mul_of_nonneg_right hd' (w603083 α)
  rw [w044525 (S.v040221 β ⊞₂ S.v040221 u), w044525 (S.v040221 β' ⊞₂ S.v040221 u), hn] at h1
  linarith

end w920300.w379801.w976278
