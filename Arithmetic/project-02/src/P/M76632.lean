import P.M82316

noncomputable section

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem w455487 : w568818 := by
  intro hC w669937 w188932 hRK hDA hNO w003307 w146159
  intro L Ω F _ _ _ _ _ _ b S V hb hV
  intro f X hN w163184
  have hK : V.w032377 b := hRK L Ω F b S V hb hV
  obtain ⟨sp, w732136, w005232, w362383⟩ := w146159 L Ω F b S V hb hV f hN
  obtain ⟨w725415, -, -⟩ := hNO L Ω F b S V hb hV f hN
  have w684414 : ∀ β : S.w931005, (fun x => sp x = S.w224517 β ∨ sp x = S.w224517 (S.w224517 β)) =
      fun x => sp x = β ∨ sp x = S.w224517 β := fun β => by
    funext x
    rw [S.w460929]
    exact propext or_comm
  have w925635 : ∀ β ∈ S.v259673, S.w224517 β ≠ β := by
    intro β hβ
    unfold w753444.v259673 at hβ
    rw [Set.Finite.mem_toFinset] at hβ
    exact hβ
  have w714117 : ∀ β ∈ S.v259673, S.w224517 β ∈ S.v259673 := by
    intro β hβ
    unfold w753444.v259673
    rw [Set.Finite.mem_toFinset]
    show S.w224517 (S.w224517 β) ≠ S.w224517 β
    rw [S.w460929]
    exact fun h => w925635 β hβ h.symm
  have w484628 : ∀ β ∈ S.v259673, ∃ x ∈ V.Loc β (fun x => sp x = β ∨ sp x = S.w224517 β),
      ∃ y ∈ V.Loc β (fun x => sp x = β ∨ sp x = S.w224517 β), β.2.v121985 (V.red β.1 x) = 1 ∧
      (S.w224517 β).2.v121985 (V.red (S.w224517 β).1 y) = 1 ∧ ∃ c, c ≠ 0 ∧ b c < 1 ∧ x * y = algebraMap Ω F c := by
    intro β hβ
    obtain ⟨t, ht⟩ := w163184 β hβ
    have hC' : (fun x => sp x = β ∨ sp x = S.w224517 β) = V.w056596 b f β := funext fun x => propext (w005232 β hβ x)
    have hg2 : V.Germ b (S.w224517 β) (fun x => sp x = β ∨ sp x = S.w224517 β) := by
      rw [← w684414 β]
      exact w732136 (S.w224517 β)
    exact w003307 L Ω F b S V hb hV β hβ _ t (w732136 β) hg2 (by rw [hC']; exact ht)
  have hlift : ∀ β : S.w931005, ∃ a ∈ V.Loc β (fun x => sp x = β ∨ sp x = S.w224517 β),
      β.2.v121985 (V.red β.1 a) = 1 := by
    intro β
    have hp := β.2.w768506 hC.w477299
    obtain ⟨a, ha, hr, -⟩ := (w732136 β).lift β.2.v901826 (Or.inr (by rw [hp]; norm_num))
    exact ⟨a, ha, by rw [hr]; exact hp⟩
  choose P hP1 hP2 using hlift
  choose! w161148 hX1 w007744 w722820 hX2 w594193 hc using w484628
  let o := Fintype.equivFin S.ι
  obtain ⟨par, hpd⟩ : ∃ par : S.w931005 → F, ∀ β, par β = if β ∈ S.v259673 then
      (if o β.1 < o (S.w224517 β).1 then w161148 β else w007744 (S.w224517 β)) else P β := ⟨_, fun _ => rfl⟩
  refine ⟨sp, par,
    { tow398337 := hV
      group := fun i a => (hK.w321506 i).2 a
      w107538 := ?_
      w571671 := fun β => (w732136 β).w571671
      value := fun β a ha => (w732136 β).value a ha
      lift := fun β y hy => (w732136 β).lift y hy
      slope := ?_
      par := ?_
      centre := w362383
      count := w725415
      dim := hDA L Ω F b S V hb hV }⟩
  · intro i a h1 h2 g
    have hz := hK.w764543 i
    have hnc := ((w669937 L Ω F b hb (V.v i) (V.z i)).2 hz).2.2.1
    exact w188932 L Ω F b hb (V.v i) (V.z i) a hz (hC.w438562 Ω F (V.z i) hnc).1 h1 h2 g
  · intro β a c c' h1 h2
    have ha : a ≠ 0 := by
      rintro rfl
      simp at h1
    refine Eq.trans ((w732136 β).slope a ha) ?_
    dsimp only
    rw [hK.w697669 β a c h1]
    split_ifs with hβ
    · rw [hK.w697669 (S.w224517 β) a c' h2]
    · rfl
  · intro β
    dsimp only
    by_cases hβ : β ∈ S.v259673
    · have hβ' := w714117 β hβ
      have w713276 : β.1 ≠ (S.w224517 β).1 := (S.other β (w925635 β hβ)).symm
      have hne' : o β.1 ≠ o (S.w224517 β).1 := fun h => w713276 (o.injective h)
      rcases lt_or_gt_of_ne hne' with hlt | hlt
      · have e1 : par β = w161148 β := by rw [hpd, if_pos hβ, if_pos hlt]
        have e2 : par (S.w224517 β) = w007744 β := by
          rw [hpd, if_pos hβ', S.w460929,  if_neg (not_lt.2 hlt.le)]
        obtain ⟨c, hc0, hc1, hxy⟩ := hc    β hβ
        refine ⟨?_, ?_, fun _ => ⟨c, hc0,  hc1, ?_⟩⟩
        · rw [e1]
          exact hX1 β hβ
        · rw [e1]
          exact hX2 β hβ
        · rw [e1, e2]
          exact hxy
      · have e1 : par β = w007744 (S.w224517 β) := by rw [hpd, if_pos hβ, if_neg (not_lt.2 hlt.le)]
        have e2 : par (S.w224517 β) = w161148 (S.w224517 β) := by
          rw [hpd, if_pos hβ', S.w460929, if_pos       hlt]
        obtain ⟨c, hc0, hc1, hxy⟩ := hc (S.w224517     β) hβ'
        refine ⟨?_, ?_, fun _ => ⟨c, hc0, hc1,         ?_⟩⟩
        · rw [e1]
          have h := w722820 (S.w224517 β) hβ'
          rw [w684414 β, w890754] at h
          exact h
        · rw [e1]
          have h := w594193 (S.w224517 β) hβ'
          rw [S.w460929] at h
          exact h
        · rw [e1, e2, mul_comm]
          exact hxy
    · have e1 : par β = P β := by rw [hpd, if_neg hβ]
      refine ⟨?_, ?_, fun h => absurd h hβ⟩
      · rw [e1]
        exact hP1 β
      · rw [e1]
        exact hP2 β

end w439130.w902588.w984841
