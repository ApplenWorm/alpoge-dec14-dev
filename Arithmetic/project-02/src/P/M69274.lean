import P.M62789

noncomputable section

namespace w439130.w893729.Loc

open Module w902588 Val
open scoped NNReal Classical

theorem w714054 : w132177 := by
  intro T L Ω F _ _ _ _ _ _ t hB X b S M hM β
  have hC := T.w537204.w482450
  have hm := T.loc.fill L Ω F t hB X b S M hM
  have R := M.ring hC β
  have x1 : M.par β ∈ M.ring hC β := (hM.par β).1
  have w223984 : M.par (S.w224517 β) ∈ M.ring hC β := by
    have := (hM.par (S.w224517 β)).1
    rwa [M.w873980] at this
  have ev : ∀ a ∈ M.v129527 β, ∀ a' ∈ M.v129527 β, M.ev β (a + a') = M.ev β a + M.ev β a' ∧
      M.ev β (a * a') = M.ev β a * M.ev β a' := fun a h a' h' => by
    simp only [w815563.ev]
    rw [hM.w315292 _ _ _ h.2.1 h'.2.1, hM.w574632 _ _ _ h.2.1 h'.2.1]
    exact ⟨w877358.v854966 _ hC.w633397 hC.w252861 hC.w041664 hC.w701526 (hm.value β a h).1 (hm.value β a' h').1,
      w877358.v939105 _ hC.w633397 hC.w252861 hC.w041664 hC.w701526 (hm.value β a h).1 (hm.value β a' h').1⟩
  have e0 : ∀ γ, M.ev γ (M.par γ) = 0 := fun γ =>
    (w877358.v089108 _ hC (hm.value γ _ (hM.par γ).1).1).mpr (.inr (hM.par γ).2.1.ge)
  refine ⟨fun a => ?_, ⟨0, (M.ring hC β).zero_mem, 0, (M.ring hC β).zero_mem, by simp⟩, ?_, ?_, ?_, fun c hc a ha => ?_,
    ev, fun hn a h a' h' => ?_⟩
  · simp only [w360801, M.w873980, S.w460929]
    constructor <;> rintro ⟨u, hu, v, w573381, rfl⟩ <;> exact ⟨v, w573381, u, hu, add_comm _ _⟩
  · rintro _ _ ⟨u, hu, v, w573381, rfl⟩ ⟨u', hu', v', hv', rfl⟩
    exact ⟨u + u', (M.ring hC β).add_mem hu hu', v + v', (M.ring hC β).add_mem w573381 hv', by ring⟩
  · rintro a ha _ ⟨u, hu, v, w573381, rfl⟩
    exact ⟨a * u, (M.ring hC β).mul_mem ha hu, a * v, (M.ring hC β).mul_mem ha w573381, by ring⟩
  · rintro _ ⟨u, hu, v, w573381, rfl⟩
    have a1 := (M.ring hC β).mul_mem x1 hu
    have a2 := (M.ring hC β).mul_mem w223984 w573381
    refine ⟨(M.ring hC β).add_mem a1 a2, ?_⟩
    have : M.ev β (M.par (S.w224517 β)) = 0 := (hm.w901253 (fun c hc => b.v328374 hc) w223984).trans (e0 _)
    rw [(ev _ a1 _ a2).1, (ev _ x1 _ hu).2, (ev _ w223984 _ w573381).2, e0, this]
    simp
  · rw [Algebra.smul_def]
    exact (M.ring hC β).mul_mem (M.w766522 hC hM.tow398337 β hc) ha
  · obtain ⟨c, -, c1, c2⟩ := (hM.par β).2.2 hn
    have a1 := (M.ring hC β).mul_mem x1 h
    have a2 := (M.ring hC β).mul_mem w223984 h'
    have : M.v β.1 (M.par (S.w224517 β)) < 1 := by
      have := congrArg (M.v β.1) c2
      rw [map_mul, (T.loc.coord L Ω F t hB X b S M hM β).2.2.1, one_mul, hM.ext] at this
      rwa [this]
    rw [hM.w315292 _ _ _ a1.2.1 a2.2.1, hM.w574632 _ _ _ x1.2.1 h.2.1, hM.w574632 _ _ _ w223984.2.1 h'.2.1,
      (hM.w156057 _ _ this.le).mpr this, zero_mul, add_zero]

end w439130.w893729.Loc
