import P.M62789

noncomputable section

namespace w439130.w893729.Loc

open Module w902588 Val
open scoped NNReal Classical

theorem w653118 : w948755 := by
  intro T hD L Ω F _ _ _ _ _ _ t hB X b S M hM U μ w310890 μ1 h
  obtain ⟨S', M', e, h', p1, -, p2, w042049⟩ := T.drop L Ω F t hB X b S M hM U h.w576357
  have out : ∀ i, e.ι i ∉ U := fun i => (p1 _).mpr ⟨i, rfl⟩
  obtain ⟨nd, dg⟩ := hD L Ω F S S' M M' e U h.two p2 out
  have sk := T.loc.skel L S
  have w908068 := T.loc.skel L S'
  have ou : ∀ β, (e.up β).1 ∉ U := fun β => e.fst β ▸ out _
  have w396367 : ∀ β : S'.w931005, S'.d β.1 = S.d (e.up β).1 := fun β => by rw [e.fst, dg]
  have hS : S'.w252693 := ⟨fun i => by rw [dg, ← e.w236986]; exact h.w144029 _, fun β hβ => by
    rw [w396367, w396367, p2]
    exact h.alt _ ((nd β).mp hβ) (ou β)⟩
  have w169351 : ∀ β ∈ S'.v259673, (S.w224517 (e.up (S'.w224517 β))).1 ∈ U ↔ (S.w224517 (e.up β)).1 ∈ U := fun β hβ => by
    rw [p2, w753444.next]
    split_ifs with h1
    · obtain ⟨f1, -, -, w816711⟩ := sk.2.2.2.1 _ ((nd β).mp hβ) (h.two _ h1)
      rw [(w816711 _ (S.w093545.mpr f1)).mpr (.inr rfl)]
    · rw [S.w460929]
      exact iff_of_false (ou β) h1
  have en : ∀ β ∈ S'.w076362, e.up β ∈ S.w076362 := fun β hβ => by
    obtain ⟨a1, a2⟩ := Finset.mem_filter.mp hβ
    exact Finset.mem_filter.mpr ⟨(nd β).mp a1, w396367 β ▸ a2⟩
  have ha : ∀ β ∈ S'.w076362, S'.w278090 β ∈ S'.w076362 ∧
      ((S.w224517 (e.up β)).1 ∈ U ↔ (S.w224517 (e.up (S'.w278090 β))).1 ∉ U) := fun β hβ => by
    obtain ⟨a1, a2⟩ := Finset.mem_filter.mp hβ
    obtain ⟨v2, e2⟩ := (w908068.2.2.2.2.1 hS β a1).2 hβ
    obtain ⟨f1, f2, -, w816711⟩ := w908068.2.2.2.1 β a1 v2
    have w802905 := S'.w093545.mpr a1
    have w538570 := S'.w093545.mpr f1
    refine ⟨e2, ?_⟩
    rw [← w169351 β a1, ← w169351 _ f1]
    refine h.one _ ((nd _).mp w802905) _ ((nd _).mp w538570) (fun h1 => f2 (S'.w818513 (e.up.injective h1)).symm)
      (by rw [e.fst, e.fst, (w816711 _ w538570).mpr (.inr rfl)]) (ou _) ?_
    rw [← w396367]
    exact (hS.2 _ w802905).mpr (by rwa [S'.w460929])
  refine ⟨S', M', S'.w076362.filter fun β => (S.w224517 (e.up β)).1 ∈ U, h', hS, ⟨Finset.filter_subset _ _, fun β hβ => ?_⟩,
    ⟨w310890, μ1⟩, fun β hβ => ?_⟩
  · simp only [Finset.mem_filter (s := S'.w076362), hβ, (ha β hβ).1, true_and]
    exact (ha β hβ).2
  · obtain ⟨a1, a2⟩ := Finset.mem_filter.mp hβ
    have a3 := (ha β a1).2.mp a2
    have l1 := h.len _ (en β a1)
    have w079641 := h.len _ (en _ (ha β a1).1)
    have n1 := (Finset.mem_filter.mp a1).1
    rw [if_pos a2] at l1
    rw [if_neg a3] at w079641
    rw [w042049 _ (Finset.mem_filter.mp (ha β a1).1).1, if_neg a3, w042049 β n1, if_pos a2, w289150.v113546]
    have := ((T.loc.coord L Ω F t hB X b S M hM _).2.2.2 (sk.2.2.2.1 _ ((nd β).mp n1) (h.two _ a2)).1).1
    exact ⟨w079641, by linarith⟩

end w439130.w893729.Loc
