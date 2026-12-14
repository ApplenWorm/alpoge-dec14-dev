import P.M36065
import P.M85140

noncomputable section

namespace w439130.w902588.w281130

open Module
open scoped NNReal Classical

theorem w516669 : w445758 := by
  intro hC L K _ _ _ hK T hT
  have w597550 : ∀ f : K, IntermediateField.adjoin L {f} = ⊤ → ∀ c, f ≠ algebraMap L K c := by
    rintro _ h c rfl
    obtain ⟨x, hx, -⟩ := hK.w059386
    rw [IntermediateField.adjoin_simple_eq_bot_iff.mpr (IntermediateField.algebraMap_mem _ c)] at h
    obtain ⟨d, rfl⟩ := IntermediateField.mem_bot.mp (h ▸ IntermediateField.mem_top (x := x))
    exact hx (isAlgebraic_algebraMap d)
  have one : ∀ f : K, IntermediateField.adjoin L {f} = ⊤ →
      ∃ P : w877358 L K, P.v121985 f = -1 ∧ ∀ Q, Q ≠ P → 0 ≤ Q.v121985 f := by
    intro f hf
    have w085608 : f ≠ 0 := fun h => w597550 f hf 0 (by rw [h, map_zero])
    have h := (hC.w438562 L K f (w597550 f hf)).2
    rw [hf, IntermediateField.finrank_top, v211053.w438562, Finsupp.sum, Nat.cast_one] at h
    simp only [v432712 hC.w907986 w085608] at h
    obtain ⟨P, hP, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
    rw [← Finset.add_sum_erase _ _ hP] at h
    have h2 := Finset.sum_nonneg (s := (v964276 L f).support.erase P) fun Q _ => le_max_left 0 (-Q.v121985 f)
    refine ⟨P, by omega, fun Q hQ => not_lt.mp fun h3 => ?_⟩
    have h4 := Finset.single_le_sum (s := (v964276 L f).support.erase P) (fun Q _ => le_max_left 0 (-Q.v121985 f))
      (Finset.mem_erase.mpr ⟨hQ, Finsupp.mem_support_iff.mpr (v432712 hC.w907986 w085608 Q ▸ h3.ne)⟩)
    omega
  have z : ∀ c, T - algebraMap L K c ≠ 0 := fun c => sub_ne_zero.mpr (w597550 T hT c)
  have w744651 : T ≠ 0 := by simpa using z 0
  obtain ⟨I, w674330, w399631⟩ := one T hT
  choose P p1 p2 using fun c => one (T - algebraMap L K c)⁻¹ (by
    rw [eq_top_iff, ← hT, IntermediateField.adjoin_simple_le_iff]
    simpa using add_mem (inv_mem (IntermediateField.mem_adjoin_simple_self L (T - algebraMap L K c)⁻¹))
      (IntermediateField.algebraMap_mem _ c))
  simp only [w877358.w926864 _ hC.w633397 (z _), neg_inj, neg_nonneg] at p1 p2
  have inf : ∀ c, I.v121985 (T - algebraMap L K c) = -1 := fun c => by
    rcases eq_or_ne c 0 with rfl | hc
    · simpa using w674330
    · rw [sub_eq_add_neg, I.w762136 hC w744651, w674330]
      rw [I.v755959 hC.w633397, hC.w041664 _ _ I c hc, w674330]
      norm_num
  have fin : ∀ l c, (P l).v121985 (T - algebraMap L K c) = if l = c then 1 else 0 := fun l c => by
    split_ifs with h
    · exact h ▸ p1 l
    · have h1 := hC.w041664 _ _ (P l) _ (sub_ne_zero.mpr h)
      rw [show T - algebraMap L K c = algebraMap L K (l - c) + (T - algebraMap L K l) by rw [map_sub]; ring,
        (P l).w762136 hC ((map_ne_zero _).mpr (sub_ne_zero.mpr h)) (by rw [h1, p1]; norm_num), h1]
  have all : ∀ Q, Q ≠ I → ∃ l, Q = P l := fun Q hQ => ⟨Q.val T, not_not.mp fun h => by
    have h1 := (Q.w424189 hC (.inr (w399631 Q hQ))).resolve_left (z _)
    have h2 := p2 _ Q h
    omega⟩
  refine ⟨fun o => o.elim I P, ⟨?_, fun Q => ?_⟩, inf, fin, ?_⟩
  · rintro (_ | l) (_ | l') h
    · rfl
    · exact absurd ((inf l').symm.trans ((congrArg (w877358.v121985 · _) h).trans (p1 l'))) (by norm_num)
    · exact absurd ((inf l).symm.trans ((congrArg (w877358.v121985 · _) h.symm).trans (p1 l))) (by norm_num)
    · simpa using (fin l l').symm.trans ((congrArg (w877358.v121985 · _) h).trans (p1 l'))
  · rcases eq_or_ne Q I with rfl | h
    · exact ⟨none, rfl⟩
    · obtain ⟨l, rfl⟩ := all Q h
      exact ⟨some l, rfl⟩
  · obtain ⟨D, hD⟩ := hC.w348956 L K T (w597550 T hT)
    have h := hC.w350606 L K ⟨T, D, hD⟩
    rw [show Frame.K ⟨T, D, hD⟩ = Finsupp.single I (-2) from Finsupp.ext fun Q => ?_, v211053.v957260,
      Finsupp.sum_single_index rfl] at h
    · omega
    rcases eq_or_ne Q I with rfl | h
    · rw [hC.w381394 _ _ _ Q T⁻¹ (by rw [Q.w926864 hC.w633397 w744651, w674330, neg_neg]), Finsupp.single_eq_same]
      simp [D.leibniz_inv, hD, Q.v755959 hC.w633397, Q.w926864 hC.w633397 (pow_ne_zero 2 w744651), Q.v182947 hC.w633397 w744651, w674330]
    · obtain ⟨l, rfl⟩ := all Q h
      rw [hC.w381394 _ _ _ _ _ (p1 l), Finsupp.single_eq_of_ne h]
      simp [hD, w877358.v976526 _ hC.w633397]

end w439130.w902588.w281130
