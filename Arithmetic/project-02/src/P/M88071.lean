import P.M82316
import P.M32220

namespace w439130.w902588.w984841

open Module
open scoped NNReal Classical

private theorem v767216 {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F] (cl : w325526)
    (P : w877358 k F) : P.val 0 = 0 := (P.v089108 cl (Or.inl rfl)).2 (Or.inl rfl)

private theorem w481346 {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]
    {P : w877358 k F} {a : F} (h : P.v121985 a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h P.v511322

theorem w683188 : w784669 := by
  intro hC hG L Ω F _ _ _ _ _ _ b S V hb hV f R hf ⟨hreg, hap⟩
  have K := hC L Ω F b S V hb hV f hf
  let T : S.w931005 → Finset S.w931005 := fun β => (K.fin β).toFinset.erase β
  have mem : ∀ β γ, γ ∈ T β ↔ γ ≠ β ∧ V.w993481 Ω f β γ := fun β γ => by simp [T]
  let π : S.w931005 → S.w931005 := fun γ => if h : ∃ β ∈ R, γ ∈ T β then h.choose else γ
  have := (hG L Ω F b S V hb hV f (R.biUnion T) π hf fun γ hγ => by
    have h := Finset.mem_biUnion.1 hγ
    have e : π γ = h.choose := dif_pos h
    obtain ⟨h1, h2⟩ := h.choose_spec
    rw [e]
    refine ⟨w399714 ((mem _ _).1 h2).2, fun h3 => ?_⟩
    obtain ⟨β, hβ, h4⟩ := Finset.mem_biUnion.1 h3
    exact ((mem _ _).1 h4).1 (hap _ hβ _ h1 ((mem _ _).1 h4).2).symm).1
  rw [Finset.card_biUnion fun β hβ β' hβ' w713276 => Finset.disjoint_left.2 fun γ h h' =>
    w713276 (hap _ hβ _ hβ' (w230638 ((mem _ _).1 h).2 (w399714 ((mem _ _).1 h').2)))] at this
  have e : ∑ β ∈ R, ((V.o097893 Ω f β : ℤ) - 1) = ∑ β ∈ R, ((T β).card : ℤ) := Finset.sum_congr rfl fun β hβ => by
    have := Finset.card_erase_add_one ((K.fin β).mem_toFinset.2 (w890668 V (hreg β hβ)))
    rw [w815563.o097893, Set.ncard_eq_toFinset_card _ (K.fin β), ← this]
    push_cast
    ring
  rw [e]
  exact_mod_cast this

end w439130.w902588.w984841
