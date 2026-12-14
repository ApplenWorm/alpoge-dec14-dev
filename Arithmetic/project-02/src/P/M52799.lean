import P.M36065
import P.M85140

noncomputable section

namespace w439130.w902588.w281130

open Module
open scoped NNReal Classical

theorem w351583 : w881213 := by
  intro K hN w924505 hH hT w436837 L Ω F _ _ _ _ _ _ t hB hg C b
  have main : ∀ (n : ℕ) (S : w753444 L) (M : w289150 Ω F S), S.n = n → w690427 b.1 M →
      ∃ (S' : w753444 L) (M' : w289150 Ω F S'), w690427 b.1 M' ∧ S'.w252693 ∧ ∀ j, w668408 L b.1 j → M.v601406 j → M'.v601406 j := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    rintro S M rfl hM
    have hM' := K.fill L Ω F t hB C.X b S M hM
    have step : (∃ (S' : w753444 L) (M' : w289150 Ω F S'), w690427 b.1 M' ∧ S'.n < S.n ∧
        ∀ j, w668408 L b.1 j → M.v601406 j → M'.v601406 j) →
        ∃ (S' : w753444 L) (M' : w289150 Ω F S'), w690427 b.1 M' ∧ S'.w252693 ∧ ∀ j, w668408 L b.1 j → M.v601406 j → M'.v601406 j := by
      rintro ⟨S₁, M₁, h1, h2, h3⟩
      obtain ⟨S₂, M₂, h4, h5, w911673⟩ := ih _ h2 S₁ M₁ rfl h1
      exact ⟨S₂, M₂, h4, h5, fun j hj h => w911673 j hj (h3 j hj h)⟩
    by_cases hS : S.v562112
    swap
    · exact step (hT L Ω F t hB hg C.X b S M hM' hS)
    by_cases hc : ∃ β ∈ S.v259673, S.d β.1 = 0 ∧ S.d (S.w224517 β).1 = 0
    · exact step (w436837 L Ω F t hB hg C.X b S M hM' hS hc)
    obtain ⟨E, S', M', e, new, hE, hq, h', R, hj⟩ := hH L Ω F t hB C.X b S M hM (· ≠ 0)
    obtain ⟨r1, -, r2⟩ := w924505 L Ω F S S' M M' e E new hE R
    have w144029 : S'.v562112 := fun i' => by
      rcases R.all i' with ⟨i, rfl⟩ | ⟨β, hβ, rfl⟩
      · rw [r1, e.w236986]
        exact hS i
      · exact ⟨(r2 β hβ).1.ge, fun _ => (R.w215328 β hβ).2.1⟩
    have w570199 : ∀ β ∈ S.v259673, (S'.d (e.up β).1 = 0 ↔ S'.d (S'.w224517 (e.up β)).1 ≠ 0) := by
      intro β hβ
      rw [e.fst, r1]
      by_cases h1 : β ∈ E
      · rw [(R.cut β h1).1, (r2 β h1).1]
        simpa using ((hq β hβ).mp (.inl h1)).1
      by_cases h2 : S.w224517 β ∈ E
      · have := (R.cut _ h2).2
        rw [S.w460929] at this
        rw [this, (r2 _ h2).1]
        simpa using ((hq β hβ).mp (.inr h2)).1
      · rw [R.keep β h1 h2, e.fst, r1]
        have h3 := (hq β hβ).not.mp (not_or.mpr ⟨h1, h2⟩)
        exact ⟨fun h h' => hc ⟨β, hβ, h, h'⟩, fun h => not_not.mp fun h' => h3 ⟨h', h⟩⟩
    refine ⟨S', M', h', ⟨w144029, fun β' hβ' => ?_⟩, hj⟩
    refine Iff.trans ?_ ⟨fun h => lt_of_le_of_ne (w144029 _).1 (Ne.symm h), ne_of_gt⟩
    rcases R.all β'.1 with ⟨i, hi⟩ | ⟨β, hβ, hi⟩
    · obtain ⟨β, rfl⟩ := e.w069986 β' i hi.symm
      exact w570199 β ((R.nodes β).mp hβ')
    · rcases ((r2 β hβ).2 β' hβ').mp hi.symm with rfl | rfl <;> rw [S'.w460929]
      · exact iff_not_comm.mp (w570199 β (hE β hβ).1)
      · exact iff_not_comm.mp (w570199 _ (S.w093545.mpr (hE β hβ).1))
  obtain ⟨S, M, hM, hK⟩ := (hN L Ω F t hB hg C).1 b
  obtain ⟨S', M', h1, h2, h3⟩ := main _ S M rfl hM.pre
  refine ⟨S', M', K.fill L Ω F t hB C.X b S' M' h1, h2, fun γ hγ =>
    h3 ⟨C.ρ γ, γ.toRingEquiv, C.w144029 γ⟩ ⟨fun c => ?_, fun c => (hγ c).symm⟩ (hK γ hγ)⟩
  exact γ.commutes ⟨algebraMap L Ω c, C.N.1.algebraMap_mem (algebraMap L _ c)⟩

end w439130.w902588.w281130
