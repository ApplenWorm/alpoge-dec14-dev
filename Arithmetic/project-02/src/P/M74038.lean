import P.M82316

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem w606513 : w786253 := by
  intro hA hS hT w177481 hB hF hI L Ω F _ _ _ _ _ _ t ht C
  obtain ⟨B, w713276, hr, -⟩ := hB L Ω F t ht C
  obtain ⟨a, a0, ha⟩ := (hA.mean L Ω t ht).both _ _ (hF L Ω F t ht C.X.x B) (hI L Ω F t ht C)
  have key : ∀ b : w267866 L t, b.1 a = 1 → ∃ (S : w753444 L) (M : w289150 Ω F S), w887255 C.X b.1 M ∧ S.v259673 = ∅ ∧
      ∀ w, (∃ i, M.v i = w) ↔ w549286 b.1 w C.X.x := fun b h => by
    obtain ⟨S, M, hM, hw, hn⟩ := hT L Ω F b.1 (hS L Ω t ht b) C.X B w713276 hr
    have hw' : ∀ w, (∃ i, M.v i = w) ↔ w549286 b.1 w C.X.x := fun w => (hw w).trans
      ⟨fun ⟨π, hπ, hg⟩ => ((ha b h).1 π hπ w).1 hg, fun hg => w713276.imp fun π hπ => ⟨hπ, ((ha b h).1 π hπ w).2 hg⟩⟩
    refine ⟨S, M, hM, Finset.eq_empty_of_forall_notMem fun β hβ => ?_, hw'⟩
    obtain ⟨c, hc⟩ := hn β hβ
    exact hc (((hw' _).1 ⟨_, rfl⟩ c).2.trans ((hw' _).1 ⟨_, rfl⟩ c).2.symm)
  refine ⟨⟨a, a0, fun b h => ?_⟩, a, a0, fun b h => ?_⟩
  · obtain ⟨S, M, hM, hn, hw⟩ := key b h
    refine ⟨S, M, hM, hn, fun γ hγ i f hf => (ha b h).2 γ hγ f (fun w hg => ?_) _ ((hw _).1 ⟨i, rfl⟩)⟩
    obtain ⟨j, rfl⟩ := (hw w).2 hg
    have := w177481 L Ω F b.1 (hS L Ω t ht b) C.X S M hM {i} ⟨i, rfl⟩ fun β hβ => by
      rwa [S.w104225.1 (by simp [hn])]
    rwa [show j = i from Set.eq_univ_iff_forall.1 this j]
  · obtain ⟨S, M, hM, -, hw⟩ := key b h
    exact ⟨S, M, hM, fun i => (hw _).1 ⟨i, rfl⟩⟩

end w439130.w902588.w984841
