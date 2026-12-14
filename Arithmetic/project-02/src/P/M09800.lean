import P.M76733
import P.M21458

noncomputable section

namespace w439130.w902588.v819083

open Module IntermediateField

namespace w579306

theorem w585754 {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsAlgClosed Ω]
    {t : F} (h : IsAlgebraic Ω t) : ∃ c, algebraMap Ω F c = t := by
  have : Algebra.IsAlgebraic Ω Ω⟮t⟯ := isAlgebraic_adjoin_simple h.isIntegral
  have ht : t ∈ (⊥ : IntermediateField Ω F) :=
    eq_bot_of_isAlgClosed_of_isAlgebraic Ω⟮t⟯ ▸ mem_adjoin_simple_self Ω t
  exact mem_bot.1 ht

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [w030724 Ω F]

theorem w403522 (cl : w325526) (X : Frame Ω F) {q₁ q₂ : F} (h₁ : q₁ ∈ w169090 Ω X.K)
    (h₂ : q₂ ∈ w169090 Ω X.K) (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) :
    (v964276 Ω (q₂ / q₁)).w438562 ≤ 2 * (w236986 Ω F : ℤ) - 2 := by
  classical
  rw [cl.w335429] at h₁ h₂
  have w795580 : (X.K + v964276 Ω q₁).v957260 = 2 * (w236986 Ω F : ℤ) - 2 := by
    rw [v211053.w763942, cl.w350606 Ω F X, cl.w962636 Ω F q₁ hq₁, add_zero]
  have ht : q₂ / q₁ ≠ 0 := div_ne_zero hq₂ hq₁
  have w167635 : ∀ P : w877358 Ω F, max 0 (-(v964276 Ω (q₂ / q₁) P)) ≤ (X.K + v964276 Ω q₁) P := fun P => by
    have a₁ := (P.w428718 hq₁).1 (h₁ P)
    have a₂ := (P.w428718 hq₂).1 (h₂ P)
    rw [Finsupp.add_apply, v432712 cl.w907986 hq₁, v432712 cl.w907986 ht,
      P.w620740 cl.w633397 hq₂ hq₁]
    omega
  rw [← w795580]
  unfold v211053.w438562 v211053.v957260
  rw [Finsupp.sum_of_support_subset _ Finset.subset_union_left _ fun _ _ => by simp,
    Finsupp.sum_of_support_subset _ Finset.subset_union_right _ fun _ _ => rfl]
  exact Finset.sum_le_sum fun P _ => w167635 P

end w579306

theorem w916039 : w338771 := by
  intro w537204 _ form g hg Ω F _ _ _ _ hG
  have := hG.w482450
  have := hG.w482450.w026728
  have cl := w537204.w482450
  obtain ⟨-, w477261, -⟩ := form g hg Ω F hG
  obtain ⟨x, hxU, hxc⟩ : ∃ x ∈ w960936 Ω F, ∀ c : Ω, x ≠ algebraMap Ω F c := by
    by_contra h
    push Not at h
    obtain ⟨y, hy, -⟩ := hG.w482450.w059386
    have hle : Submodule.span Ω (w960936 Ω F : Set F) ≤ LinearMap.range (Algebra.linearMap Ω F) :=
      Submodule.span_le.2 fun u hu => by
        obtain ⟨c, hc⟩ := h u hu
        exact ⟨c, hc.symm⟩
    obtain ⟨c, hc⟩ := hle (w477261 ▸ Submodule.mem_top : y ∈ Submodule.span Ω (w960936 Ω F : Set F))
    exact hy (hc ▸ isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := cl.w348956 Ω F x hxc
  let X : Frame Ω F := ⟨x, D, hD⟩
  have hst := w579306.w350131 cl X hxU
  have w227885 := cl.w263489 Ω F X 0
  rw [sub_zero, show (0 : v211053 Ω F).v957260 = 0 from Finsupp.sum_zero_index, hG.w858492] at w227885
  have hdim : 2 ≤ finrank Ω (w169090 Ω X.K) := by omega
  have := cl.w581873 Ω F X.K
  have w713276 : w169090 Ω X.K ≠ ⊥ := fun h => by
    rw [h, finrank_bot] at hdim
    omega
  obtain ⟨v, w573381, w961853⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w713276
  obtain ⟨q₁, w063902, w500296, w063513⟩ :=
    w579306.w879179 w477261 hst (W := ⊥) w573381 (by rwa [Submodule.mem_bot])
  have w775272 : q₁ ≠ 0 := by rwa [Submodule.mem_bot] at w063513
  obtain ⟨v', hv', w933284⟩ : ∃ v ∈ w169090 Ω X.K, v ∉ Submodule.span Ω {q₁} := by
    by_contra h
    push Not at h
    have := (Submodule.finrank_mono h).trans (finrank_span_singleton w775272).le
    omega
  obtain ⟨q₂, w281578, w559145, w197300⟩ := w579306.w879179 w477261 hst hv' w933284
  have w373966 : q₂ ≠ 0 := fun h => w197300 (h ▸ Submodule.zero_mem _)
  have hnc : ∀ c : Ω, q₂ / q₁ ≠ algebraMap Ω F c := fun c hc => by
    rw [div_eq_iff w775272] at hc
    apply w197300
    rw [hc, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  refine ⟨q₂ / q₁, div_mem w281578 w063902, fun halg => ?_, ?_⟩
  · obtain ⟨c, hc⟩ := w579306.w585754 halg
    exact hnc c hc.symm
  · have hb := w579306.w403522 cl X w500296 w559145 w775272 w373966
    rw [(cl.w438562 Ω F _ hnc).2, hG.w858492] at hb
    omega

end w439130.w902588.v819083
