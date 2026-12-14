import P.M36065
import P.M49711

noncomputable section

namespace w439130.w902588.w281130

open Module
open scoped NNReal Classical

theorem approx (hC : w325526) {L : Type} [Field L] (S : w753444 L) (Z : Finset S.w931005) (h : ∀ β : S.w931005, S.K β.1)
    (n : S.w931005 → ℤ) : ∃ y : ∀ i, S.K i, ∀ β ∈ Z, β.2.v494659 (n β) (y β.1 - h β) := by
  choose y hy using fun i => hC.w160688 L (S.K i) 
    (Z.preimage (fun P => (⟨i, P⟩ : S.w931005)) fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj h).2)
    (fun P => h ⟨i, P⟩) fun P => n ⟨i, P⟩
  exact ⟨y, fun β hβ => hy β.1 β.2 (Finset.mem_preimage.mpr hβ)⟩

theorem w849505 (hC : w325526) {k K : Type} [Field k] [Field K] [Algebra k K] [w030724 k K] (P : w877358 k K)
    {a : K} {c : k} (h : P.v494659 1 (a - algebraMap k K c)) : P.v494659 0 a ∧ P.val a = c :=
  ⟨by simpa using hC.w252861 _ _ P 0 _ _ (P.w826404 zero_le_one h) (P.w133803 hC.w041664 c),
    P.v994837 hC.w633397 hC.w252861 hC.w041664 hC.w701526 h⟩

theorem w714954 : w700125 := by
  intro G K W L Ω F _ _ _ _ _ _ t hB X b S M hM β γ Z h1 h2
  have hC := G.w482450
  let c : S.w931005 → L := fun δ => if δ = γ ∨ δ = S.w224517 γ then 1 else 0
  obtain ⟨y, hy⟩ := approx hC S (S.v259673 ∪ (Z ∪ {β, γ})) (fun δ => algebraMap L _ (c δ)) fun _ => 1
  have hy' := fun δ h => w849505 hC _ (hy δ h)
  have w199037 : ∀ δ, M.w199037 (fun _ => (1 : Ω)) (fun _ => 1) δ = 1 := fun δ => by
    rw [w289150.w199037, inv_one, one_smul, hM.tow398337.w668737]
  obtain ⟨a, a1, a2, a3⟩ := W.twist L Ω F t hB X b S M hM (fun _ => 1) (fun _ => 1) ∅ (Z ∪ {β, γ}) y
    (fun _ => one_ne_zero) (fun _ _ => ⟨rfl, by simp⟩) (fun _ _ h => h.elim) (fun _ h => h.elim)
    (fun δ hδ => by
      rw [w199037, w199037, mul_one, mul_one, (hy' δ (Finset.mem_union_left _ hδ)).2,
        (hy' _ (Finset.mem_union_left _ (S.w093545.mpr hδ))).2]
      refine ⟨(hy' δ (Finset.mem_union_left _ hδ)).1, if_congr ?_ rfl rfl⟩
      rw [S.w818513.eq_iff, S.w372907.eq_iff, or_comm, @eq_comm _ δ (S.w224517 γ)])
    fun δ _ h => (hy' δ (Finset.mem_union_right _ (h.resolve_left id))).1
  simp only [one_smul, mul_one] at a1 a2
  refine ⟨a, fun i => (a1 i).1, fun δ h => ⟨?_, (a1 _).1, (a1 _).1⟩, ?_, ?_⟩
  · by_cases hδ : δ ∈ S.v259673
    · exact a2 δ hδ
    · exact a3 δ hδ (.inr (by simpa [or_comm, or_assoc] using h.resolve_left hδ))
  · rw [(a1 _).2, (hy' β (by simp)).2]
    exact if_neg fun h => h.elim h1.symm fun h => h2 (by rw [h, S.w460929])
  · rw [(a1 _).2, (hy' γ (by simp)).2]
    exact if_pos (.inl rfl)

end w439130.w902588.w281130
