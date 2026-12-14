module
public import P.M67883
public import P.M42752
public import P.M62551
public import P.M52599
public import P.M09290
public import P.M81169

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w057328
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w889322.w558970 {w : w178017 L} {sc : w816080} {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] {w340002 : κ ⊕ ι → ℕ} [∀ γ, NeZero (w340002 γ)] {a : (κ ⊕ ι) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {o : ℝ}
    (Λ : w.w889322 sc (κ ⊕ ι) w340002 a o) (X : ∀ γ, w131897 → w778835 w.D (w340002 γ)) (hX : w369767 (fun t γ => X γ t)) :
    Λ.v749107 X = w381257 Finset.univ (fun α => Λ.part (Sum.inl α) (X (Sum.inl α))) ⊞₂
        w381257 Finset.univ (fun i => Λ.part (Sum.inr i) (X (Sum.inr i))) ∧
      w521195 (w381257 Finset.univ fun i => Λ.part (Sum.inr i) (X (Sum.inr i))) ∧
      w225675 (w381257 Finset.univ fun i => Λ.part (Sum.inr i) (X (Sum.inr i))) ^ 2 =
        ∑ i, w225675 (Λ.part (Sum.inr i) (X (Sum.inr i))) ^ 2 ∧
      w225675 (Λ.v749107 X) ^ 2 = ∑ γ, w225675 (Λ.part γ (X γ)) ^ 2 := by
  classical
  have hU := w834876.1 hX
  have hx : ∀ γ, w521195 (Λ.part γ (X γ)) ∧ v050344 (X γ) (Λ.part γ (X γ)) :=
    fun γ => ⟨Λ.w252960 γ _ (hU.1 γ), Λ.fix γ _ (hU.1 γ)⟩
  haveI : w.W.IsDense := w883580.Field.Ext.w175832 w.toExt
  obtain ⟨𝒦, w209780, hmem, hN⟩ := w525773 hU.2 hx
  have hA : w381257 Finset.univ (fun α => Λ.part (Sum.inl α) (X (Sum.inl α))) ∈ 𝒦 :=
    w209780.w298875 fun α _ => hmem _
  have hB : w381257 Finset.univ (fun i => Λ.part (Sum.inr i) (X (Sum.inr i))) ∈ 𝒦 :=
    w209780.w298875 fun i _ => hmem _
  have hP : Λ.v749107 X ∈ 𝒦 := w209780.w298875 fun γ _ => hmem γ
  refine ⟨?_, hN _ hB, ?_, (w883580.Field.v690086.w154686 (h := w.tov166225) hU.2 hx hx).2.1⟩
  · refine w209780.ext hP (w209780.box _ hA _ hB) fun z hz => ?_
    rw [w209780.add _ hA _ hB z hz, w883580.Field.v690086.w178017.w889322.v749107, w209780.w667358 hz fun γ _ => hmem γ, w209780.w667358 hz fun α _ => hmem _,
      w209780.w667358 hz fun i _ => hmem _, Fintype.sum_sum_type]
  · let v : κ ⊕ ι → w.W.M.F := Sum.elim (fun _ => 0) fun i => Λ.part (Sum.inr i) (X (Sum.inr i))
    have w573381 : ∀ γ, w521195 (v γ) ∧ v050344 (X γ) (v γ) := by
      rintro (α | i)
      · exact ⟨w368836.w019281, v887503.w918122 _⟩
      · exact hx _
    have w118537 : ∀ γ, v γ ∈ 𝒦 := by
      rintro (α | i)
      · exact w209780.zero
      · exact hmem _
    have w246726 : w381257 Finset.univ v = w381257 Finset.univ (v ∘ Function.Embedding.inr) :=
      w209780.w909269 Function.Embedding.inr w118537 (by
        rintro (α | i) h
        · rfl
        · exact absurd ⟨i, rfl⟩ h)
    have hr := (w883580.Field.v690086.w154686 (h := w.tov166225) hU.2 w573381 w573381).2.1
    rw [w246726, Fintype.sum_sum_type] at hr
    refine Eq.trans hr ?_
    simp [v, w225675]

theorem w889322.w643388 {w : w178017 L} {sc : w816080} {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] {w340002 : κ ⊕ ι → ℕ} [∀ γ, NeZero (w340002 γ)] {a : (κ ⊕ ι) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {o : ℝ}
    (Λ : w.w889322 sc (κ ⊕ ι) w340002 a o) (X : ∀ γ, w131897 → w778835 w.D (w340002 γ)) (hX : w369767 (fun t γ => X γ t))
    {w223361 : Type} (Z : w131897 → w223361) (w512847 : ∀ i, ∃ f : w223361 → w778835 w.D (w340002 (Sum.inr i)), ∀ t, X (Sum.inr i) t = f (Z t)) :
    v050344 Z (w381257 Finset.univ fun i => Λ.part (Sum.inr i) (X (Sum.inr i))) := by
  classical
  have hU := w834876.1 hX
  refine (w140289 Z).1.w381257 fun i _ => ?_
  obtain ⟨f, hf⟩ := w512847 i
  exact (Λ.fix _ _ (hU.1 _)).mono fun t t' h => by rw [hf t, hf t', h]

end w883580.Field.v690086.w993584.w057328
