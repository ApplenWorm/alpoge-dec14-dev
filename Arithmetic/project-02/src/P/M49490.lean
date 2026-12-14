import P.M09808
import P.M59269

noncomputable section

namespace w439130.w902588.Pair.w827012

open Module IntermediateField
open scoped NNReal

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}
variable {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {r : ℕ}

theorem w987378 {N N' : v752461 L t} (hN : N.1 ≤ N'.1) (hG : IsGalois L⟮t⟯ N'.1)
    (σ : Ω ≃ₐ[L⟮t⟯] Ω) {c : Ω} (hc : c ∈ N.1) : σ c ∈ N'.1 := by
  have := hG
  have h := AlgEquiv.restrictNormal_commutes σ N'.1 ⟨c, hN hc⟩
  simp only [IntermediateField.algebraMap_apply] at h
  rw [← h]
  exact SetLike.coe_mem _

theorem w865591 {N' : v752461 L t} (γ : Ω ≃ₐ[N'.1] Ω) {c : Ω} (hc : c ∈ N'.1) : γ c = c := by
  have h := γ.commutes ⟨c, hc⟩
  simpa using h

theorem w994218 {N N' : v752461 L t} (σ : Ω ≃ₐ[L⟮t⟯] Ω) (hN : N.1 ≤ N'.1)
    (hσ : ∀ c ∈ N.1, σ c ∈ N'.1) {b b' : w267866 L t} (h : ∀ c ∈ N'.1, b'.1 c = b.1 c) :
    w824133 N σ b' = w824133 N σ b := by
  have hu : b'.v791575 N = b.v791575 N := by
    unfold w267866.v791575
    congr 1
    ext s
    constructor <;> rintro ⟨hs, w, hw, hl⟩ <;> refine ⟨hs, w, hw, ?_⟩
    · rwa [h w (hN hw)] at hl
    · rwa [h w (hN hw)]
  have hc : (∀ c ∈ N.1, b'.1 (σ c) = b'.1 c) ↔ ∀ c ∈ N.1, b.1 (σ c) = b.1 c := by
    constructor <;> intro H c hc
    · rw [← h _ (hσ c hc), ← h _ (hN hc)]
      exact H c hc
    · rw [h _ (hσ c hc), h _ (hN hc)]
      exact H c hc
  unfold w824133
  split_ifs with h₁ h₂ h₂
  · exact hu
  · exact absurd (hc.mp h₁) h₂
  · exact absurd (hc.mpr h₂) h₁
  · rfl

theorem w409612 {N N' : v752461 L t} {σ : Ω ≃ₐ[L⟮t⟯] Ω} {j : V ≃+ V'} {ν : w267866 L t → V → ℝ≥0}
    {ν' : w267866 L t → V' → ℝ≥0} {e : Fin r → V} (hN : N.1 ≤ N'.1) (hσ : ∀ c ∈ N.1, σ c ∈ N'.1)
    (w600809 : ∀ (c : Ω) v, j (c • v) = σ c • j v) (he : LinearIndependent Ω e)
    (w862095 : LinearIndependent Ω (j ∘ e)) (hν : v801307 N' ν e) (hν' : v801307 N' ν' (j ∘ e))
    (γ : Ω ≃ₐ[N'.1] Ω) {b b' : w267866 L t} (hm : b.w492574 γ b') (x y : Fin r → Ω)
    (hp : (∑ i, x i • e i, ∑ i, y i • (j ∘ e) i) ∈ v772921 N σ j ν ν' e b') :
    (∑ i, γ (x i) • e i, ∑ i, γ (y i) • (j ∘ e) i) ∈ v772921 N σ j ν ν' e b := by
  have w763468 : ∀ c ∈ N'.1, b'.1 c = b.1 c := fun c hc => by rw [hm c, w865591 γ hc]
  have w968356 := w994218 σ hN hσ w763468
  have h1 : ν b (∑ i, γ (x i) • e i) = ν b' (∑ i, x i • e i) := (hν γ b b' hm x).symm
  have h2 : ν' b (∑ i, γ (y i) • (j ∘ e) i) = ν' b' (∑ i, y i • (j ∘ e) i) := (hν' γ b b' hm y).symm
  simp only [v772921, v343061, Set.mem_union, Set.mem_ofPred_eq] at hp ⊢
  rw [h1, h2, ← w968356]
  rcases hp with ⟨⟨g, hg, hx⟩, hy, hb1, hb2⟩ | ⟨-, -, hle⟩
  · left
    have hxg : x = g := w664149 he hx
    have hjs : j (∑ i, x i • e i) = ∑ i, σ (x i) • (j ∘ e) i := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => w600809 _ _
    have hyx : y = fun i => σ (x i) := w664149 w862095 (hy.trans hjs)
    have w254376 : ∀ i, x i ∈ N.1 := fun i => by rw [hxg]; exact hg i
    have hγx : ∀ i, γ (x i) = x i := fun i => w865591 γ (hN (w254376 i))
    have w584796 : ∀ i, γ (y i) = y i := fun i => by
      rw [hyx]
      exact w865591 γ (hσ _ (w254376 i))
    simp only [hγx, w584796]
    exact ⟨⟨g, hg, hx⟩, hy, hb1, hb2⟩
  · right
    exact ⟨Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩),
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), hle⟩

theorem w717644 {N N' : v752461 L t} {σ : Ω ≃ₐ[L⟮t⟯] Ω} {j : V ≃+ V'} {ν : w267866 L t → V → ℝ≥0}
    {ν' : w267866 L t → V' → ℝ≥0} {e : Fin r → V} (hN : N.1 ≤ N'.1) (hσ : ∀ c ∈ N.1, σ c ∈ N'.1)
    (w600809 : ∀ (c : Ω) v, j (c • v) = σ c • j v) (he : LinearIndependent Ω e)
    (w862095 : LinearIndependent Ω (j ∘ e)) (hν : v801307 N' ν e) (hν' : v801307 N' ν' (j ∘ e))
    (w477261 : ∀ b, Submodule.span Ω (v772921 N σ j ν ν' e b) = both Ω j e) :
    v801307 N' (w103188 N σ j ν ν' e) (w476729 j e) := by
  have hsub : ∀ b, v772921 N σ j ν ν' e b ⊆ Submodule.span Ω (Set.range (w476729 j e)) :=
    fun b p hp => by
      rw [w565082, ← w477261 b]
      exact Submodule.subset_span hp
  have hmem : ∀ b (a : Fin (r + r) → Ω),
      ∑ i, a i • w476729 j e i ∈ Submodule.span Ω (v772921 N σ j ν ν' e b) := fun b a => by
    rw [w477261 b, ← w565082]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have w399197 : ∀ (γ : Ω ≃ₐ[N'.1] Ω) (b b' : w267866 L t), b.w492574 γ b' → ∀ a : Fin (r + r) → Ω,
      ∑ i, a i • w476729 j e i ∈ v772921 N σ j ν ν' e b' →
        ∑ i, γ (a i) • w476729 j e i ∈ v772921 N σ j ν ν' e b := by
    intro γ b b' hm a ha
    rw [w889747] at ha ⊢
    exact w409612 hN hσ w600809 he w862095 hν hν' γ hm _ _ ha
  have hle : ∀ (γ : Ω ≃ₐ[N'.1] Ω) (b b' : w267866 L t), b.w492574 γ b' → ∀ a : Fin (r + r) → Ω,
      w103188 N σ j ν ν' e b (∑ i, γ (a i) • w476729 j e i) ≤
        w103188 N σ j ν ν' e b' (∑ i, a i • w476729 j e i) :=
    fun γ b b' hm a => by
      have hb : ∀ x, b'.1 x = b.1 (γ x) := hm
      have hl := w107157 he w862095
      have h3 := w399197 γ b b' hm
      have h4 := hmem b' a
      have h5 := hsub b'
      have key := w314737 (G := Ω ≃ₐ[N'.1] Ω) γ hb hl h5 h3 a h4
      exact key
  intro γ b b' hm a
  apply le_antisymm
  · have hm' : b'.w492574 γ.symm b := fun x => by rw [hm, AlgEquiv.apply_symm_apply]
    have h := hle γ.symm b' b hm' fun i => γ (a i)
    have hs : ∑ i, γ.symm ((fun i => γ (a i)) i) • w476729 j e i = ∑ i, a i • w476729 j e i :=
      Finset.sum_congr rfl fun i _ => by simp only [AlgEquiv.symm_apply_apply]
    exact (congrArg (w103188 N σ j ν ν' e b') hs.symm).trans_le h
  · exact hle γ b b' hm a

end w439130.w902588.Pair.w827012
