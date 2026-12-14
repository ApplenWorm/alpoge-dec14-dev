import P.M09808
import P.M44238

noncomputable section

namespace w439130.w902588.Pair

open Module IntermediateField
open scoped NNReal

theorem w286035 : w554897 := by
  intro hA L Ω _ _ _ t hB N σ V V' _ _ _ _ r j ν ν' e hT
  have hM := hA.mean L Ω t hB
  have hD := hA.degree L Ω t hB V V V
  have hD' := hA.degree L Ω t hB V' V' V'
  have w600809 := hT.w144029
  have hconj := hT.conj
  have w105903 : LinearIndependent Ω (j ∘ e) := w888714.w429599 σ j w600809 hT.ind
  have w775088 : ∀ N' : v752461 L t, N.1 ≤ N'.1 → IsGalois L⟮t⟯ N'.1 →
      v801307 N' ν e ∧ v801307 N' ν' (j ∘ e) := by
    intro N' hN' hG
    have w124770 : ∀ x ∈ N.1, σ x ∈ N'.1 := fun x hx => w888714.w338166 σ N'.1 (hN' hx)
    have hN : ∀ x ∈ N.1, (AlgEquiv.refl : Ω ≃ₐ[L⟮t⟯] Ω) x ∈ N'.1 := fun x hx => hN' hx
    refine ⟨fun γ b b' hbb' a => ?_, fun γ b b' hbb' a => ?_⟩
    · have h := hT.w129731 (w888714.w002733 AlgEquiv.refl N.1 N'.1 γ hN) b b' hbb' a
      simpa [w888714.w210954] using h
    · obtain ⟨c, hc⟩ := hM.move σ b
      obtain ⟨c', hc'⟩ := hM.move σ b'
      have hm : c.w492574 (w888714.w002733 σ N.1 N'.1 γ w124770) c' := fun x => by
        rw [hc', hbb', hc, w888714.w210954, AlgEquiv.apply_symm_apply]
      have h1 := w888714.w377596 σ j w600809 a e
      have h2 := w888714.w377596 σ j w600809 (fun i => γ (a i)) e
      simp only [Function.comp_apply]
      rw [← h1, ← h2, hconj b' c' hc', hconj b c hc, hT.w129731 _ c c' hm]
      simp [w888714.w210954]
  have w119982 : ∀ b : w267866 L t, v885827 b.1 (ν' b) (.span Ω (Set.range (j ∘ e))) := by
    intro b
    obtain ⟨c, hc⟩ := hM.move σ b
    obtain ⟨s, f, hf, hon⟩ := hT.w246212.1 c
    exact ⟨s, j ∘ f, w888714.w359858 σ j w600809 hf,
      w888714.w442887 σ j w600809 hc (hconj b c hc) hon⟩
  have w925545 : w092911 ν' (.span Ω (Set.range (j ∘ e))) := by
    refine ⟨w119982, ?_⟩
    obtain ⟨N', hN', -, hG⟩ := hM.level N ∅
    obtain ⟨-, -, -, a, ha0, ha⟩ := hD.basis ν r e hT.w246212 hT.ind
    refine ⟨N', r, j ∘ e, rfl, (w775088 N' hN' hG).2, σ a, by simpa using ha0, fun b hb => ?_⟩
    obtain ⟨c, hc⟩ := hM.move σ b
    exact w888714.w442887 σ j w600809 hc (hconj b c hc) (ha c (by rw [hc]; exact hb))
  refine ⟨w105903, w925545, ?_, w888714.w440858 σ j w600809 e, ?_, w775088⟩
  · obtain ⟨hs, w795580, -, -⟩ := hD.basis ν r e hT.w246212 hT.ind
    obtain ⟨-, w237745, -, -⟩ := hD'.basis ν' r (j ∘ e) w925545 w105903
    rw [w795580, w237745]
    refine (hM.inv σ _ _ hs fun b b' hbb' => ?_).2
    rw [w888714.w222633 σ j w600809 (hconj b b' hbb') e]
  · intro v w573381 w961853
    have hs := (hD.line ν _ v hT.w246212 w573381 w961853).1
    exact (hM.inv σ _ (fun b => w553964 (ν' b (j v))) hs fun b b' hbb' => by rw [hconj b b' hbb' v]).2

end w439130.w902588.Pair
