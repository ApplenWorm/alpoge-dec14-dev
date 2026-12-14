import P.M26430

noncomputable section

namespace w439130.w902588.w040375

open IntermediateField
open scoped NNReal

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V] {t : Ω} {r : ℕ}

theorem w465236 {N N' : v752461 L t} (hle : N.1 ≤ N'.1) {ν : w267866 L t → V → ℝ≥0} {e : Fin r → V}
    (hR : v801307 N ν e) : v801307 N' ν e := fun γ b b' hm a =>
  hR (AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) fun x => γ.commutes ⟨x, hle x.2⟩) b b' hm a

theorem v797687 {N N' : v752461 L t} (hG : IsGalois L⟮t⟯ N'.1) (γ : Ω ≃ₐ[N.1] Ω) {x : Ω}
    (hx : x ∈ N'.1) : γ x ∈ N'.1 := by
  have : Normal L⟮t⟯ N'.1 := hG.to_normal
  let σ : Ω ≃ₐ[L⟮t⟯] Ω := AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) fun y =>
    γ.commutes ⟨algebraMap L⟮t⟯ Ω y, N.1.algebraMap_mem y⟩
  rw [← AlgHom.fieldRange_of_normal (E := N'.1) ((σ : Ω →ₐ[L⟮t⟯] Ω).comp N'.1.val)]
  exact ⟨⟨x, hx⟩, rfl⟩

theorem w793572 (a : Fin r → Ω) (G : Fin r → Fin r → Ω) (e : Fin r → V) :
    ∑ i, a i • ∑ j, G i j • e j = ∑ j, (∑ i, a i * G i j) • e j := by
  simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

theorem w897692 {N : v752461 L t} {ν : w267866 L t → V → ℝ≥0} {e : Fin r → V} (hR : v801307 N ν e)
    (γ : Ω ≃ₐ[N.1] Ω) {b b' : w267866 L t} (hm : b.w492574 γ b') (G : Fin r → Fin r → Ω)
    (w041700 : w430315 b'.1 (ν b') fun i => ∑ j, G i j • e j) :
    w430315 b.1 (ν b) fun i => ∑ j, γ (G i j) • e j := by
  intro a
  have hsum : ∀ j, (∑ i, a i * γ (G i j)) = γ (∑ i, γ.symm (a i) * G i j) := fun j => by
    simp [map_sum, map_mul]
  rw [w793572]
  simp only [hsum]
  rw [← hR γ b b' hm, ← w793572, w041700]
  congr 1
  funext i
  rw [hm, AlgEquiv.apply_symm_apply]

end w439130.w902588.w040375

namespace w439130.w902588

open IntermediateField

theorem w034145 : w770899 := by
  intro _ w744769 _ w109318 w887337 L Ω _ _ _ t hB V _ _ _ _ _ _ _ _ N ν r e he hR hA
  classical
  have hM := w744769 L Ω t hB
  obtain ⟨-, -, -, w138681⟩ := w109318 L Ω t hB V V V ν r e hA he
  obtain ⟨s, hs⟩ := hM.finite N _ w138681
  have hD : ∀ b : w267866 L t, ∃ (g : Matrix (Fin r) (Fin r) Ω) (c : Fin r → Ω), (∀ i j, g i j ∈ N.1) ∧
      w430315 b.1 (ν b) fun i => c i • ∑ j, g i j • e j :=
    fun b => w887337 L Ω t hB V V V N ν r e b he hR (hA.1 b)
  choose g c hg w041700 using hD
  obtain ⟨N', hle, hmem, w900837⟩ := hM.level N (s.biUnion fun b => Finset.univ.image (c b))
  refine ⟨N', hle, w040375.w465236 hle hR, fun b => ?_⟩
  rcases hs b with hb | ⟨b', hb', w789555⟩
  · refine ⟨1, fun i j => ?_, ?_⟩
    · by_cases h : i = j <;> simp [Matrix.one_apply, h, N'.1.one_mem, N'.1.zero_mem]
    · simpa [Matrix.one_apply] using hb
  · obtain ⟨γ, hγ⟩ := hM.conj N b b' w789555
    have hc : ∀ i, c b' i ∈ N'.1 := fun i =>
      hmem _ (Finset.mem_biUnion.2 ⟨b', hb', Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    refine ⟨fun i j => γ (c b' i * g b' i j),
      fun i j => w040375.v797687 w900837 γ (N'.1.mul_mem (hc i) (hle (hg b' i j))), ?_⟩
    refine w040375.w897692 hR γ hγ _ ?_
    simpa [Finset.smul_sum, smul_smul] using w041700 b'

end w439130.w902588
