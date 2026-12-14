import P.M76460
import P.M51342

noncomputable section

namespace w439130.w893729.v024315

open Module w902588 IntermediateField
open scoped NNReal Classical Matrix

namespace w766327

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem w633383 {p q : w267866 L t → Prop} (hp : w181039 p) (h : ∀ b, p b → q b) : w181039 q := by
  obtain ⟨a, ha, hp⟩ := hp
  exact ⟨a, ha, fun b hb => h b (hp b hb)⟩

theorem w581092 (hM : w476863 L t) {ι : Type} (s : Finset ι) (p : ι → w267866 L t → Prop)
    (hp : ∀ i, w181039 (p i)) : w181039 fun b => ∀ i ∈ s, p i b := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun b _ i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert j s _ ih =>
    refine w633383 (hM.both _ _ (hp j) ih) fun b hb i hi => ?_
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hb.1
    · exact hb.2 i hi

theorem v719382 {r : ℕ} (a : Fin r → Ω) : ∑ i, a i • (Pi.single i 1 : Fin r → Ω) = a := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem w238578 {r : ℕ} (b : Valuation Ω ℝ≥0) (κ v : Fin r → Ω) (hκ : ∀ i, b (κ i) ≤ 1)
    (w573381 : ∀ i, b (v i) ≤ 1) : b (κ ⬝ᵥ v) ≤ 1 := by
  unfold dotProduct
  refine b.map_sum_le fun i _ => ?_
  rw [map_mul]
  exact mul_le_one' (hκ i) (w573381 i)

end w766327

open w766327 in
theorem w663048 : w755815 := by
  intro k L Ω _ _ _ t hB r ν hν κ hκ
  have hM := k.w246212.mean L Ω t hB
  have hD := k.w246212.degree L Ω t hB (Fin r → Ω) (Fin r → Ω) (Fin r → Ω)
  set e : Fin r → Fin r → Ω := fun i => Pi.single i 1 with he
  have hbe : (⇑(Pi.basisFun Ω (Fin r)) : Fin r → Fin r → Ω) = e := funext fun i => Pi.basisFun_apply Ω (Fin r) i
  have w477261 : Submodule.span Ω (Set.range e) = ⊤ := hbe ▸ (Pi.basisFun Ω (Fin r)).span_eq
  have hli : LinearIndependent Ω e := hbe ▸ (Pi.basisFun Ω (Fin r)).linearIndependent
  obtain ⟨-, -, ⟨N, hN⟩, w041700⟩ := hD.basis ν r e (w477261 ▸ hν) hli
  obtain ⟨N', hNN', w140867, -⟩ := hM.level N (Finset.univ.image κ)
  have w846707 : t ≠ 0 := fun h => hB.trans (h ▸ isAlgebraic_zero)
  have hA : w181039 fun b : w267866 L t => w430315 b.1 (ν b) e ∧ b.1 t = 1 ∧ ∀ i ∈ Finset.univ, b.1 (κ i) ≤ 1 := by
    refine hM.both _ _ w041700 (hM.both _ _ ⟨t, w846707, fun b hb => hb⟩ (w581092 hM _ _ fun i => ?_))
    by_cases hi : κ i = 0
    · exact ⟨1, one_ne_zero, fun b _ => by simp [hi]⟩
    · exact ⟨κ i, hi, fun b hb => hb.le⟩
  obtain ⟨s, hs⟩ := hM.finite N' _ hA
  choose c hc using hκ
  refine ⟨insert 0 (s.image c), fun b => ?_⟩
  rcases hs b with ⟨hon, ht, hk⟩ | ⟨b', hb', w789555⟩
  · refine ⟨0, Finset.mem_insert_self _ _, fun v w573381 => ?_⟩
    have hv' : ∀ i, b.1 (v i) ≤ 1 := by
      rw [← v719382 v, hon v] at w573381
      exact fun i => Finset.sup_le_iff.1 w573381 i (Finset.mem_univ i)
    rw [map_zero, sub_zero, map_mul, ht, mul_one]
    exact w238578 b.1 κ v (fun i => hk i (Finset.mem_univ i)) hv'
  · refine ⟨c b', Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hb'), fun v w573381 => ?_⟩
    obtain ⟨γ, hγ⟩ := hM.conj N' b' b fun a ha => (w789555 a ha).symm
    have hfix : ∀ x ∈ N'.1, γ x = x := fun x hx => γ.commutes ⟨x, hx⟩
    let γ₀ : Ω ≃ₐ[N.1] Ω := { γ.toRingEquiv with commutes' := fun x => γ.commutes ⟨x.1, hNN' x.2⟩ }
    have hR := hN γ₀ b' b hγ v
    rw [v719382] at hR
    have w630788 : ν b' (fun i => γ (v i)) ≤ 1 := by
      have : (∑ i, γ₀ (v i) • e i) = fun i => γ (v i) := v719382 (fun i => γ (v i))
      rw [← this, ← hR]
      exact w573381
    have key := hc b' (fun i => γ (v i)) w630788
    have w187204 : t ∈ N'.1 := by
      simpa using N'.1.algebraMap_mem (⟨t, mem_adjoin_simple_self L t⟩ : L⟮t⟯)
    have w133564 : algebraMap L Ω (c b') ∈ N'.1 := by
      have := N'.1.algebraMap_mem (algebraMap L L⟮t⟯ (c b'))
      rwa [← IsScalarTower.algebraMap_apply] at this
    rw [hγ, map_mul, map_sub, hfix t w187204, hfix _ w133564]
    convert key using 3
    unfold dotProduct
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hfix _ (w140867 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]

end w439130.w893729.v024315
