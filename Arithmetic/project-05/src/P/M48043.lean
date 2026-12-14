module
public import P.M62941

@[expose] public section

namespace w387988.w206840

open Complex w533159

private theorem w066213 {α β : Type} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (e : α ≃ᵢ β) {g : ℕ} {p q : α} : w024773 g (e p) (e q) ↔ w024773 g p q := by
  simp only [w024773, e.dist_eq]

private theorem w274555 {α β : Type} [PseudoMetricSpace α]
    [PseudoMetricSpace β] (e : α ≃ᵢ β) {n g b : ℕ} {S Γ : Set β}
    (h : w506169 n g b (e ⁻¹' S) (e ⁻¹' Γ)) : w506169 n g b S Γ := by
  rintro u w ⟨hu, w625383, w046248⟩ hw w945463 hwu z hz i
  have hbase : w118625 g (e ⁻¹' S ∩ e ⁻¹' Γ) (e.symm ∘ u) :=
    ⟨e.symm.injective.comp hu, fun i ↦ by simpa using w625383 i,
      fun i j ↦ by simpa [w066213] using (w066213 e.symm).2 (w046248 i j)⟩
  have w752278 : w166672 g (Set.range (e.symm ∘ w)) (e.symm ∘ u) := by
    rintro _ ⟨j, rfl⟩ i
    exact (w066213 e.symm).2 (hwu (w j) ⟨j, rfl⟩ i)
  have key := h (e.symm ∘ u) (e.symm ∘ w) hbase (e.symm.injective.comp hw)
    (fun j ↦ by simpa using w945463 j) w752278 (e.symm z) (by simpa using hz) i
  simpa using (w066213 e.symm).1 key

theorem w676793 : w879492 := by
  intro G
  let e : ℂ ≃ᵢ EuclideanSpace ℝ (Fin 2) := orthonormalBasisOneI.repr.toIsometryEquiv
  have hS {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : w377823 S) :
      w209991 (e ⁻¹' S) := by
    intro z hz w hw
    obtain ⟨t, ht⟩ := hS _ hz _ hw
    exact ⟨t, by rw [← dist_eq_norm, ← e.dist_eq, ht]⟩
  refine ⟨fun hL g S hRS a b c hab ↦ ?_, fun hC g S hRS c r hr ↦ ?_⟩
  · have w706694 : e ⁻¹' w195465 a b c = w900622 a b c := by
      ext z
      simp [w195465, w900622, e]
    exact w274555 e (w706694 ▸ hL g _ (hS hRS) a b c hab)
  · have w921373 : e ⁻¹' Metric.sphere c r = Metric.sphere (e.symm c) r := by
      ext z
      rw [Set.mem_preimage, Metric.mem_sphere, Metric.mem_sphere, ← e.dist_eq,
        e.apply_symm_apply]
    exact w274555 e (w921373 ▸ hC g _ (hS hRS) (e.symm c) r hr)

end w387988.w206840
