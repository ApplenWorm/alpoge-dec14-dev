import P.M58238

noncomputable section

namespace w439130.w285463.v861911



namespace w820136

theorem w711162 {F L : Type} [Field F] [Field L] [Algebra F L] (M : IntermediateField F L)
    (S : Set L) (h : IntermediateField.adjoin F S = ⊤) : IntermediateField.adjoin M S = ⊤ := by
  rw [eq_top_iff]
  intro y _
  have hy : y ∈ IntermediateField.adjoin F S := h ▸ IntermediateField.mem_top
  have hle : IntermediateField.adjoin F S ≤ (IntermediateField.adjoin M S).restrictScalars F :=
    IntermediateField.adjoin_le_iff.mpr fun s hs => IntermediateField.subset_adjoin M S hs
  exact hle hy

end w820136

theorem w551358 : w215137 := by
  intro _ w498103 w890316 w831082 𝒰 E L _ _ _ K Ω _ _ _ _ e ℓ he hℓ hcomm x n r b hk hb f hf
  obtain ⟨M', hM', hadj⟩ := w498103 𝒰 E L K Ω e ℓ he hℓ hcomm
    (fun k => IntermediateField.adjoin (E k) {x k}) n r b
    fun k => ⟨(hk k).2.1, (hk k).2.2.1, w820136.w711162 _ _ (hk k).2.2.2⟩
  have hR := w890316 𝒰 E L K Ω e ℓ he hℓ hcomm x fun k => (hk k).1
  refine w831082 K Ω (IntermediateField.adjoin K {ℓ x}) M' r (fun i => ℓ (b i)) ?_ ?_ hb hadj f hf
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact (hM' _).2 ⟨x, rfl, fun k => IntermediateField.mem_adjoin_simple_self _ _⟩
  · intro g hg halg
    obtain ⟨w, rfl, hw⟩ := (hM' g).1 hg
    exact hR.2 w hw halg

end w439130.w285463.v861911
