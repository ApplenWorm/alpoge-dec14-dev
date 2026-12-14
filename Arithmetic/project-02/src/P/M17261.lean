import P.M75168

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

theorem w060579.w679995 {A A' : Subalgebra ℂ ℂ⸨X⸩} {γ δ : ℕ} (h : w060579 A γ) (hle : A' ≤ A)
    (hδ : Module.rank ℂ (A ⧸ Subalgebra.toSubmodule (A'.comap A.val)) = δ) : w060579 A' (γ + δ) := by
  refine ⟨fun y hy => h.1 y (hle hy), ?_⟩
  have hr := w208290 (w687290 A) (Subalgebra.toSubmodule (A'.comap A.val)) fun y hy => by
    rw [show y = 0 from Subtype.ext (h.v500185 y.2 hy)]
    exact Submodule.zero_mem _
  have hA : {j : ℕ | ∃ y, w371391 j (w687290 A y)} = {j : ℕ | ∀ y ∈ A, y.order ≠ -j}ᶜ := by
    ext j
    rw [mem_compl_iff, mem_ofPred_eq, mem_ofPred_eq, w549443, not_not]
    exact ⟨fun ⟨y, hy⟩ => ⟨y.1, y.2, hy⟩, fun ⟨y, hy, hm⟩ => ⟨⟨y, hy⟩, hm⟩⟩
  have hA' : {j : ℕ | ∃ y ∈ Subalgebra.toSubmodule (A'.comap A.val), w371391 j (w687290 A y)} =
      {j : ℕ | ∀ y ∈ A', y.order ≠ -j}ᶜ := by
    ext j
    rw [mem_compl_iff, mem_ofPred_eq, mem_ofPred_eq, w549443, not_not]
    exact ⟨fun ⟨y, hy, hm⟩ => ⟨y.1, hy, hm⟩, fun ⟨y, hy, hm⟩ => ⟨⟨y, hle hy⟩, hy, hm⟩⟩
  rw [hδ, hA, hA', compl_sdiff_compl] at hr
  have hsub : {j : ℕ | ∀ y ∈ A, y.order ≠ -j} ⊆ {j : ℕ | ∀ y ∈ A', y.order ≠ -j} := fun j hj y hy => hj y (hle hy)
  rw [← encard_sdiff_add_encard_of_subset hsub, h.2, ← toENat_cardinalMk, ← hr, map_natCast,
    Nat.cast_add, add_comm]

end w439130.w705092.w742786
