import P.M36587

set_option autoImplicit false
namespace w258468.w374255
open MvPolynomial IntermediateField Set

theorem w499190 {σ σ' : ℕ} (h : σ ≤ σ') {k K : Type} [Field k] [Field K] [Algebra k K] (l : v752461 σ k K) : v752461 σ' k K := by
  obtain ⟨n, z, D, m, g, a, b, c, d, e⟩ := l
  exact ⟨n, z, D, m, g, a, b, c, d.trans h, e⟩

theorem v036057 {k : Type} [Field k] {N δ δ' : ℕ} (h : δ ≤ δ') {X : Set (Fin N → k)} (c : w803620.v893965.v468098 δ X) : w803620.v893965.v468098 δ' X :=
  Exists.imp (fun _ c => ⟨fun A hA => (c.1 A hA).trans h, c.2⟩) c

theorem v202846 {k : Type} [Field k] {N δ : ℕ} (σ : ℕ) {X : Set (Fin N → k)} (c : w258468.w685947 δ X) : w258468.w685947 (δ + σ) X := by
  obtain ⟨L, _, _, ξ, a, b, W, h1, h2, h3, h4, h5, w911673⟩ := c
  have l := Nat.le_add_right δ σ
  refine ⟨L, inferInstance, inferInstance, ξ, Fin.append a fun _ => 0, b, W, h1, fun i => ?_, h3.trans l, h4.trans (le_antisymm ?_ ?_), h5, w499190 l w911673⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact (h2 j).trans l
    · rw [Fin.append_right, totalDegree_zero]
      exact Nat.zero_le _
  · exact adjoin.mono _ _ _ (range_subset_iff.2 fun j => ⟨Fin.castAdd σ j, by simp only [Fin.append_left]⟩)
  · refine adjoin_le_iff.2 (range_subset_iff.2 fun i => ?_)
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact subset_adjoin _ _ ⟨j, rfl⟩
    · rw [Fin.append_right, map_zero, zero_div]
      exact IntermediateField.zero_mem _

theorem w730204 : w258468.w769723 := by
  rintro ⟨c, cc, bne⟩ ⟨G, cG, un⟩ w907023
  obtain ⟨G', w667526, w321856⟩ := w907023 c cc
  refine ⟨⟨fun σ => G (c σ + σ), cG.comp (Primrec.nat_add.to_comp.comp cc Computable.id), fun k _ _ _ σ N hN t ht K hK X hX on => ?_⟩,
    G', w667526, fun k _ _ _ σ N hN t ht K hK X hX => ?_⟩
  · have l := Nat.le_add_left σ (c σ)
    exact un k (c σ + σ) N (hN.trans l) t ht K (hK.trans (Nat.cast_le.2 l)) X (v036057 l hX) (v202846 σ (bne σ k N hN X hX on))
  · obtain ⟨Z, w617143, w020316, w209388⟩ := w321856 k σ N hN t ht K hK X hX
    refine ⟨Z, w617143, w020316, fun Y hY => ?_⟩
    obtain ⟨i, e, l, l', u, n⟩ := w209388 Y hY
    refine ⟨i, v036057 l u, fun o => ?_⟩
    obtain ⟨L, _, _, ξ, W, a, b, d, v⟩ := o
    exact n (bne e k N (hN.trans l') Y u ⟨L, inferInstance, inferInstance, ξ, W, a, b, d, w499190 l' v⟩)
end w258468.w374255
