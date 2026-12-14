import P.M10166

noncomputable section

namespace w439130.w034418.v610620

open w902588 IntermediateField Module Set
open scoped NNReal

theorem w348130 (hD : w693082) {F E ι : Type} [Field F] [Field E] [Algebra F E] [IsAlgClosed E] (a w : ι → E)
    (s : Finset ι) (v : Valuation E ℝ≥0) (hw : AlgebraicIndependent F w)
    (ha : ∀ i j, Transcendental F (a i) → IsAlgebraic F⟮a i⟯ (a j)) (w573381 : w072862 (adjoin F (range w)) v) :
    1 ⊔ v (∑ i ∈ s, w i * a i) = size (fun i => v (a i)) s := by
  have hK := (hD _ E v w573381).2
  have hwK : ∀ i, IsAlgebraic (adjoin F (range w)) (w i) := fun i => w119619 (subset_adjoin _ _ ⟨i, rfl⟩)
  have hw1 : ∀ i, v (w i) = 1 := fun i => hK _ (hw.ne_zero i) (hwK i)
  have hLK : ∀ c : algebraicClosure F E, IsAlgebraic (adjoin F (range w)) (c : E) := fun c =>
    (mem_algebraicClosure_iff.1 c.2).tower_top _
  have hL : w072862 (algebraicClosure F E) v := fun c hc => hK _ ((map_ne_zero _).2 hc) (hLK c)
  refine le_antisymm (sup_le (w985024 _ _) (v.map_sum_le fun i hi => ?_)) (v022012.2 ⟨le_sup_left, fun i hi => ?_⟩)
  · rw [map_mul, hw1, one_mul]
    exact v986156 (fun i => v (a i)) hi
  obtain ⟨j, hj, hm⟩ := s.exists_max_image (fun i => v (a i)) ⟨i, hi⟩
  refine (hm i hi).trans ?_
  rcases le_or_gt (v (a j)) 1 with h1 | h1
  · exact h1.trans le_sup_left
  have hj0 : a j ≠ 0 := fun e => by simp [e] at h1
  have hpos : 0 < v (a j) := one_pos.trans h1
  have ht : Transcendental F (a j) := fun h => h1.ne' (hK _ hj0 (h.tower_top _))
  have := IsAlgClosure.isAlgClosed F (K := algebraicClosure F E)
  have hres : ∀ i, ∃ c : algebraicClosure F E, i ∈ s → v (a i / a j - c) < 1 := fun i => by
    by_cases hi : i ∈ s
    swap
    · exact ⟨0, fun h => absurd h hi⟩
    have hjm : IsAlgebraic (adjoin (algebraicClosure F E) (range fun _ : Unit => a j)) (a j) :=
      w119619 (subset_adjoin _ _ ⟨(), rfl⟩)
    obtain ⟨c, hc⟩ := w363817.v163401 hD hL (x := fun _ : Unit => a j) (fun _ => hj0) (fun β e => by
      rw [Fintype.prod_unique, zpow_eq_one_iff_right₀ hpos.le h1.ne'] at e
      exact funext fun _ => e) (u := a i / a j) (by
        rw [div_eq_mul_inv]
        refine .mul (w203229 (fun c => w750243 (fun c => ?_) ?_ c.2) (ha j i ht)) hjm.inv
        · exact w119619 (IntermediateField.algebraMap_mem _ (algebraMap F (algebraicClosure F E) c))
        · rintro _ rfl
          exact hjm) (by rw [map_div₀]; exact div_le_one_of_le₀ (hm i hi) hpos.le)
    exact ⟨c, fun _ => hc⟩
  choose c hc using hres
  have w333658 : ∑ i ∈ s, w i * c i ≠ 0 := fun e => by
    have := linearIndependent_iff'.1 hw.algebraicClosure.linearIndependent s c
      (by simpa [IntermediateField.smul_def, mul_comm] using e) j hj
    simpa [this, div_self hj0] using hc j hj
  have hz : v (∑ i ∈ s, w i * c i) = 1 := hK _ w333658 (mem_algebraicClosure_iff.1
    (sum_mem fun i _ => mem_algebraicClosure_iff.2 ((hwK i).mul (hLK _))))
  have hlt : v (∑ i ∈ s, w i * (a i / a j - c i)) < v (∑ i ∈ s, w i * c i) := by
    rw [hz]
    exact v.map_sum_lt one_ne_zero fun i hi => by rw [map_mul, hw1, one_mul]; exact hc i hi
  have he : ∑ i ∈ s, w i * a i = a j * (∑ i ∈ s, w i * c i + ∑ i ∈ s, w i * (a i / a j - c i)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by field_simp; ring
  rw [he, map_mul, v.map_add_eq_of_lt_left hlt, hz, mul_one]
  exact le_sup_right

theorem w286931 : w310076 := by
  intro hX hD F E ι _ _ _ a w s v hw ha w573381
  obtain ⟨u, hu⟩ := hX E (AlgebraicClosure E) v
  let f := IsScalarTower.toAlgHom F E (AlgebraicClosure E)
  have hf : ∀ z, u (f z) = v z := hu
  have := w348130 hD (fun i => f (a i)) (f ∘ w) s u (hw.map' f.injective) (fun i j h => ?_) ?_
  · simpa only [Function.comp, ← map_mul, ← map_sum, hf] using this
  · refine w922384 ?_ ((ha i j fun h' => h (h'.algHom f)).algebraMap (A := AlgebraicClosure E))
    rintro _ ⟨c, rfl⟩
    refine ⟨⟨f c, ?_⟩, rfl⟩
    rw [← image_singleton, ← adjoin_map]
    exact ⟨c, c.2, rfl⟩
  · rintro ⟨c, hc⟩ c0
    rw [range_comp, ← adjoin_map] at hc
    obtain ⟨c', hc', rfl⟩ := hc
    exact (hf c').trans (w573381 ⟨c', hc'⟩ fun e => c0 (Subtype.ext (by simpa using congrArg Subtype.val e)))

end w439130.w034418.v610620
