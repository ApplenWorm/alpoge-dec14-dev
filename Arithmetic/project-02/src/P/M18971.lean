import P.M97857
import P.M04593

noncomputable section

namespace w439130.w893729.v999155

open Module w902588 IntermediateField v425721 v234420 Filter w848704 Val
open scoped Classical NNReal

theorem w631961 : w404743 := by
  intro w794211 _ w613781 en no k K _ _ _ _ g n₀ n₁ m s r N L L' L₁ z X b e u hf hm hL' hL₁ f' f₁' h' h₁'
  have fin (L : ℕ) : (w623496 X b L).Finite := by
    obtain ⟨M, Q, hQ⟩ := en k K X s b hf.branch L
    exact hQ ▸ Set.finite_range Q
  let W : Set K := ({X.x} ∪ (Set.range f' ∪ Set.range f₁')) ∪
    ⋃ w ∈ v673867 n₀ n₁, Set.range (e w) ∪ Set.range fun j => X.D (e w j)
  have hW : W.Finite := ((Set.finite_singleton _).union ((Set.finite_range _).union (Set.finite_range _))).union
    ((v673867 n₀ n₁).finite_toSet.biUnion fun w _ => (Set.finite_range _).union (Set.finite_range _))
  have w512847 := ((Set.finite_range b).union ((Set.finite_range fun x : Fin r × Fin s => u x.1 x.2).union
    (Set.finite_range fun x : Fin r × Fin (dim g 2) => v908891 X b (u x.1) (e 2 x.2)))).union
    (((fin L).union ((fin L').union (fin L₁))).image2 (fun P φ => P.val φ) hW)
  refine ⟨w512847.toFinset, fun T hT A q c M M' M₁ σ σ' σ₁ f f₁ Q Q' Q₁ hq hc D hD w398159 => ?_⟩
  subst hD
  simp only [Set.Finite.mem_toFinset] at hT
  obtain ⟨g1, g2, w731638⟩ : Set.range Q = w623496 X b L ∧ Set.range Q' = w623496 X b L' ∧ Set.range Q₁ = w623496 X b L₁ := w398159.w623496
  have v1 (j φ) (h : φ ∈ W) : (Q j).val φ ∈ T := hT _ (.inr ⟨_, .inl (g1 ▸ ⟨j, rfl⟩), φ, h, rfl⟩)
  have v2 (j φ) (h : φ ∈ W) : (Q' j).val φ ∈ T := hT _ (.inr ⟨_, .inr (.inl (g2 ▸ ⟨j, rfl⟩)), φ, h, rfl⟩)
  have v3 (j φ) (h : φ ∈ W) : (Q₁ j).val φ ∈ T := hT _ (.inr ⟨_, .inr (.inr (w731638 ▸ ⟨j, rfl⟩)), φ, h, rfl⟩)
  have t1 (i j) : w479701 Q' f' i j ∈ T := v2 j _ (.inl (.inr (.inl ⟨i, rfl⟩)))
  have t2 (i j) : w479701 Q₁ f₁' i j ∈ T := v3 j _ (.inl (.inr (.inr ⟨i, rfl⟩)))
  have hx : X.x ∈ W := .inl (.inl rfl)
  have w823203 (ν w) (hw : w ∈ v673867 n₀ n₁) (i j) : w479701 Q (fun i => ∑ j, c ν w i j • e w j) i j ∈ T ∧
      w479701 Q (fun i => X.D (∑ j, c ν w i j • e w j)) i j ∈ T := by
    have hp := w073174 hf.low.2.1 hf.low.2.2 hw
    obtain ⟨p1, p2⟩ := (w613781 k K X s b hf.branch L w M Q _ (e w) (by omega) (hf.w253013.1.mono hp.2) g1
      (v359387.v509008 (hf.basis w hw).1)).2.1 _ (c ν w)
    rw [p1, p2, Matrix.mul_apply, Matrix.mul_apply]
    exact ⟨sum_mem fun l _ => mul_mem (hc ν w i l) (v1 j _ (.inr (Set.mem_biUnion hw (.inl ⟨l, rfl⟩)))),
      sum_mem fun l _ => mul_mem (hc ν w i l) (v1 j _ (.inr (Set.mem_biUnion hw (.inr ⟨l, rfl⟩))))⟩
  obtain ⟨w247127, w187560, w850106, w392929, w705478⟩ := w622321 n₀ n₁
  refine ⟨⟨fun i => hT _ (.inl (.inl ⟨i, rfl⟩)), fun a i => hT _ (.inl (.inr (.inl ⟨(a, i), rfl⟩))),
    fun j => v1 j _ hx, fun j => v2 j _ hx, fun j => v3 j _ hx,
    ((no k K X s b hf.branch L' m M' Q' _ f' (by omega) hL' g2 (v359387.v509008 h') h').2 σ' f w398159.basis.1
      w398159.unit.1).2.2 T t1,
    ((no k K X s b hf.branch L₁ 1 M₁ Q₁ _ f₁' one_pos hL₁ w731638 (v359387.v509008 h₁') h₁').2 σ₁ f₁ w398159.basis.2
      w398159.unit.2).2.2 T t2,
    fun ν => ⟨hq ν, fun i j => (w823203 ν _ w247127 i j).1, w823203 ν _ w187560, fun i j => (w823203 ν _ w850106 i j).1,
      fun i j => (w823203 ν _ w392929 i j).1, fun i j => (w823203 ν _ w705478 i j).1, fun a i => ?_⟩⟩, t1, t2⟩
  obtain ⟨ξ, hξ⟩ := (w794211 k K X s b hf.branch).1 (u a)
  have hm (j) : e 2 j ∈ X.R 2 0 := v359387.v509008 (hf.basis 2 w247127).1 j
  show v908891 X b (u a) (∑ j, c ν 2 i j • e 2 j) ∈ T
  rw [← hξ _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hm j)), map_sum]
  refine sum_mem fun j _ => ?_
  rw [map_smul, hξ _ (hm j)]
  exact mul_mem (hc ν 2 i j) (hT _ (.inl (.inr (.inr ⟨(a, j), rfl⟩))))

end w439130.w893729.v999155
