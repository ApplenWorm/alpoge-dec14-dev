import P.M64945
import P.M26108

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.v234420.w727035.w648824
open w357961 w357961.w075803 w903466 w439130.E w439130.E.v208099 w439130.E.v234420

theorem w129281 (hV : w994447) : w834185 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, w650012, -⟩ := hV
  intro σ _ _ q _ V I I' E₀ p w922893 w005810 w636585
  obtain ⟨⟨J, w513829⟩, -⟩ := w636585.1
  obtain ⟨g, K, hK, hex⟩ := w080701.w070184 (J \ I') (I ∪ I')
  have w994600 := (w080701.w617952.renaming hex).1
  have hdisj : Disjoint (J \ I' ∪ K) I' := by
    rw [Finset.disjoint_left] at hK ⊢
    intro x hx hx'
    rcases Finset.mem_union.1 hx with hx | hx
    · exact (Finset.mem_sdiff.1 hx).2 hx'
    · exact hK hx (Finset.mem_union_right _ (Finset.mem_union_right _ hx'))
  have hfix : w060389 g V = V := funext fun α => w080701.Renaming.w238273 w994600 hdisj (w922893 α)
  have w441161 := w650012 q V E₀ p w636585 (fun α => ⟨I', w922893 α⟩) g
  rw [hfix] at w441161
  refine ⟨fun α => w205776 g (E₀ α), w441161, ?_⟩
  have hJ' : DependsOn (fun ω α => E₀ α ω) (((J ∩ I' ∪ J \ I' : Finset v642603)) : Set v642603) := by
    have e : J ∩ I' ∪ J \ I' = J := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [e]; exact w513829
  have w485398 : Disjoint (J ∩ I') (J \ I' ∪ K) := by
    rw [Finset.disjoint_left] at hK ⊢
    intro x hx hx'
    have w528797 := (Finset.mem_inter.1 hx).2
    rcases Finset.mem_union.1 hx' with hx' | hx'
    · exact (Finset.mem_sdiff.1 hx').2 w528797
    · exact hK hx' (Finset.mem_union_right _ (Finset.mem_union_right _ w528797))
  have w578199 : DependsOn (fun ω α => w205776 g (E₀ α) ω) (((J ∩ I' ∪ K : Finset v642603)) : Set v642603) :=
    w080701.w617952.v006956 hex w485398 hJ'
  refine w080701.w188743 w578199 (w080701.w046331.w866709 I) ?_
  rw [Finset.disjoint_left] at hK w005810 ⊢
  intro x hx hxI
  rcases Finset.mem_union.1 hx with hx | hx
  · exact w005810 hxI (Finset.mem_inter.1 hx).2
  · exact hK hx (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))

theorem w365464 (hW : w564478) : w364386 := by
  obtain ⟨-, -, -, -, -, -, -, w546358, hAnd, -⟩ := hW
  intro A d n S σ _ _ I F g y e p m m' hS hF
  refine w546358 S (m + m') (m + m') _ _ (hAnd S m m' _ _ hS hF) le_rfl ?_
  rintro P - ⟨hSP, E, hE, hind⟩
  obtain ⟨w, hw, hd⟩ := hSP E hE
  refine ⟨σ → ZMod ((P : ℕ) ^ n), fun ω α => w205776 g⁻¹ (E α) ω, g⁻¹ • w, hind, ?_, ?_⟩
  · intro h hh
    have hT : w205776 (g * h * g⁻¹) (fun ω α => E α ω) = fun ω α => E α ω := by
      calc w205776 (g * h * g⁻¹) (fun ω α => E α ω) = w205776 g (w205776 h (w205776 g⁻¹ (fun ω α => E α ω))) := rfl
        _ = w205776 g (w205776 g⁻¹ (fun ω α => E α ω)) := congrArg (w205776 g) hh
        _ = w205776 (g * g⁻¹) (fun ω α => E α ω) := rfl
        _ = fun ω α => E α ω := by rw [mul_inv_cancel]; rfl
    have hfix : (g * h * g⁻¹) • w = w := hw _ fun α => funext fun ω => congrFun (congrFun hT ω) α
    calc h • g⁻¹ • w = g⁻¹ • ((g * h * g⁻¹) • w) := by rw [mul_smul, mul_smul, inv_smul_smul]
      _ = g⁻¹ • w := by rw [hfix]
  · have hr : A.w420401 P (g⁻¹ • y) = g⁻¹ • A.w420401 P y := v746865.w925127 P g⁻¹ y
    rw [hr, _root_.dist_smul]
    exact hd

theorem w348231 (hW : w564478) : w531816 := by
  obtain ⟨-, -, -, -, -, -, -, w546358, -⟩ := hW
  intro A d n S σ _ _ F y e p m e' p' m' hS he hp hm
  refine w546358 S m m' _ _ hS hm ?_
  intro P _ hq E hE
  obtain ⟨w, hw, hd⟩ := hq E ⟨hE.1, hE.2.trans hp⟩
  exact ⟨w, hw, hd.trans he⟩

theorem w449828 : w674515 := fun hV _ => w129281 hV
theorem w112342 : w556984 := fun _ hW => w365464 hW
theorem w046908 : w955174 := fun _ hW => w348231 hW

end w439130.E.v234420.w727035.w648824
