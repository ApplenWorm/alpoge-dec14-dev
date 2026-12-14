import P.M38825
import P.M26108
import P.M62700
import P.M86999

open scoped NNReal BigOperators
noncomputable section
namespace w403962.v288354
open w357961 w357961.w075803 w903466

theorem w175828 (hV : w986935) : w927243 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, w650012, -⟩ := hV
  intro σ _ _ q _ V I I' E₀ p w922893 w005810 w636585
  obtain ⟨⟨J, w513829⟩, -⟩ := w636585.1
  obtain ⟨g, K, hK, hex⟩ := w080701.w070184 (J \ I') (I ∪ I')
  obtain ⟨-, hKI, w326324⟩ : Disjoint K (J \ I') ∧ Disjoint K I ∧ Disjoint K I' := by
    simpa [Finset.disjoint_union_right] using hK
  have hfix : w982874 g V = V := funext fun α =>
    w080701.Renaming.w238273 (w080701.w617952.renaming hex).1
      (Finset.disjoint_union_left.2 ⟨Finset.sdiff_disjoint, w326324⟩) (w922893 α)
  have w441161 := w650012 q V E₀ p w636585 (fun α => ⟨I', w922893 α⟩) g
  rw [hfix] at w441161
  refine ⟨fun α => w205776 g (E₀ α), w441161, ?_⟩
  have hJ' : DependsOn (fun ω α => E₀ α ω) ((J ∩ I' ∪ J \ I' : Finset v642603) : Set v642603) := by
    rwa [Finset.union_comm, Finset.sdiff_union_inter]
  have w485398 : Disjoint (J ∩ I') (J \ I' ∪ K) :=
    Finset.disjoint_union_right.2
      ⟨(Finset.disjoint_sdiff_inter J I').symm, (w326324.mono_right Finset.inter_subset_right).symm⟩
  refine w080701.w188743 (w080701.w617952.v006956 hex w485398 hJ')
    (w080701.w046331.w866709 I) ?_
  exact Finset.disjoint_union_left.2
    ⟨w005810.symm.mono_left Finset.inter_subset_right, hKI⟩

theorem w134278 (hW : w658347) : w283939 := by
  obtain ⟨-, -, -, -, -, -, -, w546358, hAnd, -⟩ := hW
  intro A d n S σ _ _ I F g y e p m m' hS hF
  refine w546358 S (m + m') (m + m') _ _ (hAnd S m m' _ _ hS hF) le_rfl ?_
  rintro P - ⟨hSP, E, hE, hind⟩
  obtain ⟨w, hw, hd⟩ := hSP E hE
  refine ⟨σ → ZMod ((P : ℕ) ^ n), fun ω α => w205776 g⁻¹ (E α) ω, g⁻¹ • w, hind, fun h hh => ?_, ?_⟩
  · have hT : w205776 (g * h * g⁻¹) (fun ω α => E α ω) = fun ω α => E α ω := by
      calc w205776 (g * h * g⁻¹) (fun ω α => E α ω)
          = w205776 g (w205776 h (w205776 g⁻¹ (fun ω α => E α ω))) := rfl
        _ = w205776 (g * g⁻¹) (fun ω α => E α ω) := congrArg (w205776 g) hh
        _ = fun ω α => E α ω := by rw [mul_inv_cancel]; rfl
    calc h • g⁻¹ • w = g⁻¹ • ((g * h * g⁻¹) • w) := by rw [mul_smul, mul_smul, inv_smul_smul]
      _ = g⁻¹ • w := by rw [hw _ fun α => funext fun ω => congrFun (congrFun hT ω) α]
  · have hr : A.w420401 P (g⁻¹ • y) = g⁻¹ • A.w420401 P y := v746865.w925127 P g⁻¹ y
    rw [hr, _root_.dist_smul]
    exact hd

theorem w348231 (hW : w658347) : w531816 := by
  obtain ⟨-, -, -, -, -, -, -, w546358, -⟩ := hW
  intro A d n S σ _ _ F y e p m e' p' m' hS he hp hm
  refine w546358 S m m' _ _ hS hm fun P _ hq E hE => ?_
  obtain ⟨w, hw, hd⟩ := hq E ⟨hE.1, hE.2.trans hp⟩
  exact ⟨w, hw, hd.trans he⟩

end w403962.v288354
