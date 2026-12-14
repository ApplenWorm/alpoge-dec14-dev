module
public import P.M13684

@[expose] public section

noncomputable section

namespace w439130.w611278

open NumberField IsDedekindDomain

namespace w219925

variable {g : ℕ} {L K : Type} [Field L] [Field K] [Algebra L K]

private theorem w350848 :
    Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K)
      (IsScalarTower.toAlgHom L L K)) := by
  have h : Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K)
      (IsScalarTower.toAlgHom L L K) = (Algebra.TensorProduct.rid L L K).toAlgHom :=
    Algebra.TensorProduct.ext' fun a b => by
      simp [Algebra.TensorProduct.productMap_apply_tmul, Algebra.smul_def, mul_comm]
  rw [h]
  exact (Algebra.TensorProduct.rid L L K).injective

private theorem w940326 :
    IntermediateField.adjoin L (Set.range (algebraMap K K)) = ⊤ := by
  simp [Algebra.algebraMap_self, IntermediateField.adjoin_univ]

variable [NumberField L]

private theorem w528593 (w : HeightOneSpectrum (𝓞 L)) : w886516 w w :=
  fun _ => Iff.rfl

theorem w622774 : w109744 (g := g) := by
  intro L K _ _ _ _ m hU
  obtain ⟨c, hc, w119982⟩ := hU
  refine ⟨c, hc, fun w => ?_⟩
  have hsup : (⨆ (O : ValuationSubring K)
      (_ : ∀ c' : L, algebraMap L K c' ∈ O ↔ w.valuation L c' ≤ 1)
      (_ : ∀ a : K, ∃ k : ℕ, algebraMap L K ((Ideal.absNorm w.asIdeal : L) ^ k) * a ∈ O),
      sInf ((fun t : ℝ => (t : EReal)) '' m.w588572 (L' := L) (K' := K) w w O)) ≤
      ((w823236 w w c : ℝ) : EReal) := by
    refine iSup₂_le fun O hO => iSup_le fun _ => sInf_le ⟨w823236 w w c, ?_, rfl⟩
    refine ⟨c, hc, ?_, rfl⟩
    exact w119982 L K w O fun c' h => (hO c').2 h
  unfold w229363
  refine le_trans ?_ hsup
  refine iInf_le_of_le L (iInf_le_of_le inferInstance (iInf_le_of_le inferInstance
    (iInf_le_of_le (Algebra.id L) (iInf_le_of_le K (iInf_le_of_le inferInstance
    (iInf_le_of_le inferInstance (iInf_le_of_le inferInstance (iInf_le_of_le (Algebra.id K)
    (iInf_le_of_le inferInstance (iInf_le_of_le inferInstance (iInf_le_of_le w
    (iInf_le_of_le w350848 (iInf_le_of_le w940326
    (iInf_le_of_le (w528593 w) le_rfl))))))))))))))

end w219925

end w439130.w611278
