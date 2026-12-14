import P.M25476

noncomputable section

namespace w439130.w691679

open w439130.w633140

namespace w643677

theorem v044035 (L K L' K' : Type) [Field L] [Field K] [Algebra L K] [Field L'] [Field K']
    [Algebra L' K'] (φ : K →+* K') (n : ℕ) (D : Fin n → Derivation L K K) (z : Fin n → K)
    (D' : Derivation L' K' K') (w : K)
    (hφ : ∀ a : L, φ (algebraMap L K a) ∈ Set.range (algebraMap L' K')) (hD : w101243 D z) :
    D' (φ w) = ∑ i, φ (D i w) * D' (φ (z i)) := by
  let _ : Algebra K K' := φ.toAlgebra
  let _ : Algebra L K' := (φ.comp (algebraMap L K)).toAlgebra
  have : IsScalarTower L K K' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h0 : ∀ a : L, D' (φ (algebraMap L K a)) = 0 := by
    intro a
    obtain ⟨b, hb⟩ := hφ a
    rw [← hb]
    exact D'.map_algebraMap b
  let E : Derivation L K K' :=
    { toFun := fun v => D' (φ v)
      map_add' := fun u v => by simp only [map_add]
      map_smul' := fun a v => by
        rw [Algebra.smul_def, RingHom.id_apply, Algebra.smul_def]
        show D' (φ (algebraMap L K a * v)) = φ (algebraMap L K a) * D' (φ v)
        rw [map_mul, Derivation.leibniz, h0, smul_zero, add_zero, smul_eq_mul]
      map_one_eq_zero' := by
        show D' (φ 1) = 0
        rw [map_one, Derivation.map_one_eq_zero]
      leibniz' := fun u v => by
        show D' (φ (u * v)) = φ u * D' (φ v) + φ v * D' (φ u)
        rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul] }
  have key := congrArg E.liftKaehlerDifferential (hD.2 w)
  rw [Derivation.liftKaehlerDifferential_comp_D, map_sum] at key
  refine key.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul, Derivation.liftKaehlerDifferential_comp_D]
  rfl

end w643677

theorem w643677 : v651840 := by
  intro L K L' K' _ _ _ _ _ _ φ n D z D' w hφ hD
  exact w643677.v044035 L K L' K' φ n D z D' w hφ hD

end w439130.w691679
