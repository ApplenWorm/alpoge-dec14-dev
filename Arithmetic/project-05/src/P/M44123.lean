module
public import P.M32566

@[expose] public section

namespace w439130.V.w052580

open AlgebraicGeometry CategoryTheory MvPolynomial NumberField

attribute [local instance] MvPolynomial.gradedAlgebra

instance w747706 : IsIntegral w256029 := w169432

instance w068521 : IsProper w746685 := w891726

instance w875427 : SmoothOfRelativeDimension 1 w746685 := w933977

instance w226261 : Nonempty (w702092 0) := w819591 0

noncomputable def w793116 : Fin 2 → w256029.functionField :=
  ![1, w097255]

noncomputable def w337898 (b : Fin 2) : w256029.affineOpens :=
  ⟨w702092 b, Proj.isAffineOpen_basicOpen _ _ (w274989 b) one_pos⟩

private lemma w035154 (x : w256029) : w078076 x 1 :=
  ⟨1, map_one _⟩

private lemma w732570 {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (s : Set A) : Algebra.adjoin R (insert 1 s) = Algebra.adjoin R s :=
  le_antisymm (Algebra.adjoin_le (Set.insert_subset (one_mem _) Algebra.subset_adjoin))
    (Algebra.adjoin_mono (Set.subset_insert _ _))

noncomputable def w481650 : w596018 ℚ where
  X := w256029
  toBase := w746685
  dim := 1
  algebra := w278752
  algebraMap_eq := rfl
  M := 1
  coord := w793116
  w979042 i := by
    have ht : (w097255 : w256029.functionField) ≠ 0 := w370215
    fin_cases i
    · simp [w793116]
    · simpa [w793116] using ht
  w667821 := w337898
  w483615 b x := by
    fin_cases b
    · refine (w484017 x).1.trans ?_
      simp [Fin.forall_fin_two, w793116, w035154]
    · have ht : (w097255 : w256029.functionField) ≠ 0 := w370215
      refine (w484017 x).2.trans ?_
      simp [Fin.forall_fin_two, w793116, w035154, div_self ht]
  w531633 x := (w474828 x).elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩
  w663707 b y := by
    let _ := w278752
    have ht : (w097255 : w256029.functionField) ≠ 0 := w370215
    fin_cases b
    · refine (w098483 y).1.trans ?_
      have : (Set.range fun i => w793116 i / w793116 0) =
          insert 1 {w097255} := by
        ext z
        simp only [Set.mem_range, Fin.exists_fin_two, w793116, Matrix.cons_val_zero,
          Matrix.cons_val_one, div_one, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      simp only [Fin.zero_eta, Fin.isValue]
      rw [this, w732570]
    · refine (w098483 y).2.trans ?_
      have : (Set.range fun i => w793116 i / w793116 1) =
          insert 1 {w097255⁻¹} := by
        ext z
        simp only [Set.mem_range, Fin.exists_fin_two, w793116, Matrix.cons_val_zero,
          Matrix.cons_val_one, one_div, div_self ht, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      simp only [Fin.mk_one, Fin.isValue]
      rw [this, w732570]

section

attribute [-instance] w596018.v398430

noncomputable abbrev w144015 : w481650.K :=
  w481650.coord 1

noncomputable def w356589 : MvPolynomial (Fin 2) (𝓞 ℚ) :=
  X 0 * X 1 * (X 1 - X 0)

noncomputable def w992668 : TopologicalSpace.Closeds w256029 :=
  ⟨ProjectiveSpectrum.zeroLocus w765699 {X 0 * X 1 * (X 1 - X 0)},
    ProjectiveSpectrum.isClosed_zeroLocus _ _⟩

noncomputable def w380778 : w256029.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal w992668

noncomputable def w673851 (b : Fin 2) : w481650.K :=
  aeval (fun i => w481650.coord i / w481650.coord b)
    (w356589.map (algebraMap (𝓞 ℚ) ℚ))

noncomputable def w463685 :
    Fin 2 → ⋀[w481650.K]^w481650.dim
      Ω[w481650.K⁄ℚ] :=
  ![exteriorPower.ιMulti _ _ fun _ => (w144015 * (w144015 - 1))⁻¹ •
      KaehlerDifferential.D ℚ w481650.K w144015,
    exteriorPower.ιMulti _ _ fun _ => (w144015 - 1)⁻¹ •
      KaehlerDifferential.D ℚ w481650.K w144015]

end

end w439130.V.w052580
