module
public import P.M99097

@[expose] public section

namespace w439130.V.w052580

open AlgebraicGeometry CategoryTheory MvPolynomial w596018

attribute [local instance] MvPolynomial.gradedAlgebra

private noncomputable def w384502 [IsIntegral w256029] [Nonempty (w702092 0)] :
    Fin 2 → w256029.functionField :=
  ![1, w097255]

private lemma w035154 [IsIntegral w256029] (x : w256029) :
    w078076 x 1 :=
  ⟨1, map_one _⟩

private lemma w732570 {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (s : Set A) : Algebra.adjoin R (insert 1 s) = Algebra.adjoin R s :=
  le_antisymm (Algebra.adjoin_le (Set.insert_subset (one_mem _) Algebra.subset_adjoin))
    (Algebra.adjoin_mono (Set.subset_insert _ _))

private noncomputable def w219650 [IsIntegral w256029] [IsProper w746685]
    [SmoothOfRelativeDimension 1 w746685] [Nonempty (w702092 0)]
    (w713276 : w035599) (hcov : w237401) (hmem : w331009)
    (hreg : w833264) : w596018 ℚ where
  X := w256029
  toBase := w746685
  dim := 1
  algebra := w278752
  algebraMap_eq := rfl
  M := 1
  coord := w384502
  w979042 i := by
    fin_cases i
    · simp [w384502]
    · simpa [w384502] using w713276
  w667821 i := ⟨w702092 i, Proj.isAffineOpen_basicOpen _ _ (w274989 i) one_pos⟩
  w483615 b x := by
    fin_cases b
    · refine (hmem x).1.trans ?_
      simp [Fin.forall_fin_two, w384502, w035154]
    · have ht : (w097255 : w256029.functionField) ≠ 0 := w713276
      refine (hmem x).2.trans ?_
      simp [Fin.forall_fin_two, w384502, w035154, div_self ht]
  w531633 x := (hcov x).elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩
  w663707 b y := by
    let _ := w278752
    have ht : (w097255 : w256029.functionField) ≠ 0 := w713276
    fin_cases b
    · refine (hreg y).1.trans ?_
      have : (Set.range fun i => w384502 i / w384502 0) = insert 1 {w097255} := by
        ext z
        simp only [Set.mem_range, Fin.exists_fin_two, w384502, Matrix.cons_val_zero,
          Matrix.cons_val_one, div_one, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      simp only [Fin.zero_eta, Fin.isValue]
      rw [this, w732570]
    · refine (hreg y).2.trans ?_
      have : (Set.range fun i => w384502 i / w384502 1) = insert 1 {w097255⁻¹} := by
        ext z
        simp only [Set.mem_range, Fin.exists_fin_two, w384502, Matrix.cons_val_zero,
          Matrix.cons_val_one, one_div, div_self ht, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      simp only [Fin.mk_one, Fin.isValue]
      rw [this, w732570]

private lemma w809197 {k K : Type} [Field k] [Field K] [Algebra k K] (t : K) :
    (1 / t) ^ 2 • exteriorPower.ιMulti K 1 (fun _ : Fin 1 => KaehlerDifferential.D k K t) =
      -exteriorPower.ιMulti K 1 (fun _ : Fin 1 => KaehlerDifferential.D k K t⁻¹) := by
  apply (exteriorPower.oneEquiv K Ω[K⁄k]).injective
  rw [map_smul, map_neg, exteriorPower.oneEquiv_ιMulti, exteriorPower.oneEquiv_ιMulti,
    Derivation.leibniz_inv]
  simp [one_div]

section

attribute [-instance] w596018.v398430

variable [IsIntegral w256029] [IsProper w746685] [SmoothOfRelativeDimension 1 w746685]
  [Nonempty (w702092 0)] (w713276 : w035599) (hcov : w237401)
  (hmem : w331009) (hreg : w833264)

private lemma w921943 : (w219650 w713276 hcov hmem hreg).coord 0 = 1 := rfl

private lemma w651068 :
    (w219650 w713276 hcov hmem hreg).coord 1 = w097255 := rfl

private noncomputable def w023032 :
    ⋀[(w219650 w713276 hcov hmem hreg).K]^(w219650 w713276 hcov hmem hreg).dim
      Ω[(w219650 w713276 hcov hmem hreg).K⁄ℚ] :=
  exteriorPower.ιMulti (w219650 w713276 hcov hmem hreg).K 1
    fun _ => KaehlerDifferential.D ℚ (w219650 w713276 hcov hmem hreg).K w097255

private lemma w929125 (hdiff : w155746) :
    w023032 w713276 hcov hmem hreg ≠ 0 := by
  intro h
  apply hdiff
  have := congrArg (exteriorPower.oneEquiv (w219650 w713276 hcov hmem hreg).K
    Ω[(w219650 w713276 hcov hmem hreg).K⁄ℚ]) h
  dsimp only [w023032] at this
  rw [exteriorPower.oneEquiv_ιMulti] at this
  exact this.trans (LinearEquiv.map_zero _)

private lemma w290018 :
    (w219650 w713276 hcov hmem hreg).w670745 ⊤ 2 (w023032 w713276 hcov hmem hreg) := by
  intro x
  rcases hcov x with hx | hx
  · obtain ⟨s, hs⟩ : w078076 (X := (w219650 w713276 hcov hmem hreg).X) x w097255 :=
      (hmem x).1.1 hx
    refine ⟨0, hx, (w219650 w713276 hcov hmem hreg).w667821 0, hx, 1, by simp, 1, fun _ => 1,
      fun _ _ => s, ?_⟩
    simp only [w921943, hs, Finset.univ_unique, Finset.sum_singleton, map_one,
      one_mul, div_one, one_pow]
    rfl
  · obtain ⟨s, hs⟩ : w078076 (X := (w219650 w713276 hcov hmem hreg).X) x w097255⁻¹ :=
      (hmem x).2.1 hx
    refine ⟨1, hx, (w219650 w713276 hcov hmem hreg).w667821 1, hx, 1, by simp, 1, fun _ => -1,
      fun _ _ => s, ?_⟩
    simp only [w921943, w651068, hs, Finset.univ_unique,
      Finset.sum_singleton, map_one, one_mul, map_neg, neg_smul, one_smul]
    exact w809197 (k := ℚ) (K := (w219650 w713276 hcov hmem hreg).K) w097255

end

theorem w840055 : w136884 := by
  intro w924432 w031074 hsmooth hnon hcov w713276 hmem hreg hdiff w167635
  have : IsIntegral w256029 := w924432
  have : IsProper w746685 := w031074
  have : SmoothOfRelativeDimension 1 w746685 := hsmooth
  have : Nonempty (w702092 0) := hnon 0
  obtain ⟨pt, iso, hiso⟩ := w167635
  exact ⟨w219650 w713276 hcov hmem hreg, rfl, ⟨⟨pt, iso, hiso⟩⟩, w023032 w713276 hcov hmem hreg,
    w929125 w713276 hcov hmem hreg hdiff, w290018 w713276 hcov hmem hreg⟩

end w439130.V.w052580
