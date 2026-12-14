import P.M58238

noncomputable section

namespace w439130.w285463.v861911



namespace w837282

open IntermediateField Polynomial

theorem w913582 {E L : Type} [Field E] [Field L] [Algebra E L] (a b : L)
    (G : MvPolynomial (Fin 2) E) (hb : Transcendental E b) (hG : G ≠ 0)
    (h0 : MvPolynomial.aeval ![a, b] G = 0) :
    ∃ P : E⟮b⟯[X], P ≠ 0 ∧ P.natDegree ≤ G.totalDegree ∧ aeval a P = 0 := by
  let φ : MvPolynomial (Fin 1) E →ₐ[E] E⟮b⟯ :=
    MvPolynomial.aeval fun _ => ⟨b, mem_adjoin_simple_self E b⟩
  have hφ : Function.Injective φ := by
    have hind : AlgebraicIndependent E (fun _ : Fin 1 => b) :=
      algebraicIndependent_unique_type_iff.2 hb
    have hcomp : (IsScalarTower.toAlgHom E E⟮b⟯ L).comp φ =
        MvPolynomial.aeval (fun _ : Fin 1 => b) := by
      apply MvPolynomial.algHom_ext; intro i; simp [φ]
    have hinj := algebraicIndependent_iff_injective_aeval.1 hind
    rw [← hcomp, AlgHom.coe_comp] at hinj
    exact hinj.of_comp
  have key : ∀ F : MvPolynomial (Fin 2) E,
      eval₂ ((algebraMap E⟮b⟯ L).comp φ.toRingHom) a (MvPolynomial.finSuccEquiv E 1 F) =
        MvPolynomial.aeval ![a, b] F := by
    intro F
    induction F using MvPolynomial.induction_on with
    | C c => simp [φ, MvPolynomial.finSuccEquiv_apply]
    | add p q hp hq => simp only [map_add, eval₂_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, eval₂_mul, hp]
      congr 1
      fin_cases i
      · simp [MvPolynomial.finSuccEquiv_X_zero]
      · have h1 : (⟨1, by omega⟩ : Fin 2) = (0 : Fin 1).succ := rfl
        simp only [h1, MvPolynomial.finSuccEquiv_X_succ, eval₂_C]
        simp [φ]
  refine ⟨(MvPolynomial.finSuccEquiv E 1 G).map φ.toRingHom, ?_, ?_, ?_⟩
  · rw [Ne, Polynomial.map_eq_zero_iff hφ]
    intro h
    exact hG ((MvPolynomial.finSuccEquiv E 1).injective (by rw [h, map_zero]))
  · refine (natDegree_map_le).trans ?_
    rw [MvPolynomial.natDegree_finSuccEquiv]
    exact MvPolynomial.degreeOf_le_totalDegree G 0
  · rw [aeval_def, eval₂_map, key, h0]

theorem w665898 {E L : Type} [Field E] [Field L] [Algebra E L] (n : ℕ) (a b : L)
    (G : MvPolynomial (Fin 2) E) (hb : Transcendental E b) (hG : G ≠ 0)
    (h0 : MvPolynomial.aeval ![a, b] G = 0) :
    IsAlgebraic E⟮b⟯ a ∧ ((∀ S : IntermediateField E L, a ∈ S → b ∈ S → S = ⊤) →
      G.totalDegree ≤ n → FiniteDimensional E⟮b⟯ L ∧ Module.finrank E⟮b⟯ L ≤ n) := by
  obtain ⟨P, hP0, hPdeg, hPa⟩ := w913582 a b G hb hG h0
  have halg : IsAlgebraic E⟮b⟯ a := ⟨P, hP0, hPa⟩
  refine ⟨halg, fun htop hn => ?_⟩
  have hint : IsIntegral E⟮b⟯ a := halg.isIntegral
  have hS : (E⟮b⟯⟮a⟯).restrictScalars E = ⊤ := by
    apply htop
    · exact mem_adjoin_simple_self _ a
    · exact (E⟮b⟯⟮a⟯).algebraMap_mem ⟨b, mem_adjoin_simple_self E b⟩
  have w578022 : E⟮b⟯⟮a⟯ = ⊤ :=
    restrictScalars_injective E (by rw [hS, restrictScalars_top])
  have hfin : FiniteDimensional E⟮b⟯ E⟮b⟯⟮a⟯ := adjoin.finiteDimensional hint
  have hrank : Module.finrank E⟮b⟯ L = (minpoly E⟮b⟯ a).natDegree := by
    rw [← finrank_top', ← w578022, adjoin.finrank hint]
  refine ⟨?_, ?_⟩
  · rw [w578022] at hfin
    exact (IntermediateField.topEquiv (F := E⟮b⟯) (E := L)).toLinearEquiv.finiteDimensional
  · rw [hrank]
    refine le_trans ?_ (hPdeg.trans hn)
    exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero E⟮b⟯ a hP0 hPa)

end w837282

theorem w362579 : w854898 := by
  intro _ E L _ _ _ n z G
  have hz : z = ![z 0, z 1] := by
    funext i; fin_cases i <;> rfl
  have w221939 : MvPolynomial.aeval ![z 1, z 0]
      (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) G) = MvPolynomial.aeval z G := by
    have hc : ![z 1, z 0] ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = z := by
      funext i; fin_cases i <;> simp
    rw [MvPolynomial.aeval_rename, hc]
  have w795580 : (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) G).totalDegree ≤ G.totalDegree :=
    MvPolynomial.totalDegree_rename_le _ G
  have htop : w486150 n z G → ∀ S : IntermediateField E L, z 0 ∈ S → z 1 ∈ S → S = ⊤ := by
    intro hP S h0 h1
    apply eq_top_iff.2
    rw [← hP.1, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact h0
    · exact h1
  refine ⟨fun hP hT => ?_, fun j hj => ?_⟩
  · by_contra w713276
    push Not at w713276
    apply Algebra.transcendental_iff_not_isAlgebraic.1 hT
    have w264725 : ∀ i, IsIntegral E (z i) := fun i => by
      exact (not_not.1 (w713276 i) : IsAlgebraic E (z i)).isIntegral
    have halg : Algebra.IsAlgebraic E (IntermediateField.adjoin E (Set.range z)) :=
      IntermediateField.isAlgebraic_adjoin (by rintro _ ⟨i, rfl⟩; exact w264725 i)
    refine ⟨fun x => ?_⟩
    have hx : x ∈ IntermediateField.adjoin E (Set.range z) := by rw [hP.1]; trivial
    exact (IntermediateField.isAlgebraic_iff (x := ⟨x, hx⟩)).1
      (Algebra.IsAlgebraic.isAlgebraic _)
  · fin_cases j
    · have hj' : Transcendental E (z 0) := hj
      have key := fun (hG : G ≠ 0) (h0 : MvPolynomial.aeval z G = 0) =>
        w837282.w665898 n (z 1) (z 0) _ hj' (by
          intro h; apply hG
          exact MvPolynomial.rename_injective _ (Equiv.injective _) (by rw [h, map_zero]))
          (w221939.trans h0)
      refine ⟨fun hG h0 i => ?_, fun hP => ?_⟩
      · fin_cases i
        · exact isAlgebraic_algebraMap
            (⟨z 0, IntermediateField.mem_adjoin_simple_self E (z 0)⟩ :
              IntermediateField.adjoin E {z 0})
        · exact (key hG h0).1
      · exact (key hP.2.1 hP.2.2.1).2 (fun S h1 h0 => htop hP S h0 h1)
          (w795580.trans hP.2.2.2)
    · have hj' : Transcendental E (z 1) := hj
      have key := fun (hG : G ≠ 0) (h0 : MvPolynomial.aeval z G = 0) =>
        w837282.w665898 n (z 0) (z 1) G hj' hG (by rw [← hz]; exact h0)
      refine ⟨fun hG h0 i => ?_, fun hP => ?_⟩
      · fin_cases i
        · exact (key hG h0).1
        · exact isAlgebraic_algebraMap
            (⟨z 1, IntermediateField.mem_adjoin_simple_self E (z 1)⟩ :
              IntermediateField.adjoin E {z 1})
      · exact (key hP.2.1 hP.2.2.1).2 (htop hP)
          hP.2.2.2

end w439130.w285463.v861911
