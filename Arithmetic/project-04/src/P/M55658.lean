import P.M63038

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w258468.w795754.Y
open MvPolynomial Set IntermediateField
open w258468.S (w390524)
variable {k F K L σ : Type} [Field k] [Field F] [Field K] [Field L]

theorem top [Algebra k L] (w : σ → L) {E : IntermediateField k L} (e : E = adjoin k (range w)) :
    ∃ v : σ → E, adjoin k (range v) = ⊤ ∧ ∀ o, (v o : L) = w o := by
  subst e
  refine ⟨fun o => ⟨w o, subset_adjoin _ _ ⟨o, rfl⟩⟩, map_injective (adjoin k (range w)).val ?_, fun _ => rfl⟩
  rw [adjoin_map, ← range_comp, ← AlgHom.fieldRange_eq_map, fieldRange_val]
  rfl

theorem gen [Algebra k L] (w : σ → L) : ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (j : E →ₐ[k] L) (v : σ → E),
    adjoin k (range v) = ⊤ ∧ j ∘ v = w :=
  let ⟨v, h, e⟩ := top (k := k) w rfl
  ⟨_, _, _, (adjoin k (range w)).val, v, h, _root_.funext e⟩

theorem v704198 [Algebra k L] [Finite σ] {w : σ → L} (h : adjoin k (range w) = ⊤) : w803620.v021549 k L := by
  have := fg_adjoin_of_finite (F := k) (finite_range w)
  rwa [h] at this

theorem v042171 [Algebra k L] {w : Option σ → L} (h : adjoin k (range w) = ⊤) (i : AlgebraicIndependent k (w ∘ some))
    (n : ¬ AlgebraicIndependent k w) : IsTranscendenceBasis k (w ∘ some) := by
  have a : IsAlgebraic (adjoin k (range (w ∘ some))) (w none) := isAlgebraic_adjoin_iff.2 (by_contra fun t => n (by
    have := AlgebraicIndependent.option_iff.2 ⟨i, t⟩
    convert this using 2 with o
    cases o <;> rfl))
  refine i.isTranscendenceBasis_iff_isAlgebraic.2 (isAlgebraic_adjoin_iff_top.1 ⟨fun x => ?_⟩)
  have l : adjoin k (range w) ≤ (algebraicClosure (adjoin k (range (w ∘ some))) L).restrictScalars k := adjoin_le_iff.2 (by
    rintro _ ⟨_ | o, rfl⟩
    · exact mem_algebraicClosure_iff.2 a
    · exact mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap
        (⟨w (some o), subset_adjoin _ _ ⟨o, rfl⟩⟩ : adjoin k (range (w ∘ some)))))
  exact mem_algebraicClosure_iff.1 (l (h ▸ mem_top))

theorem v616128 [Algebra k L] {w : Option σ → L} (t : IsTranscendenceBasis k (w ∘ some)) : ¬ AlgebraicIndependent k w := fun i => by
  have : AlgebraicIndependent k fun o : Option σ => o.elim (w none) (w ∘ some) := by
    convert i using 2 with o
    cases o <;> rfl
  exact (AlgebraicIndependent.option_iff.1 this).2 (t.isAlgebraic.isAlgebraic _)

theorem w064551 [Algebra k K] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] (j : K →ₐ[k] L) {w : Option σ → K}
    (t : IsTranscendenceBasis k (w ∘ some)) : w390524 F (j ∘ w) ≤ w390524 k w := by
  have l : adjoin k (range (w ∘ some)) ≤ ((adjoin F (range ((j ∘ w) ∘ some))).restrictScalars k).comap j := adjoin_le_iff.2 (by
    rintro _ ⟨o, rfl⟩
    exact subset_adjoin F (range ((j ∘ w) ∘ some)) ⟨o, rfl⟩)
  let φ : adjoin k (range (w ∘ some)) →+* adjoin F (range ((j ∘ w) ∘ some)) :=
    (j.toRingHom.comp (algebraMap (adjoin k (range (w ∘ some))) K)).codRestrict _ fun x => l x.2
  have i : IsIntegral (adjoin k (range (w ∘ some))) (w none) := (t.isAlgebraic_field.isAlgebraic _).isIntegral
  have z := Polynomial.map_aeval_eq_aeval_map (φ := φ) (ψ := j.toRingHom) (RingHom.ext fun _ => rfl)
    (minpoly (adjoin k (range (w ∘ some))) (w none)) (w none)
  rw [minpoly.aeval, map_zero] at z
  exact (Polynomial.natDegree_le_natDegree (minpoly.min _ _ ((minpoly.monic i).map φ) z.symm)).trans Polynomial.natDegree_map_le

section
variable [CharZero k] [Fintype σ] [Algebra k K] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] {j : K →ₐ[k] L}
  {v : Option σ → K} {R : MvPolynomial (Option σ) k}

theorem low (i : AlgebraicIndependent F ((j ∘ v) ∘ some)) (z : aeval (j ∘ v) (MvPolynomial.map (algebraMap k F) R) = 0) :
    AlgebraicIndependent k (v ∘ some) ∧ aeval v R = 0 := by
  refine ⟨.of_comp j (i.restrictScalars (algebraMap k F).injective), ?_⟩
  rwa [aeval_map_algebraMap, show aeval (j ∘ v) R = j (aeval v R) from (comp_aeval_apply v j R).symm, map_eq_zero] at z

theorem all (t : adjoin F (range (j ∘ v)) = ⊤) : adjoin F (range j) = ⊤ :=
  eq_top_iff.2 (t.ge.trans (adjoin.mono _ _ _ (range_comp_subset_range v j)))

theorem w807418 (down : w803620.w825979) (w514042 : adjoin k (range v) = ⊤) (t : adjoin F (range (j ∘ v)) = ⊤)
    (i : AlgebraicIndependent F ((j ∘ v) ∘ some)) (z : aeval (j ∘ v) (MvPolynomial.map (algebraMap k F) R) = 0)
    (n : MvPolynomial.map (algebraMap k F) R ≠ 0) (gt : GT.w909576 F L) :
    R ≠ 0 ∧ w390524 F (j ∘ v) ≤ w390524 k v ∧ GT.w909576 k K := by
  have n' : R ≠ 0 := fun e => n (by rw [e, map_zero])
  have t1 := v042171 t i fun a => n (algebraicIndependent_iff.1 a _ z)
  have t2 := v042171 w514042 (low i z).1 fun a => n' (algebraicIndependent_iff.1 a _ (low i z).2)
  exact ⟨n', w064551 j t2, down k F L K j (v704198 w514042) ⟨all t, t1.cardinalMk_eq_trdeg.symm.trans t2.cardinalMk_eq_trdeg⟩ gt⟩

theorem up (sub : w803620.w456900) (t : adjoin F (range (j ∘ v)) = ⊤) (gt : GT.w909576 k K) : GT.w909576 F L :=
  sub k F L K j gt (v704198 t) ⟨fun x => isAlgebraic_algebraMap (⟨x, (all t).ge mem_top⟩ : adjoin F (range j))⟩
end

theorem o097893 [Algebra k L] [IsAlgClosed k] {W : IntermediateField k L} (h : W ≠ ⊥) {y : σ → W} (t : IsTranscendenceBasis k y) :
    Nonempty σ := by
  by_contra n
  rw [not_nonempty_iff, t.isEmpty_iff_isAlgebraic] at n
  refine h (eq_bot_iff.2 fun x hx => ?_)
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := W)).2 ⟨x, hx⟩
  exact mem_bot.2 ⟨c, congrArg Subtype.val hc⟩

theorem v758983 (d e : ℕ) (h : d < e) : ∃ f : Fin e → Option (Fin d), f.Surjective :=
  Function.exists_surjective_iff.2 ⟨⟨fun _ => none⟩, Function.Embedding.nonempty_of_card_le (by simpa using h)⟩

end w258468.w795754.Y
