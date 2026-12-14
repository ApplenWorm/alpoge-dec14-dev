import P.M25132
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w901613.w091329
open MvPolynomial IntermediateField Filter w955610 E291425 ENNReal
noncomputable section

theorem w003452 {ι Φ : Type} [Field Φ] [Algebra w687479 Φ] {t : ι → Φ} (hb : IsTranscendenceBasis w687479 t) (x : ι → Φ) :
    ∃ D : Derivation w687479 Φ Φ, ∀ i, D (t i) = x i := by
  let f : MvPolynomial ι w687479 →ₐ[w687479] Φ := aeval t
  let g : MvPolynomial ι w687479 →ₐ[w687479] TrivSqZeroExt Φ Φ := aeval fun s => .inl (t s) + .inr (x s)
  have hfg : (TrivSqZeroExt.fstHom w687479 Φ Φ).comp g = f := MvPolynomial.algHom_ext fun s => by simp [f, g]
  let _ : Algebra (MvPolynomial ι w687479) Φ := f.toRingHom.toAlgebra
  let _ : Algebra (MvPolynomial ι w687479) (TrivSqZeroExt Φ Φ) := g.toRingHom.toAlgebra
  have : FaithfulSMul (MvPolynomial ι w687479) Φ := (faithfulSMul_iff_algebraMap_injective _ _).2 hb.1
  have : Algebra.IsAlgebraic (MvPolynomial ι w687479) Φ :=
    (Algebra.isAlgebraic_ringHom_iff_of_comp_eq hb.1.aevalEquiv (RingEquiv.refl Φ)
      (RingHom.ext fun p => hb.1.algebraMap_aevalEquiv p)).1 hb.isAlgebraic
  let _ := FractionRing.liftAlgebra (MvPolynomial ι w687479) Φ
  have : Algebra.IsAlgebraic (FractionRing (MvPolynomial ι w687479)) Φ :=
    (IsFractionRing.comap_isAlgebraic_iff (A := MvPolynomial ι w687479)).1 inferInstance
  have := Algebra.FormallyEtale.of_isSeparable (FractionRing (MvPolynomial ι w687479)) Φ
  have := Algebra.FormallySmooth.comp (MvPolynomial ι w687479) (FractionRing (MvPolynomial ι w687479)) Φ
  obtain ⟨φ, h1⟩ : ∃ φ : Φ →ₐ[MvPolynomial ι w687479] TrivSqZeroExt Φ Φ, ∀ x, (φ x).fst = x :=
    ⟨_, Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id _ Φ)
      ⟨(TrivSqZeroExt.fstHom w687479 Φ Φ).toRingHom, AlgHom.congr_fun hfg⟩ (fun x => ⟨.inl x, rfl⟩)
      ⟨2, TrivSqZeroExt.kerIdeal_sq Φ Φ⟩⟩
  have h2 : ∀ p, φ (f p) = g p := φ.commutes
  refine ⟨Derivation.mk' ⟨⟨fun x => (φ x).snd, fun a b => by simp⟩, fun c x => ?_⟩ fun a b => by simp [h1, mul_comm],
    fun i => ?_⟩
  · have := h2 (algebraMap w687479 _ c)
    rw [f.commutes, g.commutes] at this
    simp [Algebra.smul_def, this, TrivSqZeroExt.algebraMap_eq_inl']
  · change (φ (t i)).snd = x i
    simpa [f, g] using congrArg TrivSqZeroExt.snd (h2 (X i))


theorem w744627 {k : Type} [Field k] {t : ℕ}
    {b : MvPolynomial (Fin t) k} (hb : b ≠ 0) : ∃ (G : MvPolynomial (Fin (t + 1)) k) (e : ℕ), G ≠ 0 ∧
    G.IsHomogeneous e ∧ ∀ (L : Type) [CommRing L] [Algebra k L] (y : Fin (t + 1) → L), y 0 = 1 →
      aeval y G = aeval (y ∘ Fin.succ) b := by
  have h1 : ∀ (L : Type) [CommRing L] [Algebra k L] (y : Fin (t + 1) → L), y 0 = 1 → aeval y (∑ i ∈ Finset.range
      (b.totalDegree + 1), X 0 ^ (b.totalDegree - i) * rename Fin.succ (homogeneousComponent i b)) =
        aeval (y ∘ Fin.succ) b := fun L _ _ y hy => by
    conv_rhs => rw [← sum_homogeneousComponent b]
    simp only [map_sum, map_mul, map_pow, aeval_X, hy, one_pow, one_mul, aeval_rename]
  refine ⟨_, b.totalDegree, fun h0 => hb ?_, IsHomogeneous.sum _ _ _ fun i hi => ?_, h1⟩
  · have := h1 (MvPolynomial (Fin t) k) (Fin.cons 1 X) rfl
    rw [h0, map_zero] at this
    exact (aeval_X_left_apply b).symm.trans this.symm
  · have := (isHomogeneous_X_pow (R := k) (0 : Fin (t + 1)) (b.totalDegree - i)).mul
      ((homogeneousComponent_isHomogeneous i b).rename_isHomogeneous (f := Fin.succ))
    rwa [Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))] at this

theorem w070305 {R k Ω τ : Type} [CommRing R] [Field k] [Field Ω] [Algebra R Ω] [Fintype τ] (D : Derivation R Ω Ω)
    (φ : k →+* Ω) (ξ : τ → Ω) (F : MvPolynomial τ k) (h : ∀ α, D (φ (F.coeff α)) = 0) :
    D (eval₂Hom φ ξ F) = ∑ l, eval₂Hom φ ξ (pderiv l F) * D (ξ l) := by
  classical
  let K : Subring k :=
    { carrier := {c | D (φ c) = 0}
      mul_mem' := fun {a b} (ha : D (φ a) = 0) (hb : D (φ b) = 0) => show D (φ (a * b)) = 0 by simp [ha, hb]
      add_mem' := fun {a b} (ha : D (φ a) = 0) (hb : D (φ b) = 0) => show D (φ (a + b)) = 0 by simp [ha, hb]
      neg_mem' := fun {a} (ha : D (φ a) = 0) => show D (φ (-a)) = 0 by simp [ha]
      one_mem' := show D (φ 1) = 0 by simp
      zero_mem' := show D (φ 0) = 0 by simp }
  obtain ⟨G, rfl⟩ : ∃ G : MvPolynomial τ K, MvPolynomial.map K.subtype G = F :=
    ⟨∑ α ∈ F.support, monomial α ⟨_, h α⟩, by
      rw [map_sum]; exact (Finset.sum_congr rfl fun α _ => map_monomial _ _ _).trans F.as_sum.symm⟩
  clear h
  induction G using MvPolynomial.induction_on with
  | C a =>
    simp only [map_C, eval₂Hom_C, pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]
    exact a.2
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have e : ∑ l, eval₂Hom φ ξ (pderiv l (X i)) * D (ξ l) = D (ξ i) := by
      rw [Finset.sum_eq_single i (fun l _ h => by rw [pderiv_X_of_ne h.symm, map_zero, zero_mul]) (by simp),
        pderiv_X_self, map_one, one_mul]
    simp only [map_mul, map_X, eval₂Hom_X', Derivation.leibniz, smul_eq_mul, map_add, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum, e, hp]
    first | done | exact add_comm _ _

def w707046 {R : Type} [CommRing R] (f : Fin 2 → w704041 R 2) : w704041 R 2 :=
  pderiv 1 (f 0) * pderiv 2 (f 1) - pderiv 1 (f 1) * pderiv 2 (f 0)

theorem w390936 (hV : w262917) {k Ω B : Type} [Field k] [Algebra w687479 k] [Field Ω] [Fintype B] (φ : k →+* Ω)
    (ξ : Fin 3 → Ω) (w988070 : ξ 0 = 1) (gen : ∀ F : w704041 k 2, w042895 F → eval₂Hom φ ξ F ≠ 0) (f : B → Fin 2 → w704041 k 2)
    (hf : ∀ β i, w042895 (f β i)) (w513829 : ∀ β, w042895 (w707046 (f β))) {ε : ℝ} (hε : 0 < ε) :
    ∃ (τ : Type) (_ : Fintype τ) (t : τ → k) (G : Finset Ω) (N : ℕ) (e : Fin N → Fin 2 ⊕ τ), (∀ l, t l ≠ 0) ∧
      ∀ (σ : w816080) (z : w439130.V.v294081 Ω σ.Q), (∀ g ∈ G, g ∈ z.A ∧ σ.v721114 (z.val g)) →
        σ.w130151 (fun β => z.val (eval₂Hom φ ξ (w707046 (f β)) / eval₂Hom φ ξ (f β 0 * f β 1 * C (∏ l, t l))))
          (fun β i => z.val (eval₂Hom φ ξ (Sum.elim (f β) (fun l => C (t l)) (e i))))
          (ENNReal.ofReal ε * σ.w868153 fun o : Fin 3 ⊕ τ ⊕ B × Fin 2 => z.val (eval₂Hom φ ξ
            (Sum.elim X (Sum.elim (fun l => C (t l)) fun p => f p.1 p.2) o))) := by
  classical
  letI : Algebra k Ω := φ.toAlgebra
  letI : Algebra w687479 Ω := (φ.comp (algebraMap w687479 k)).toAlgebra
  haveI : IsScalarTower w687479 k Ω := IsScalarTower.of_algebraMap_eq' rfl
  have ind : AlgebraicIndependent k (ξ ∘ Fin.succ) := algebraicIndependent_iff.2 fun P hP => by_contra fun h0 => by
    obtain ⟨H, d, h1, h2, h3⟩ := w744627 h0
    exact gen H (w042895.w647353 h2 h1).1 ((h3 Ω ξ w988070).trans hP)
  let s : Set Ω := ⋃ p : B × Fin 2, (fun α => φ ((f p.1 p.2).coeff α)) '' (f p.1 p.2).support
  obtain ⟨t, -, hm⟩ := exists_maximal_algebraicIndependent (R := w687479) ∅ s (Set.empty_subset _)
    algebraicIndependent_empty
  haveI : Fintype t :=
    ((Set.finite_iUnion fun p => (Finset.finite_toSet _).image _).subset hm.prop.2).fintype
  have w109547 : AlgebraicIndependent w687479 ((↑) : t → Ω) := hm.prop.1
  have w420966 : ∀ l : t, ∃ c, φ c = l := fun l => by
    obtain ⟨p, α, -, e⟩ := Set.mem_iUnion.1 (hm.prop.2 l.2)
    exact ⟨_, e⟩
  choose t' ht using w420966
  have halg : ∀ S, t ⊆ S → ∀ β i α, IsAlgebraic (adjoin w687479 S) (φ ((f β i).coeff α)) := fun S hS β i α => by
    by_cases h0 : α ∈ (f β i).support
    · have ha : φ ((f β i).coeff α) ∈ s := Set.mem_iUnion.2 ⟨(β, i), α, h0, rfl⟩
      generalize φ ((f β i).coeff α) = a at ha
      refine isAlgebraic_adjoin_iff.2 (IsAlgebraic.tower_top_of_subalgebra_le
        (Algebra.adjoin_mono ((Set.image_id t).trans_subset hS)) (by_contra fun hc => hc ?_))
      exact isAlgebraic_algebraMap (⟨a, Algebra.subset_adjoin ⟨a, hm.le_of_ge ⟨hm.prop.1.insert hc,
        Set.insert_subset ha hm.prop.2⟩ (Set.subset_insert _ _) (Set.mem_insert _ _), rfl⟩⟩ :
          Algebra.adjoin w687479 (id '' t))
    · rw [notMem_support_iff.1 h0, map_zero]; exact isAlgebraic_zero
  have hY := w109547.sumElim_of_tower (S := k) (Set.range_subset_iff.2 fun l => ⟨t' l, ht l⟩) ind
  obtain ⟨Y, w679729⟩ : ∃ Y, Y = Sum.elim (ξ ∘ Fin.succ) ((↑) : t → Ω) := ⟨_, rfl⟩
  rw [← w679729] at hY
  have w223984 : ∀ b : Fin 2, ξ b.succ = Y (.inl b) := fun _ => w679729 ▸ rfl
  have y2 : ∀ l : t, l.1 = Y (.inr l) := fun _ => w679729 ▸ rfl
  obtain ⟨W, w247127, w187560⟩ := exists_isTranscendenceBasis_superset (R := w687479) (s := Set.range Y) hY.to_subtype_range
  choose 𝒟 w438711 using fun q => w003452 w187560 fun w => if Y q = w then 1 else 0
  have dual : ∀ q q', 𝒟 q (Y q') = if q = q' then 1 else 0 := fun q q' =>
    (w438711 q ⟨_, w247127 ⟨q', rfl⟩⟩).trans (if_congr hY.injective.eq_iff rfl rfl)
  have w450000 : ∀ q (l : t), 𝒟 q l = if q = .inr l then 1 else 0 := fun q l => (congrArg _ (y2 l)).trans (dual _ _)
  have w456038 : ∀ a β i, 𝒟 (.inl a) (eval₂Hom φ ξ (f β i)) = eval₂Hom φ ξ (pderiv a.succ (f β i)) := fun a β i => by
    rw [w070305 _ φ ξ _ fun α => (Submodule.mem_bot _).1 (w088531 (𝒟 (.inl a)) t ⊤ (fun _ _ => mem_top) ⊥
      (fun l hl => (Submodule.mem_bot _).2 ((w450000 _ ⟨l, hl⟩).trans (if_neg Sum.inl_ne_inr))) mem_top
      (halg t le_rfl β i α)), Fin.sum_univ_succ, w988070, Derivation.map_one_eq_zero, mul_zero, zero_add]
    simp only [w223984, dual, Sum.inl.injEq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have w382967 : ∀ l, eval₂Hom φ ξ (C (t' l)) = l := fun l => (eval₂Hom_C _ _ _).trans (ht l)
  let u : B → Fin 2 ⊕ t → Ω := fun β q => eval₂Hom φ ξ (Sum.elim (f β) (fun l => C (t' l)) q)
  obtain ⟨N, ⟨e⟩⟩ : ∃ N, Nonempty (Fin N ≃ Fin 2 ⊕ t) := ⟨_, ⟨(Fintype.equivFin _).symm⟩⟩
  have e1 : ∀ β, w527511 (𝒟 ∘ e) (u β ∘ e) =
      eval₂Hom φ ξ (w707046 (f β)) / eval₂Hom φ ξ (f β 0 * f β 1 * C (∏ l, t' l)) := fun β => by
    refine (Matrix.det_submatrix_equiv_self e (Matrix.of fun a i => 𝒟 a (u β i) / u β i)).trans ?_
    rw [show (Matrix.of fun a i => 𝒟 a (u β i) / u β i) = Matrix.fromBlocks
        (Matrix.of fun a i => eval₂Hom φ ξ (pderiv (Fin.succ a) (f β i)) / eval₂Hom φ ξ (f β i)) 0
        (Matrix.of fun l i => 𝒟 (.inr l) (u β (.inl i)) / u β (.inl i)) (Matrix.diagonal fun l : t => l.1⁻¹) from by
      ext (a | l) (i | l')
      · exact congrArg (· / _) (w456038 a β i)
      · exact _root_.div_eq_zero_iff.2 (.inl ((congrArg _ (w382967 l')).trans ((w450000 _ l').trans (if_neg Sum.inl_ne_inr))))
      · rfl
      · show 𝒟 (.inr l) (eval₂Hom φ ξ (C (t' l'))) / eval₂Hom φ ξ (C (t' l')) =
          Matrix.diagonal (fun l : t => l.1⁻¹) l l'
        rw [w382967, w450000, Matrix.diagonal_apply]
        by_cases h : l = l' <;> simp [h],
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_diagonal, Matrix.det_fin_two, Finset.prod_inv_distrib]
    simp only [Matrix.of_apply, w707046, map_sub, map_mul, map_prod, w382967, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    ring
  have t0 : ∀ l, t' l ≠ 0 := fun l h => w109547.ne_zero l (by rw [← ht, h, map_zero])
  obtain ⟨G, -, h⟩ := w983438.w706473 hV (𝒟 ∘ e) (Y ∘ e) (fun a b => (dual _ _).trans (by simp)) (fun β => u β ∘ e)
    (fun β => e1 β ▸ div_ne_zero (gen _ (w513829 β)) (gen _ (((hf β 0).mul (hf β 1)).mul (w042895.w647353
      (isHomogeneous_C _ _) (C_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun l _ => t0 l))).1)))
    (fun β i => by
      rw [e.surjective.range_comp, Function.comp_apply]
      have m : ∀ q, Y q ∈ algebraicClosure (adjoin w687479 (Set.range Y)) Ω := fun q =>
        IntermediateField.algebraMap_mem _ (⟨Y q, subset_adjoin _ _ ⟨q, rfl⟩⟩ : adjoin w687479 (Set.range Y))
      refine mem_algebraicClosure_iff.1 ?_
      rcases e i with i | l
      · refine eval₂_mem (fun α _ => mem_algebraicClosure_iff.2 (halg (Set.range Y)
          (fun l hl => ⟨_, (y2 ⟨l, hl⟩).symm⟩) β i α))
          (Fin.cases (w988070 ▸ one_mem _) fun b => w223984 b ▸ m _)
      · rw [show u β (.inr l) = Y (.inr l) from (w382967 l).trans (y2 l)]
        exact m _) ε hε
  refine ⟨t, inferInstance, t', G, N, e, t0, fun σ z hz => ?_⟩
  obtain ⟨⟨d, hd⟩, -, h4, -⟩ := σ.w429451 (fun g : G => z.val g) fun g => (hz g g.2).2
  obtain ⟨c, c1, c2⟩ := h σ z (fun i => v896959.gen fun g : G => σ.rep (z.val g) i) (fun C => by
      have := σ.v277031 (C := C * (d : ℝ) ^ (C + 1)) (q := C * (d : ℝ) ^ (C + 1))
        (f := fun i => C * (Module.finrank ℚ (v896959.gen fun g : G => σ.rep (z.val g) i).F : ℝ) ^ (C + 1) *
          (1 + Real.log |(NumberField.discr (v896959.gen fun g : G => σ.rep (z.val g) i).F : ℝ)|))
        (g := fun i => Real.log |(NumberField.discr (v896959.gen fun g : G => σ.rep (z.val g) i).F : ℝ)|) zero_le_one
        (by positivity) (hd.mono fun i h => le_of_eq (by rw [h]; ring))
      rwa [h4, mul_zero, ofReal_one, one_mul, nonpos_iff_eq_zero] at this) (fun g hg => (hz g hg).1)
    (.of_forall fun i g hg => v896959.w551681 (fun g : G => σ.rep (z.val g) i) ⟨g, hg⟩)
  simp only [e1] at c1
  refine ⟨c, c1, c2.trans (mul_le_mul' le_rfl ?_)⟩
  have := σ.w159508 (fun o => z.val (w972091 (Y ∘ e) (fun β => u β ∘ e) o)) (fun o : Fin 3 ⊕ t ⊕ B × Fin 2 =>
    z.val (eval₂Hom φ ξ (Sum.elim X (Sum.elim (fun l => C (t' l)) fun p => f p.1 p.2) o)))
    (fun h => one_ne_zero (((dif_pos z.A.one_mem).trans z.φ.map_one).symm.trans (congrFun h none))) 1 1 one_ne_zero
    fun O _ => by
      rw [map_one, one_mul, pow_one, pow_one]
      refine Finset.sup_le fun o _ => ?_
      obtain ⟨o', e'⟩ : ∃ o' : Fin 3 ⊕ t ⊕ B × Fin 2, w972091 (Y ∘ e) (fun β => u β ∘ e) o =
          eval₂Hom φ ξ (Sum.elim X (Sum.elim (fun l => C (t' l)) fun p => f p.1 p.2) o') := by
        rcases o with _ | b | p
        · exact ⟨.inl 0, ((eval₂Hom_X' _ _ _).trans w988070).symm⟩
        · show ∃ _, Y (e b) = _
          rcases e b with i | l
          exacts [⟨.inl i.succ, ((eval₂Hom_X' _ _ _).trans (w223984 i)).symm⟩, ⟨.inr (.inl l), ((w382967 l).trans (y2 l)).symm⟩]
        · show ∃ _, u p.1 (e p.2) = _
          rcases e p.2 with i | l
          exacts [⟨.inr (.inr (p.1, i)), rfl⟩, ⟨.inr (.inl l), rfl⟩]
      beta_reduce
      rw [e']
      exact Finset.le_sup (f := fun o => O.valuation (z.val (eval₂Hom φ ξ
        (Sum.elim X (Sum.elim (fun l => C (t' l)) fun p : B × Fin 2 => f p.1 p.2) o)))) (Finset.mem_univ o')
  rwa [Nat.cast_one, one_mul, one_mul] at this

end
end w901613.w091329
