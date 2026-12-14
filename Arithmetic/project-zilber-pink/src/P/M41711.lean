import P.M21856
import P.M61932
set_option autoImplicit false
noncomputable section
namespace w228282.w642562.w231710
open Matrix Complex w810138 Filter Topology
open Real (posLog)
open MvPolynomial (aeval)
variable {F G : Type} [Field F] [Field G] [Algebra F G] [CharZero F]

theorem w066388 {σ : Type} {T : σ → G} (hT : IsTranscendenceBasis F T) (w : σ → G) :
    ∃ δ : Derivation F G G, ∀ i, δ (T i) = w i := by
  let g : TrivSqZeroExt G G →+* G := (TrivSqZeroExt.fstHom G G G).toRingHom
  let f₀ : MvPolynomial σ F →+* TrivSqZeroExt G G :=
    MvPolynomial.eval₂Hom ((TrivSqZeroExt.inlHom G G).comp (algebraMap F G)) fun i => ⟨T i, w i⟩
  have hX : ∀ i, f₀ (MvPolynomial.X i) = ⟨T i, w i⟩ := fun i => MvPolynomial.eval₂Hom_X' _ _ i
  have hC : ∀ q, f₀ (MvPolynomial.C q) = TrivSqZeroExt.inl (algebraMap F G q) := fun q => MvPolynomial.eval₂Hom_C _ _ q
  have h0 : ∀ r, g (f₀ r) = aeval T r := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C q => rw [MvPolynomial.aeval_C, hC]; rfl
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | mul_X a i ha => rw [map_mul, map_mul, map_mul, ha, hX, MvPolynomial.aeval_X]; rfl
  have hu : ∀ y : nonZeroDivisors (MvPolynomial σ F), IsUnit (f₀ y) := fun y =>
    TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (Ne.isUnit fun h => nonZeroDivisors.coe_ne_zero y
      (algebraicIndependent_iff_injective_aeval.1 hT.1 (by rw [← h0, map_zero]; exact h)))
  let K := FractionRing (MvPolynomial σ F)
  haveI : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective (MvPolynomial σ F) K)
  have hf : ∀ r, (IsLocalization.lift hu : K →+* _) (algebraMap _ K r) = f₀ r := IsLocalization.lift_eq hu
  obtain ⟨s, h1, h2⟩ := w250134.w632775.w316758 K G _ (IsLocalization.lift hu) g (fun a => ⟨⟨a, 0⟩, rfl⟩)
    ⟨2, by
      rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
      intro a ha b hb
      have ha' : a.fst = 0 := ha
      have hb' : b.fst = 0 := hb
      exact TrivSqZeroExt.ext (by simp [ha']) (by simp [ha', hb'])⟩
    fun a => by
      obtain ⟨p, hp, h⟩ := hT.isAlgebraic.isAlgebraic a
      have hi : Function.Injective ((algebraMap (MvPolynomial σ F) K).comp
          hT.1.aevalEquiv.symm.toRingEquiv.toRingHom) := fun _ _ e =>
        hT.1.aevalEquiv.symm.injective (IsFractionRing.injective (MvPolynomial σ F) K e)
      refine ⟨_, (Polynomial.map_ne_zero_iff hi).2 hp, ?_⟩
      rw [Polynomial.eval₂_map, ← h, Polynomial.aeval_def]
      congr 1
      refine RingHom.ext fun x => ?_
      exact ((congrArg g (hf _)).trans (h0 _)).trans
        ((hT.1.algebraMap_aevalEquiv _).symm.trans (congrArg _ (hT.1.aevalEquiv.apply_symm_apply x)))
  have w860464 : ∀ a, (s a).fst = a := h1
  have hm : ∀ a b, (s (a * b)).snd = a * (s b).snd + b * (s a).snd := fun a b => by
    rw [map_mul, TrivSqZeroExt.snd_mul, w860464, w860464, mul_comm b]
    rfl
  have hc : ∀ q, (s (algebraMap F G q)).snd = 0 := fun q => by
    have := h2 (algebraMap _ K (MvPolynomial.C q : MvPolynomial σ F))
    rw [hf, h0, MvPolynomial.aeval_C, hC] at this
    exact congrArg TrivSqZeroExt.snd this
  refine ⟨Derivation.mk' ⟨⟨fun a => (s a).snd, fun a b => by simp⟩, fun q a => ?_⟩ hm, fun i => ?_⟩
  · change (s (q • a)).snd = q • (s a).snd
    rw [Algebra.smul_def, Algebra.smul_def, hm, hc, mul_zero, add_zero]
  · have := h2 (algebraMap _ K (MvPolynomial.X i : MvPolynomial σ F))
    rw [hf, h0, MvPolynomial.aeval_X, hX] at this
    exact congrArg TrivSqZeroExt.snd this

def w227138 (K : IntermediateField F G) (δ : Derivation F G G) : IntermediateField F G where
  carrier := {x | x ∈ K ∧ δ x ∈ K}
  mul_mem' a b := ⟨mul_mem a.1 b.1, by rw [δ.leibniz]; exact add_mem (mul_mem a.1 b.2) (mul_mem b.1 a.2)⟩
  add_mem' a b := ⟨add_mem a.1 b.1, by rw [map_add]; exact add_mem a.2 b.2⟩
  algebraMap_mem' q := ⟨K.algebraMap_mem q, by rw [δ.map_algebraMap]; exact zero_mem _⟩
  inv_mem' x a := ⟨inv_mem a.1, by rw [δ.leibniz_inv]; exact mul_mem (neg_mem (pow_mem (inv_mem a.1) 2)) a.2⟩

theorem v853596 (K : IntermediateField F G) (δ : Derivation F G G) {x : G} (hx : x ∈ K) (h : IsAlgebraic (w227138 K δ) x) :
    δ x ∈ K := by
  haveI : CharZero (w227138 K δ) := charZero_of_injective_algebraMap (algebraMap F _).injective
  have a1 : ∀ p : Polynomial (w227138 K δ), Polynomial.aeval x p ∈ K ∧
      δ (Polynomial.aeval x p) - Polynomial.aeval x p.derivative * δ x ∈ K := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add]
      refine ⟨add_mem hp.1 hq.1, ?_⟩
      convert add_mem hp.2 hq.2 using 1
      ring
    | monomial n a =>
      rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial, δ.leibniz, δ.leibniz_pow]
      refine ⟨mul_mem a.2.1 (pow_mem hx n), ?_⟩
      convert mul_mem (pow_mem hx n) a.2.2 using 1
      simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast, IntermediateField.algebraMap_apply]
      ring
  have a2 := (a1 (minpoly (w227138 K δ) x)).2
  have a3 := (minpoly.irreducible h.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval _ x)
  rw [minpoly.aeval, map_zero, zero_sub, neg_mem_iff] at a2
  have := mul_mem (inv_mem (a1 (minpoly (w227138 K δ) x).derivative).1) a2
  rwa [inv_mul_cancel_left₀ a3] at this

theorem v072991 {ν : Type} [Finite ν] (ξ : ν → G) : ∃ (ρ : ℕ) (I : Fin ρ → ν) (δ : Fin ρ → Derivation F G G),
    Algebra.trdeg F (IntermediateField.adjoin F (Set.range ξ)) = ρ ∧ (∀ i j, δ i (ξ (I j)) = if j = i then 1 else 0) ∧
    (∀ i, ∀ x ∈ IntermediateField.adjoin F (Set.range ξ), δ i x ∈ IntermediateField.adjoin F (Set.range ξ)) ∧
    (ρ = 0 → ∀ j, IsAlgebraic F (ξ j)) := by
  classical
  have hm : ∀ j, ξ j ∈ IntermediateField.adjoin F (Set.range ξ) := fun j => IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
  have top : IntermediateField.adjoin F (Set.range fun j => (⟨ξ j, hm j⟩ : IntermediateField.adjoin F (Set.range ξ))) = ⊤ :=
    IntermediateField.lift_injective _ (by
      rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
      rfl)
  generalize IntermediateField.adjoin F (Set.range ξ) = K at hm top ⊢
  haveI : Algebra.IsAlgebraic (Algebra.adjoin F (Set.range fun j => (⟨ξ j, hm j⟩ : K))) K :=
    IntermediateField.isAlgebraic_adjoin_iff_top.1 ⟨fun x => isAlgebraic_algebraMap
      (⟨x, top.ge trivial⟩ : IntermediateField.adjoin F (Set.range fun j => (⟨ξ j, hm j⟩ : K)))⟩
  obtain ⟨t, t1, t2⟩ := exists_isTranscendenceBasis_subset (R := F) (Set.range fun j => (⟨ξ j, hm j⟩ : K))
  haveI : Finite t := (Set.finite_range _).subset t1
  obtain ⟨ρ, ⟨e⟩⟩ := Finite.exists_equiv_fin t
  choose I hI using fun j : Fin ρ => t1 (e.symm j).2
  have b : IsTranscendenceBasis F fun j => (⟨ξ (I j), hm _⟩ : K) := by
    rw [funext hI]
    exact (isTranscendenceBasis_equiv e.symm).2 t2
  have b' : AlgebraicIndependent F fun j => ξ (I j) := b.1.map' (f := K.val) Subtype.val_injective
  obtain ⟨u, u1, w780697⟩ := exists_isTranscendenceBasis_superset (R := F) (s := Set.range fun j => ξ (I j)) b'.to_subtype_range
  choose δ hδ using fun i => w066388 w780697 fun z => if z.1 = ξ (I i) then 1 else 0
  have d : ∀ i j, δ i (ξ (I j)) = if j = i then 1 else 0 := fun i j =>
    (hδ i ⟨_, u1 ⟨j, rfl⟩⟩).trans (if_congr b'.injective.eq_iff rfl rfl)
  have tr : Algebra.trdeg F K = ρ := by rw [← b.cardinalMk_eq_trdeg, Cardinal.mk_fin]
  refine ⟨ρ, I, δ, tr, d, fun i x hx => v853596 K _ hx ?_, fun h j => ?_⟩
  · have le : Algebra.adjoin F (Set.range fun j => (⟨ξ (I j), hm _⟩ : K)) ≤ (w227138 K (δ i)).toSubalgebra.comap K.val :=
      Algebra.adjoin_le (by
        rintro _ ⟨j, rfl⟩
        refine ⟨hm _, ?_⟩
        change δ i (ξ (I j)) ∈ K
        rw [d]
        split_ifs
        exacts [one_mem _, zero_mem _])
    exact (b.isAlgebraic.isAlgebraic ⟨x, hx⟩).ringHom_of_comp_eq
      (((algebraMap K G).comp (Algebra.adjoin F (Set.range fun j => (⟨ξ (I j), hm _⟩ : K))).val.toRingHom).codRestrict (w227138 K (δ i)) fun y => le y.2) (algebraMap K G)
      (fun y z e => Subtype.ext (Subtype.ext (congrArg Subtype.val e :))) rfl
  · rw [h, Nat.cast_zero, trdeg_eq_zero_iff] at tr
    exact (tr.isAlgebraic ⟨ξ j, hm j⟩).algHom K.val

omit [CharZero F] in
theorem w333840 (K : IntermediateField F G) {J ι : Type} [Fintype ι] (N : J → ι → G) (hN : ∀ j i, N j i ∈ K)
    (h0 : ∀ x, (∀ j, N j ⬝ᵥ x = 0) → x = 0) (x : ι → G) (hx : ∀ j, N j ⬝ᵥ x ∈ K) (i : ι) : x i ∈ K := by
  by_contra hn
  obtain ⟨φ, p1, p2⟩ := (LinearMap.range (Algebra.linearMap K G)).exists_dual_map_eq_bot_of_notMem (x := x i)
    (by rintro ⟨y, e⟩; exact hn (e ▸ y.2)) inferInstance
  refine p1 (Subtype.ext (congrFun (h0 (fun i => (φ (x i) : G)) fun j => ?_) i))
  have a1 : φ (N j ⬝ᵥ x) = 0 := (Submodule.mem_bot K).1 (p2 ▸ Submodule.mem_map_of_mem ⟨⟨_, hx j⟩, rfl⟩)
  have a2 : N j ⬝ᵥ x = ∑ i, (⟨N j i, hN j i⟩ : K) • x i := rfl
  rw [a2, map_sum] at a1
  have := congrArg K.val a1
  rw [map_sum, map_zero] at this
  exact (Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl).trans this

omit [CharZero F] in
theorem w264436 {ι : Type} [Fintype ι] (x : ι → G) (δ : ι → Derivation F G G) (a : G) :
    (∑ i, x i • δ i) a = (fun i => δ i a) ⬝ᵥ x := by
  have := map_sum (Derivation.coeFnAddMonoidHom (R := F) (A := G) (M := G)) (fun i => x i • δ i) Finset.univ
  refine (congrFun this a).trans ?_
  rw [Finset.sum_apply, dotProduct_comm]
  rfl

omit [CharZero F] in
theorem w628129 {ι : Type} (δ : Derivation F G G) (s : Finset ι) (x : ι → G) (e : ι → ℤ) (h : ∀ i, x i ≠ 0) {l : G}
    (hl : l ≠ 0) : (l * ∏ i ∈ s, x i ^ e i)⁻¹ * δ (l * ∏ i ∈ s, x i ^ e i) = l⁻¹ * δ l + ∑ i ∈ s, e i * ((x i)⁻¹ * δ (x i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have p : l * ∏ i ∈ s, x i ^ e i ≠ 0 := mul_ne_zero hl (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (h i))
    rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_left_comm, add_left_comm, ← ih, δ.leibniz (x a ^ e a),
      δ.leibniz_zpow, zpow_sub_one₀ (h a)]
    have q := zpow_ne_zero (e a) (h a)
    generalize l * ∏ i ∈ s, x i ^ e i = y at p
    simp only [smul_eq_mul, zsmul_eq_mul]
    field_simp
    ring

omit [CharZero F] in
theorem v407508 {ι : Type} [Algebra ℚ G] (δ : Derivation F G G) (x : ι → G) (h : ∀ i, δ (x i) = 0)
    (hq : ∀ q, δ (algebraMap ℚ G q) = 0) (P : MvPolynomial ι ℚ) : δ (aeval x P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, hq]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p i hp => rw [map_mul, MvPolynomial.aeval_X, δ.leibniz, hp, h, smul_zero, smul_zero, add_zero]

theorem w291956 {ρ a : ℕ} (ha : a ≤ ρ) (W : Submodule G (Fin ρ → G)) (hW : Module.finrank G W = a)
    (r r' : Fin ρ → Fin ρ → G) (h1 : ∀ j : Fin ρ, (j : ℕ) < a → r j ∈ W ∧ r' j = r j) (h2 : ∀ j, r' j - r j ∈ W)
    (h0 : (Matrix.of r).det ≠ 0) : (Matrix.of r').det = (Matrix.of r).det := by
  classical
  have li : LinearIndependent G fun j : Fin a => r (Fin.castLE ha j) :=
    (Matrix.linearIndependent_rows_of_det_ne_zero h0).comp _ (Fin.castLE_injective ha)
  have sp : Submodule.span G (Set.range fun j : Fin a => r (Fin.castLE ha j)) = W :=
    Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact (h1 _ j.2).1))
      (by rw [finrank_span_eq_card li, hW, Fintype.card_fin])
  choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun G).1 (sp.ge (h2 j))
  let N : Matrix (Fin ρ) (Fin ρ) G := Matrix.of fun j =>
    if (j : ℕ) < a then 0 else ∑ i, c j i • Pi.single (Fin.castLE ha i) 1
  have e : Matrix.of r' = (1 + N) * Matrix.of r := by
    rw [Matrix.add_mul, Matrix.one_mul]
    refine Matrix.ext fun j => congrFun (?_ : r' j = r j + N j ᵥ* Matrix.of r)
    by_cases hj : (j : ℕ) < a
    · rw [show N j = 0 from if_pos hj, Matrix.zero_vecMul, add_zero, (h1 j hj).2]
    · rw [show N j = _ from if_neg hj, Matrix.sum_vecMul, ← sub_eq_iff_eq_add', ← hc]
      exact Finset.sum_congr rfl fun i _ => by rw [Matrix.smul_vecMul, Matrix.single_one_vecMul]; rfl
  have z : ∀ i j : Fin ρ, i ≤ j → N i j = 0 := fun i j hij => by
    by_cases hi : (i : ℕ) < a
    · exact congrFun (if_pos hi) j
    · refine (congrFun (if_neg hi) j).trans ?_
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [Pi.smul_apply, Pi.single_eq_of_ne, smul_zero]
      rintro rfl
      exact hi (lt_of_le_of_lt hij l.2)
  rw [e, Matrix.det_mul, Matrix.det_of_lowerTriangular (1 + N) fun i j hij => by
    rw [Matrix.add_apply, z i j (le_of_lt hij), Matrix.one_apply_ne (ne_of_lt (show i < j from hij)), add_zero]]
  simp [z]

end w228282.w642562.w231710
