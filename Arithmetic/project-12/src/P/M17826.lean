import P.M03032

noncomputable section

namespace w439130.w559789.w451509

open w439130.w469703 w439130.w057554
open Classical MvPolynomial IntermediateField NumberField Height Module

namespace v738330

theorem w867746 (K L : Type) [Field K] [IsAlgClosed K] [Field L] [Algebra K L] (x : L)
    (hx : IsAlgebraic K x) : ∃ c : K, algebraMap K L c = x := by
  have hi : IsIntegral K x := hx.isIntegral
  have hd : (minpoly K x).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hi)
  have hn : (minpoly K x).natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some hd
  obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.mp hn
  exact ⟨c, hc⟩

theorem w058934 (K F L : Type) [Field K] [IsAlgClosed K] [Field F] [Field L] [Algebra K F]
    [Algebra F L] [Algebra K L] [IsScalarTower K F L] [FiniteDimensional F L] (hF : w030724 K F) :
    w030724 K L := by
  refine ⟨?_, fun x hx => w867746 K L x hx⟩
  obtain ⟨⟨t, w592256, hfin⟩, -⟩ := hF
  set φ : F →ₐ[K] L := IsScalarTower.toAlgHom K F L with hφ
  have hinj : Function.Injective (algebraMap F L) := (algebraMap F L).injective
  refine ⟨algebraMap F L t, (transcendental_algebraMap_iff hinj).mpr w592256, ?_⟩
  have w428092 : IntermediateField.map φ K⟮t⟯ = K⟮algebraMap F L t⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  have hmem : ∀ y : K⟮t⟯, φ (y : F) ∈ K⟮algebraMap F L t⟯ := by
    intro y
    rw [← w428092]
    exact (IntermediateField.mem_map _).mpr ⟨y, y.2, rfl⟩
  let e : K⟮t⟯ →+* K⟮algebraMap F L t⟯ :=
    { toFun := fun y => ⟨φ (y : F), hmem y⟩
      map_one' := by ext; simp
      map_mul' := fun y z => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun y z => by ext; simp }
  let _ : Algebra K⟮t⟯ K⟮algebraMap F L t⟯ := e.toAlgebra
  have _ : IsScalarTower K⟮t⟯ K⟮algebraMap F L t⟯ L :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _ : Module.Finite K⟮t⟯ L := Module.Finite.trans F L
  exact Module.Finite.of_restrictScalars_finite K⟮t⟯ K⟮algebraMap F L t⟯ L

theorem w527079 (K F : Type) [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (hF : w030724 K F)
    (w : Fin 4 → F) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra F L) (_ : Algebra K L) (_ : IsScalarTower K F L) (a : Fin 4 → L),
      FiniteDimensional F L ∧ Algebra.adjoin F (Set.range a) = ⊤ ∧ (∀ i, a i ^ 8 = algebraMap F L (w i)) ∧
        w030724 K L := by
  classical
  have hr : ∀ i, ∃ z : AlgebraicClosure F, z ^ 8 = algebraMap F (AlgebraicClosure F) (w i) :=
    fun i => IsAlgClosed.exists_pow_nat_eq _ (by norm_num)
  choose r hr using hr
  let E : IntermediateField F (AlgebraicClosure F) := IntermediateField.adjoin F (Set.range r)
  have hint : ∀ x ∈ Set.range r, IsIntegral F x := fun x _ => Algebra.IsIntegral.isIntegral x
  have : FiniteDimensional F E := IntermediateField.finiteDimensional_adjoin hint
  let a : Fin 4 → E := fun i => ⟨r i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, a, inferInstance, ?_,
    fun i => Subtype.ext (hr i), w058934 K F E hF⟩
  apply Subalgebra.map_injective (f := E.val) Subtype.val_injective
  rw [AlgHom.map_adjoin, ← Set.range_comp, Algebra.map_top, IntermediateField.range_val]
  have hra : (E.val ∘ a) = r := rfl
  rw [hra]
  exact (IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
    (fun x hx => (hint x hx).isAlgebraic)).symm

theorem w188017 {K F : Type} [Field K] [Field F] [Algebra K F] {v : Valuation F Γ}
    (w573381 : w877358 K v) (c : K) (hc : c ≠ 0) : v (algebraMap K F c) = 1 := by
  have h0 : v (algebraMap K F c) ≠ 0 := by
    rw [Ne, Valuation.zero_iff, map_eq_zero_iff _ (algebraMap K F).injective]
    exact hc
  obtain ⟨x, hx⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hl := w573381.1 (algebraMap K F c)
  have ho := w573381.2 c
  rw [← hx] at hl ho ⊢
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_inj]
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  ext
  · simpa using hl
  · simpa using ho

theorem w978289 {F : Type} [Field F] {v : Valuation F Γ} (ht : ∃ t, w875373 (v t) ≠ 0) :
    ∃ s : F, s ≠ 0 ∧ v s < 1 := by
  obtain ⟨t, ht⟩ := ht
  have w846707 : t ≠ 0 := by
    rintro rfl
    simp [w875373] at ht
  have h1 : v t ≠ 1 := by
    intro h
    rw [h] at ht
    simp [w875373] at ht
    exact ht rfl
  rcases lt_or_gt_of_ne h1 with h | h
  · exact ⟨t, w846707, h⟩
  · refine ⟨t⁻¹, inv_ne_zero w846707, ?_⟩
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ h

theorem w178237 {K F : Type} [Field K] [Field F] [Algebra K F] (hF : w030724 K F) :
    Algebra.trdeg K F = 1 := by
  obtain ⟨⟨t0, w592256, hfin⟩, -⟩ := hF
  have hind : AlgebraicIndependent K (fun _ : Unit => t0) :=
    algebraicIndependent_unique_type_iff.mpr w592256
  have halg : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range fun _ : Unit => t0)) F := by
    rw [Set.range_const, ← IntermediateField.isAlgebraic_adjoin_iff_top]
    exact Algebra.IsAlgebraic.of_finite _ _
  have hb := hind.isTranscendenceBasis_iff_isAlgebraic.mpr halg
  have := hb.cardinalMk_eq_trdeg
  simpa using this.symm

theorem w717312 {K F : Type} [Field K] [Field F] [Algebra K F] {v : Valuation F Γ}
    (w573381 : w877358 K v) (g : F) (hg : v g ≤ 1) (x : F)
    (hx : x ∈ Algebra.adjoin K (Set.range fun _ : Unit => g)) : v x ≤ 1 := by
  induction hx using Algebra.adjoin_induction with
  | mem x h =>
    obtain ⟨_, rfl⟩ := h
    exact hg
  | algebraMap c =>
    by_cases hc : c = 0
    · simp [hc]
    · exact (w188017 w573381 c hc).le
  | add x y _ _ hx hy => exact (v.map_add x y).trans (max_le hx hy)
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact mul_le_one' hx hy

theorem w011308 {K F : Type} [Field K] [Field F] [Algebra K F] {v : Valuation F Γ}
    (w573381 : w877358 K v) (g : F) (hg : v g ≤ 1) (s : F) (hs : v s ≤ 1)
    (r : Polynomial (Algebra.adjoin K (Set.range fun _ : Unit => g))) :
    v (Polynomial.aeval s r) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  apply v.map_sum_le
  intro i _
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (w717312 w573381 g hg _ (r.coeff i).2) (pow_le_one' hs i)

theorem w633930 (K F : Type) [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (hF : w030724 K F)
    (v : Valuation F Γ) (w573381 : w877358 K v) (ht : ∃ t, w875373 (v t) ≠ 0) (g : F) (hg : v g ≤ 1) :
    ∃ c : K, v (g - algebraMap K F c) < 1 := by
  classical
  by_cases hgt : Transcendental K g
  swap
  · obtain ⟨c, hc⟩ := hF.2 g (not_not.mp hgt)
    exact ⟨c, by simp [hc]⟩
  obtain ⟨s, hs0, hs⟩ := w978289 ht
  have hind : AlgebraicIndependent K (fun _ : Unit => g) :=
    algebraicIndependent_unique_type_iff.mpr hgt
  have hb : IsTranscendenceBasis K (fun _ : Unit => g) :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [w178237 hF]; simp)
  have := hb.isAlgebraic
  obtain ⟨p, hp, hps⟩ :=
    Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin K (Set.range fun _ : Unit => g)) s
  obtain ⟨q, hpq, hq⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  simp only [map_zero, sub_zero] at hpq hq
  rw [Polynomial.X_dvd_iff] at hq
  have hqs : Polynomial.aeval s q = 0 := by
    rw [hpq, map_mul, map_pow, Polynomial.aeval_X] at hps
    exact (mul_eq_zero.mp hps).resolve_left (pow_ne_zero _ hs0)
  have hsplit := Polynomial.divX_mul_X_add q
  have hc0 : ((q.coeff 0 : Algebra.adjoin K (Set.range fun _ : Unit => g)) : F) =
      -(Polynomial.aeval s q.divX * s) := by
    have := congrArg (Polynomial.aeval s) hsplit
    rw [hqs, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at this
    rw [eq_neg_iff_add_eq_zero, add_comm]
    simpa using this
  have w961853 : v ((q.coeff 0 : Algebra.adjoin K (Set.range fun _ : Unit => g)) : F) < 1 := by
    rw [hc0, Valuation.map_neg, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (w011308 w573381 g hg s hs.le _)) hs
  have hmem : ((q.coeff 0 : Algebra.adjoin K (Set.range fun _ : Unit => g)) : F) ∈
      Algebra.adjoin K {g} := by simpa [Set.range_const] using (q.coeff 0).2
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨R, hR⟩ := hmem
  have hR' : Polynomial.aeval g R =
      ((q.coeff 0 : Algebra.adjoin K (Set.range fun _ : Unit => g)) : F) := hR
  have w217862 := (IsAlgClosed.splits R).eq_prod_roots
  have w107972 := congrArg (fun P => v (Polynomial.aeval g P)) w217862
  rw [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map, map_mul,
    map_multiset_prod, Multiset.map_map] at w107972
  by_contra hno
  simp only [not_exists, not_lt] at hno
  have hlc : R.leadingCoeff ≠ 0 := by
    intro h0
    rw [Polynomial.leadingCoeff_eq_zero] at h0
    rw [h0, map_zero] at hR'
    apply hq
    ext
    simpa using hR'.symm
  have w112245 : 1 ≤ v (Polynomial.aeval g R) := by
    rw [w107972, w188017 w573381 _ hlc, one_mul]
    apply Multiset.one_le_prod_map
    intro a _
    simpa using hno a
  rw [hR'] at w112245
  exact absurd w961853 (not_lt.mpr w112245)

def w007147 (a : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem w503623 : w007147 0 = 1 := by
  rfl

theorem w769563 (a b : ℤ) : w007147 a * w007147 b = w007147 (a + b) := by
  unfold w007147
  rw [← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  rw [← toLex_add, Prod.mk_add_mk, add_zero]

theorem w861879 (a b : ℤ) : w007147 a ≤ w007147 b ↔ a ≤ b := by
  unfold w007147
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp

theorem w705203 (a : ℤ) : w875373 (w007147 a) = -a := by
  unfold w875373 w007147
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  simp

theorem w178042 (a : ℤ) : w553964 (w007147 a) = 0 := by
  unfold w553964 w007147
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  simp

theorem w615218 {F : Type} [Field F] (v : Valuation F Γ) (w573381 : ∀ g, w553964 (v g) = 0) (g : F)
    (hg : g ≠ 0) : v g = w007147 (-w875373 (v g)) := by
  obtain ⟨x, hx⟩ := WithZero.ne_zero_iff_exists.mp ((Valuation.ne_zero_iff v).mpr hg)
  have h1 := w573381 g
  rw [← hx] at h1 ⊢
  obtain ⟨r, m, rfl⟩ : ∃ (r : ℝ) (m : ℤ), x = Multiplicative.ofAdd (toLex (r, m)) :=
    ⟨(ofLex (Multiplicative.toAdd x)).1, (ofLex (Multiplicative.toAdd x)).2, by simp⟩
  unfold w553964 at h1
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe] at h1
  simp only [toAdd_ofAdd, ofLex_toLex] at h1
  subst h1
  unfold w875373
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  simp [w007147]

theorem w119927 {F : Type} [Field F] (v : Valuation F Γ) (w573381 : ∀ g, w553964 (v g) = 0)
    (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) : w875373 (v (g * h)) = w875373 (v g) + w875373 (v h) := by
  rw [map_mul]
  conv_lhs => rw [w615218 v w573381 g hg, w615218 v w573381 h hh]
  rw [w769563, w705203]
  ring

theorem w681402 {F : Type} [Field F] (v : Valuation F Γ) : w875373 (v 1) = 0 := by
  rw [map_one, ← w503623, w705203, neg_zero]

theorem w193560 : w875373 (0 : Γ) = 0 := by
  unfold w875373
  rw [dif_pos rfl]

def w230598 {F : Type} [Field F] (v : Valuation F Γ) (n : ℤ) (w573381 : ∀ g, w553964 (v g) = 0)
    (hn : 0 < n) (hd : ∀ g, n ∣ w875373 (v g)) : Valuation F Γ where
  toFun g := if g = 0 then 0 else w007147 (-(w875373 (v g) / n))
  map_zero' := if_pos rfl
  map_one' := by
    rw [if_neg one_ne_zero, w681402, Int.zero_ediv, neg_zero, w503623]
  map_mul' g h := by
    by_cases hg : g = 0
    · simp [hg]
    by_cases hh : h = 0
    · simp [hh]
    rw [if_neg hg, if_neg hh, if_neg (mul_ne_zero hg hh), w769563,
      w119927 v w573381 g h hg hh, Int.add_ediv_of_dvd_left (hd g), neg_add]
  map_add_le_max' g h := by
    by_cases hgh : g + h = 0
    · rw [if_pos hgh]
      exact zero_le'
    by_cases hg : g = 0
    · simp [hg]
    by_cases hh : h = 0
    · simp [hh]
    rw [if_neg hgh, if_neg hg, if_neg hh]
    rcases le_max_iff.mp (v.map_add g h) with h1 | h1
    · apply le_max_of_le_left
      rw [w615218 v w573381 (g + h) hgh] at h1
      rw [w615218 v w573381 g hg, w861879] at h1
      rw [w861879, neg_le_neg_iff]
      exact Int.ediv_le_ediv hn (by omega)
    · apply le_max_of_le_right
      rw [w615218 v w573381 (g + h) hgh] at h1
      rw [w615218 v w573381 h hh, w861879] at h1
      rw [w861879, neg_le_neg_iff]
      exact Int.ediv_le_ediv hn (by omega)

theorem w039422 {F : Type} [Field F] (v : Valuation F Γ) (n : ℤ)
    (w573381 : ∀ g, w553964 (v g) = 0) (hn : 0 < n) (hd : ∀ g, n ∣ w875373 (v g)) (g : F) :
    w230598 v n w573381 hn hd g = if g = 0 then 0 else w007147 (-(w875373 (v g) / n)) := rfl

theorem w467105 (K F : Type) [Field K] [Field F] [Algebra K F] (v : Valuation F Γ) (w573381 : w877358 K v)
    (ht : ∃ t, w875373 (v t) ≠ 0) :
    ∃ v' : Valuation F Γ, w877358 K v' ∧ (∃ t, w875373 (v' t) = 1) ∧ ∀ g, v' g ≤ 1 ↔ v g ≤ 1 := by
  obtain ⟨t, ht⟩ := ht
  have hv1 := w573381.1
  let H : AddSubgroup ℤ :=
    { carrier := {m | ∃ g : F, g ≠ 0 ∧ w875373 (v g) = m}
      zero_mem' := ⟨1, one_ne_zero, w681402 v⟩
      add_mem' := by
        rintro _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
        exact ⟨g * h, mul_ne_zero hg hh, w119927 v hv1 g h hg hh⟩
      neg_mem' := by
        rintro _ ⟨g, hg, rfl⟩
        refine ⟨g⁻¹, inv_ne_zero hg, ?_⟩
        have := w119927 v hv1 g g⁻¹ hg (inv_ne_zero hg)
        rw [mul_inv_cancel₀ hg, w681402 v] at this
        omega }
  obtain ⟨a, ha⟩ := Int.subgroup_cyclic H
  have hmem : ∀ m, m ∈ H ↔ a ∣ m := fun m => by
    rw [ha, AddSubgroup.mem_closure_singleton]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k, by rw [smul_eq_mul, mul_comm]⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, by rw [smul_eq_mul, mul_comm]⟩
  have w846707 : t ≠ 0 := by
    rintro rfl
    apply ht
    rw [map_zero, w193560]
  have w175679 : w875373 (v t) ∈ H := ⟨t, w846707, rfl⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ht (zero_dvd_iff.mp ((hmem _).mp w175679))
  have hn : 0 < |a| := abs_pos.mpr ha0
  have hd : ∀ g, |a| ∣ w875373 (v g) := by
    intro g
    by_cases hg : g = 0
    · rw [hg, map_zero, w193560]
      exact dvd_zero _
    · exact (abs_dvd _ _).mpr ((hmem _).mp ⟨g, hg, rfl⟩)
  have w274705 : |a| ∈ H := by
    rcases abs_choice a with h | h <;> rw [h]
    · exact (hmem _).mpr dvd_rfl
    · exact (hmem _).mpr (dvd_neg.mpr dvd_rfl)
  obtain ⟨w586492, hg0, w229887⟩ := w274705
  refine ⟨w230598 v |a| hv1 hn hd, ⟨?_, ?_⟩, ⟨w586492, ?_⟩, ?_⟩
  · intro g
    rw [w039422]
    split_ifs
    · unfold w553964
      rw [dif_pos rfl]
    · exact w178042 _
  · intro c
    rw [w039422]
    split_ifs
    · exact w193560
    · rw [w705203, neg_neg, w573381.2 c, Int.zero_ediv]
  · rw [w039422, if_neg hg0, w705203, neg_neg, w229887,
      Int.ediv_self (ne_of_gt hn)]
  · intro g
    rw [w039422]
    split_ifs with hg
    · simp [hg]
    · conv_rhs => rw [w615218 v hv1 g hg]
      rw [← w503623, w861879, w861879, neg_nonpos, neg_nonpos,
        Int.ediv_nonneg_iff_of_pos hn]

theorem w579922 (K F L : Type) [Field K] [Field F] [Field L] [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L] [CharZero K] [FiniteDimensional F L] (D : Derivation K F F) :
    ∃ w764856 : Derivation K L L, ∀ g, w764856 (algebraMap F L g) = algebraMap F L (D g) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : Algebra.IsSeparable F L := inferInstance
  have : Algebra.FormallyEtale F L := Algebra.FormallyEtale.of_isSeparable F L
  let φ : Ω[F⁄K] →ₗ[F] L := (Algebra.linearMap F L).comp D.liftKaehlerDifferential
  let ψ : Ω[L⁄K] →ₗ[L] L := (φ.liftBaseChange L).comp
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K F L).symm.toLinearMap
  refine ⟨ψ.compDer (KaehlerDifferential.D K L), fun g => ?_⟩
  simp [ψ, φ, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

def w913747 (K L : Type) [Field K] [Field L] [Algebra K L] (D : Derivation K L L) :
    IntermediateField K L where
  carrier := {x | D x = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_add, ha, hb, add_zero]
  zero_mem' := by simp
  algebraMap_mem' c := by simp
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [Derivation.leibniz_inv, ha, smul_zero]

def w370708 (K L : Type) [Field K] [Field L] [Algebra K L] (D : Derivation K L L)
    (S : IntermediateField K L) (hS : ∀ s ∈ S, D s = 0) : Derivation S L L :=
  Derivation.mk'
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun m x => by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, D.leibniz,
          IntermediateField.algebraMap_apply, hS m m.2, smul_zero, add_zero, smul_eq_mul] }
    (fun a b => D.leibniz a b)

theorem w154981 (K L : Type) [Field K] [Field L] [Algebra K L] [CharZero K]
    (D : Derivation K L L) (S : IntermediateField K L) (hS : ∀ s ∈ S, D s = 0) (x : L)
    (hx : IsIntegral S x) : D x = 0 := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have : CharZero S := charZero_of_injective_algebraMap (algebraMap K S).injective
  have h0 := (w370708 K L D S hS).map_aeval (minpoly S x) x
  rw [minpoly.aeval, map_zero] at h0
  have w713276 := (minpoly.irreducible hx).separable.aeval_derivative_ne_zero (minpoly.aeval S x)
  rcases smul_eq_zero.mp h0.symm with h | h
  · exact absurd h w713276
  · exact h

theorem w467097 (K F L : Type) [Field K] [Field F] [Field L] [Algebra K F] [Algebra F L]
    [Algebra K L] [IsScalarTower K F L] [CharZero K] [FiniteDimensional F L] (t : F)
    (ht : FiniteDimensional K⟮t⟯ F) (w764856 : Derivation K L L) (w378312 : w764856 (algebraMap F L t) ≠ 0)
    (E : Derivation K L L) (x : L) :
    E x = E (algebraMap F L t) / w764856 (algebraMap F L t) * w764856 x := by
  set c := E (algebraMap F L t) / w764856 (algebraMap F L t)
  set D' : Derivation K L L := E - c • w764856 with hD'
  have w127055 : ∀ y, D' y = E y - c * w764856 y := fun y => by
    rw [hD', Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
  set S := w913747 K L D'
  have hS : ∀ s ∈ S, D' s = 0 := fun s hs => hs
  have htS : t ∈ S.comap (IsScalarTower.toAlgHom K F L) := by
    show D' (algebraMap F L t) = 0
    rw [w127055, div_mul_cancel₀ _ w378312, sub_self]
  have hle : K⟮t⟯ ≤ S.comap (IsScalarTower.toAlgHom K F L) :=
    IntermediateField.adjoin_simple_le_iff.mpr htS
  have w216465 : ∀ y : K⟮t⟯, D' (algebraMap F L y) = 0 := fun y => hle y.2
  have hF : ∀ y : F, D' (algebraMap F L y) = 0 := by
    intro y
    have hy : IsIntegral K⟮t⟯ y := IsIntegral.of_finite _ _
    have hyS := IsIntegral.map_of_comp_eq
      (((algebraMap F L).comp (algebraMap K⟮t⟯ F)).codRestrict S fun z => w216465 z)
      (algebraMap F L) (by ext; rfl) hy
    exact w154981 K L D' S hS _ hyS
  have hxS := IsIntegral.map_of_comp_eq ((algebraMap F L).codRestrict S hF) (RingHom.id L)
    (by ext; rfl) (IsIntegral.of_finite F x)
  have := w154981 K L D' S hS _ hxS
  rw [w127055, RingHom.id_apply, sub_eq_zero] at this
  exact this

theorem w672242 (K F L : Type) [Field K] [Field F] [Field L] [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L] [CharZero K] [FiniteDimensional F L] (t : F) (ht : FiniteDimensional K⟮t⟯ F)
    (w764856 : Derivation K L L) (w378312 : w764856 (algebraMap F L t) ≠ 0) (ω : Ω[L⁄K])
    (hω : w764856.liftKaehlerDifferential ω = 0) : ω = 0 := by
  by_contra w713276
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero L w713276
  have w520599 : φ = (φ.compDer (KaehlerDifferential.D K L) (algebraMap F L t) /
      w764856 (algebraMap F L t)) • w764856.liftKaehlerDifferential := by
    apply Derivation.liftKaehlerDifferential_unique
    ext x
    change φ (KaehlerDifferential.D K L x) = ((_ : L) • w764856.liftKaehlerDifferential)
      (KaehlerDifferential.D K L x)
    rw [LinearMap.smul_apply, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]
    exact w467097 K F L t ht w764856 w378312 (φ.compDer (KaehlerDifferential.D K L)) x
  apply hφ
  rw [w520599, LinearMap.smul_apply, hω, smul_zero]

theorem w024091 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    w875373 (u : Γ) = -(ofLex (Multiplicative.toAdd u)).2 := by
  simp [w875373]

theorem w445721 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    w553964 (u : Γ) = (ofLex (Multiplicative.toAdd u)).1 := by
  simp [w553964]

theorem w604628 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (w203606 : w553964 γ = 0) (w364971 : w553964 δ = 0) :
    γ ≤ δ ↔ w875373 δ ≤ w875373 γ := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.1 hδ
  rw [w445721] at w203606 w364971
  rw [w024091, w024091, WithZero.coe_le_coe, ← Multiplicative.toAdd_le,
    Prod.Lex.le_iff, w203606, w364971]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (lt_irrefl _)
    · omega
  · intro h
    exact Or.inr ⟨rfl, by omega⟩

theorem w461276 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : w875373 (γ * δ) = w875373 γ + w875373 δ := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.1 hδ
  rw [← WithZero.coe_mul, w024091, w024091, w024091, toAdd_mul]
  have : (ofLex (Multiplicative.toAdd u + Multiplicative.toAdd v)).2 =
      (ofLex (Multiplicative.toAdd u)).2 + (ofLex (Multiplicative.toAdd v)).2 := rfl
  rw [this]
  ring

theorem w698671 : w553964 (1 : Γ) = 0 ∧ w875373 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, w445721, w024091, toAdd_one]
  exact ⟨rfl, rfl⟩

theorem w896898 {γ : Γ} (hγ : γ ≠ 0) (n : ℕ) : w875373 (γ ^ n) = n * w875373 γ := by
  induction n with
  | zero => rw [pow_zero, w698671.2]; simp
  | succ n ih =>
    rw [pow_succ, w461276 (pow_ne_zero _ hγ) hγ, ih]
    push_cast
    ring

theorem w164280 (K F : Type) [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (hw : w877358 K w) (g h : F) (hg : 1 < w g) : ∃ n : ℕ, w (h / g ^ n) ≤ 1 := by
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hg
  have w316762 : w g ≠ 0 := (w.ne_zero_iff).2 hg0
  have w879420 : w875373 (w g) < 0 := by
    have h1 := (w604628 w316762 one_ne_zero (hw.1 g) w698671.1).not.mp (not_le.2 hg)
    rw [w698671.2] at h1
    omega
  by_cases hh : h = 0
  · exact ⟨0, by simp [hh]⟩
  refine ⟨(w875373 (w h)).natAbs, ?_⟩
  set n := (w875373 (w h)).natAbs with hn
  have hq : h / g ^ n ≠ 0 := div_ne_zero hh (pow_ne_zero _ hg0)
  have hsplit : w875373 (w h) = w875373 (w (h / g ^ n)) + n * w875373 (w g) := by
    conv_lhs => rw [show h = h / g ^ n * g ^ n by rw [div_mul_cancel₀ _ (pow_ne_zero _ hg0)]]
    rw [map_mul, map_pow, w461276 ((w.ne_zero_iff).2 hq) (pow_ne_zero _ w316762),
      w896898 w316762]
  rw [← map_one w, w604628 ((w.ne_zero_iff).2 hq) (by simp) (hw.1 _) (hw.1 _),
    map_one, w698671.2]
  have h1 : (n : ℤ) * w875373 (w g) ≤ -(n : ℤ) := by nlinarith
  have h2 : -(n : ℤ) ≤ w875373 (w h) := by
    rw [hn, Int.natCast_natAbs]
    exact neg_abs_le _
  linarith

theorem w719296 (K F : Type) [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (hw : w877358 K w) (ht : ∀ t, w875373 (w t) = 0) (g : F) : w g ≤ 1 := by
  by_cases hg : g = 0
  · simp [hg]
  rw [← map_one w, w604628 ((w.ne_zero_iff).2 hg) (by simp) (hw.1 _) (hw.1 _), ht, ht]

theorem w567529 (F L : Type) [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    (V : ValuationSubring L) (hV : ∀ g, algebraMap F L g ∈ V) (y : L) : y ∈ V := by
  let _ : Algebra F V := ((algebraMap F L).codRestrict V hV).toAlgebra
  have : IsScalarTower F V L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hi : IsIntegral V y := (Algebra.IsIntegral.isIntegral (R := F) y).tower_top
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
  rw [← hz]
  exact z.2

theorem w597033 (K F L : Type) [Field K] [Field F] [Field L] [Algebra K F] [Algebra F L]
    [FiniteDimensional F L] (x : L) (w : Valuation F Γ) (hw : w877358 K w)
    (hx : ∀ O : ValuationSubring L, (∀ g, algebraMap F L g ∈ O ↔ w g ≤ 1) → x ∈ O) (i : ℕ) :
    w ((minpoly F x).coeff i) ≤ 1 := by
  let A := w.valuationSubring
  let _ : Algebra A L := ((algebraMap F L).comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hint : IsIntegral A x := by
    by_contra hn
    have hxR : x ∉ (integralClosure A L).toSubring := fun h =>
      hn ((mem_integralClosure_iff _ _).1 h)
    obtain ⟨V, w410659, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hxR
    have hA : ∀ g, w g ≤ 1 → algebraMap F L g ∈ V := fun g hg =>
      w410659 ((mem_integralClosure_iff A L).2 (isIntegral_algebraMap (x := (⟨g, hg⟩ : A))))
    by_cases w264725 : ∀ g, algebraMap F L g ∈ V
    · exact hxV (w567529 F L V w264725 x)
    obtain ⟨w586492, hg0⟩ := not_forall.1 w264725
    refine hxV (hx V fun g => ⟨fun hgV => ?_, hA g⟩)
    by_contra w731111
    obtain ⟨n, hn⟩ := w164280 K F w hw g w586492 (not_le.1 w731111)
    apply hg0
    have hg : g ≠ 0 := by
      rintro rfl
      simp at w731111
    have : algebraMap F L w586492 = algebraMap F L (w586492 / g ^ n) * algebraMap F L g ^ n := by
      rw [← map_pow, ← map_mul, div_mul_cancel₀ _ (pow_ne_zero _ hg)]
    rw [this]
    exact mul_mem (hA _ hn) (pow_mem hgV n)
  have w159613 := minpoly.isIntegrallyClosed_eq_field_fractions' F hint
  rw [w159613, Polynomial.coeff_map]
  exact ((minpoly A x).coeff i).2

theorem w560379 (K F L : Type) [Field K] [IsAlgClosed K] [Field F] [Field L] [Algebra K F] [Algebra F L]
    [Algebra K L] [IsScalarTower K F L] [FiniteDimensional F L]
    (hconst : ∀ g : F, (∀ w : Valuation F Γ, w877358 K w → w g ≤ 1) → ∃ c : K, g = algebraMap K F c) (x : L)
    (hx : ∀ w : Valuation F Γ, w877358 K w → (∃ t, w875373 (w t) ≠ 0) → ∀ O : ValuationSubring L,
      (∀ g, algebraMap F L g ∈ O ↔ w g ≤ 1) → x ∈ O) :
    ∃ c : K, x = algebraMap K L c := by
  have hc : ∀ i, ∃ c : K, (minpoly F x).coeff i = algebraMap K F c := fun i =>
    hconst _ fun w hw => by
      by_cases ht : ∃ t, w875373 (w t) ≠ 0
      · exact w597033 K F L x w hw (hx w hw ht) i
      · exact w719296 K F w hw (fun t => not_not.1 (not_exists.1 ht t)) _
  have hlift : minpoly F x ∈ Polynomial.lifts (algebraMap K F) :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun n => by
      obtain ⟨c, hc⟩ := hc n
      exact ⟨c, hc.symm⟩
  have hxi : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift (minpoly.monic hxi)
  have hxK : IsIntegral K x := ⟨q, hqm, by
    rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap F, hq, minpoly.aeval]⟩
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one K x
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hxK))
  exact ⟨c, hc.symm⟩

theorem w643507 (F L : Type) [Field F] [Field L] [Algebra F L] [Algebra.IsAlgebraic F L]
    (v : Valuation F Γ) : ∃ O : ValuationSubring L, ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1 := by
  classical
  let f : v.valuationSubring →+* L := (algebraMap F L).comp v.valuationSubring.subtype
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  refine ⟨A, fun g => ⟨fun hg => ?_, fun hg => hA ⟨g, hg⟩⟩⟩
  by_contra w573381
  push Not at w573381
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at w573381
  have hinv : v g⁻¹ ≤ 1 := by
    rw [map_inv₀]
    exact (inv_lt_one₀ (lt_trans zero_lt_one w573381)).2 w573381 |>.le
  have hu : IsUnit (f.codRestrict A.toSubring hA ⟨g⁻¹, hinv⟩) := by
    refine IsUnit.of_mul_eq_one ⟨algebraMap F L g, hg⟩ ?_
    apply Subtype.ext
    simp [f, hg0]
  obtain ⟨y, hy⟩ := (hloc.map_nonunit _ hu).exists_left_inv
  have hyg : (y : F) = g := by
    have h1 : (y : F) * g⁻¹ = 1 := by simpa using congrArg Subtype.val hy
    field_simp at h1
    exact h1
  have : v g ≤ 1 := hyg ▸ y.2
  exact absurd w573381 (not_lt.2 this)

theorem w822435 (γ : Γ) (h0 : γ ≠ 0) (hl : w553964 γ = 0) (ho : w875373 γ = 0) : γ = 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have h1 : (ofLex (Multiplicative.toAdd x)).1 = 0 := by simpa [w553964] using hl
  have h2 : (ofLex (Multiplicative.toAdd x)).2 = 0 := by simpa [w875373] using ho
  have h3 : x = 1 := by
    have h4 : ofLex (Multiplicative.toAdd x) = (0, 0) := Prod.ext h1 h2
    have h5 : Multiplicative.toAdd x = 0 := by
      rw [← toLex_ofLex (Multiplicative.toAdd x), h4]; rfl
    simpa using congrArg Multiplicative.ofAdd h5
  simp [h3]

theorem w743345 (K F : Type) [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    (w573381 : w877358 K v) (c : K) (hc : c ≠ 0) : v (algebraMap K F c) = 1 :=
  w822435 _ ((Valuation.ne_zero_iff v).mpr ((map_ne_zero (algebraMap K F)).mpr hc))
    (w573381.1 _) (w573381.2 c)

theorem w935346 (K F L : Type) [Field K] [Field F] [Field L] [Algebra K F] [Algebra F L]
    [Algebra K L] [IsScalarTower K F L] [CharZero K] (D : Derivation K F F)
    (w764856 : Derivation K L L) (hDL : ∀ g, w764856 (algebraMap F L g) = algebraMap F L (D g))
    (v : Valuation F Γ) (w573381 : w877358 K v) (hreg : ∀ g, v g ≤ 1 → v (D g) ≤ 1)
    (O : ValuationSubring L) (hO : ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1) (x : L) (g : F)
    (hg : v g = 1) (hx : x ^ 8 = algebraMap F L g) : x ∈ O ∧ w764856 x ∈ O := by
  have hg0 : g ≠ 0 := by
    intro h
    simp [h] at hg
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply hg0
    apply (algebraMap F L).injective
    simpa using hx.symm
  have w964395 : algebraMap F L g ∈ O := (hO g).2 hg.le
  have w538510 : x ∈ O := by
    rcases O.mem_or_inv_mem x with h | h
    · exact h
    · have e : x = x ^ 8 * x⁻¹ ^ 7 := by field_simp
      rw [e, hx]
      exact mul_mem w964395 (pow_mem h 7)
  refine ⟨w538510, ?_⟩
  have w376869 : (8 : F) = algebraMap K F 8 := (map_ofNat (algebraMap K F) 8).symm
  have w503594 : v (8 : F) = 1 := by
    rw [w376869]
    exact w743345 K F v w573381 8 (by norm_num)
  have hD : w764856 x = x * algebraMap F L (D g / (8 * g)) := by
    have e := w764856.leibniz_pow (a := x) 8
    rw [hx, hDL] at e
    rw [map_div₀, map_mul, ← hx, map_ofNat, e]
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.add_one_sub_one]
    have w465499 : (8 : L) ≠ 0 := by
      rw [← map_ofNat (algebraMap K L) 8]
      exact (map_ne_zero _).mpr (by norm_num)
    field_simp
    ring
  rw [hD]
  refine mul_mem w538510 ((hO _).2 ?_)
  rw [map_div₀, map_mul, w503594, hg, one_mul, div_one]
  exact hreg g hg.le

theorem w123710 (K F L : Type) [Field K] [Field F] [Field L] [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L] [CharZero K] (D : Derivation K F F) (w764856 : Derivation K L L)
    (hDL : ∀ g, w764856 (algebraMap F L g) = algebraMap F L (D g)) (v : Valuation F Γ) (w573381 : w877358 K v)
    (hreg : ∀ g, v g ≤ 1 → v (D g) ≤ 1) (O : ValuationSubring L) (hO : ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1)
    (b : Fin 4 → L) (hb : ∀ i, ∃ g, v g = 1 ∧ b i ^ 8 = algebraMap F L g) (z : L)
    (hz : z ∈ Subring.closure ({x : L | ∃ g : F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b)) :
    z ∈ O ∧ w764856 z ∈ O := by
  refine Subring.closure_induction (p := fun z _ => z ∈ O ∧ w764856 z ∈ O) ?_ ?_ ?_ ?_ ?_ ?_ hz
  · rintro x (⟨g, hg, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨(hO g).2 hg, by rw [hDL]; exact (hO _).2 (hreg g hg)⟩
    · obtain ⟨g, hg, w376869⟩ := hb i
      exact w935346 K F L D w764856 hDL v w573381 hreg O hO (b i) g hg w376869
  · simp only [map_zero]
    exact ⟨zero_mem O, zero_mem O⟩
  · exact ⟨one_mem O, by rw [Derivation.map_one_eq_zero]; exact zero_mem O⟩
  · rintro x y - - ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    exact ⟨add_mem hx1 hy1, by rw [map_add]; exact add_mem hx2 hy2⟩
  · rintro x - ⟨hx1, hx2⟩
    exact ⟨neg_mem hx1, by rw [map_neg]; exact neg_mem hx2⟩
  · rintro x y - - ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨mul_mem hx1 hy1, ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx1 hy2) (mul_mem hy1 hx2)

theorem w103457 (γ : Γ) (h0 : γ ≠ 0) (hl : w553964 γ = 0) :
    γ = ((Multiplicative.ofAdd (toLex ((0 : ℝ), -w875373 γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨x, rfl⟩ : ∃ x : Multiplicative (ℝ ×ₗ ℤ), γ = x := ⟨_, (WithZero.coe_unzero h0).symm⟩
  unfold w553964 at hl
  unfold w875373
  rw [dif_neg h0] at hl ⊢
  rw [neg_neg, ← hl]
  rfl

theorem w253008 (a b : ℤ) :
    ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ≤
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ↔ a ≤ b := by
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp

theorem w661204 :
    (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
  rfl

theorem w677714 (K F : Type) [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    (w573381 : w877358 K v) (c : K) (hc : c ≠ 0) : v (algebraMap K F c) = 1 := by
  have h0 : v (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff v).2 ((map_ne_zero _).2 hc)
  rw [w103457 _ h0 (w573381.1 _), w573381.2 c, neg_zero, w661204]

theorem w733475 (K F : Type) [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    (w573381 : w877358 K v) (c : K) : v (algebraMap K F c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (w677714 K F v w573381 c hc).le

theorem w355456 (K F : Type) [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    (w573381 : w877358 K v) (π : F) (hπ : w875373 (v π) = 1) (x : F) (hx : v x < 1) : v (x / π) ≤ 1 := by
  have w452736 : v π ≠ 0 := by
    intro h
    rw [h] at hπ
    simp [w875373] at hπ
  rw [map_div₀, div_le_one₀ (zero_lt_iff.2 w452736)]
  by_cases hx0 : v x = 0
  · rw [hx0]
    exact zero_le
  rw [w103457 _ hx0 (w573381.1 x)] at hx ⊢
  rw [w103457 _ w452736 (w573381.1 π), hπ, w253008]
  rw [w661204, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex] at hx
  simp at hx
  omega

theorem w815389 (F L : Type) [Field F] [Field L] [Algebra F L] (v : Valuation F Γ)
    (O : ValuationSubring L) (hO : ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1) (g : F) (hg : v g ≤ 1) :
    O.valuation (algebraMap F L g) ≤ 1 :=
  (O.valuation_le_one_iff _).2 ((hO g).2 hg)

theorem w936074 (F L : Type) [Field F] [Field L] [Algebra F L] (v : Valuation F Γ)
    (O : ValuationSubring L) (hO : ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1) (g : F) (hg : v g < 1) :
    O.valuation (algebraMap F L g) < 1 := by
  by_cases hg0 : g = 0
  · simp [hg0]
  by_contra h
  rw [not_lt] at h
  have w262360 : 0 < O.valuation (algebraMap F L g) := lt_of_lt_of_le zero_lt_one h
  have hinv : algebraMap F L g⁻¹ ∈ O := by
    rw [← O.valuation_le_one_iff, map_inv₀, map_inv₀]
    exact (inv_le_one₀ w262360).2 h
  have h2 := (hO _).1 hinv
  rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff v).2 hg0)] at h2
  exact absurd hg (not_lt.2 h2)

theorem w616789 (F L : Type) [Field F] [Field L] [Algebra F L] (v : Valuation F Γ)
    (O : ValuationSubring L) (hO : ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1) (g : F) (hg : v g = 1) :
    O.valuation (algebraMap F L g) = 1 := by
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hg
  have h1 := w815389 F L v O hO g hg.le
  have h2 := w815389 F L v O hO g⁻¹ (by rw [map_inv₀, hg, inv_one])
  rw [map_inv₀, map_inv₀] at h2
  have w262360 : 0 < O.valuation (algebraMap F L g) :=
    (Valuation.pos_iff _).2 ((map_ne_zero _).2 hg0)
  exact le_antisymm h1 ((inv_le_one₀ w262360).1 h2)

theorem w999210 (K F L : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Field L]
    [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L] (v : Valuation F Γ)
    (w573381 : w877358 K v) (π : F) (hπ : w875373 (v π) = 1)
    (hres : ∀ g, v g ≤ 1 → ∃ c : K, v (g - algebraMap K F c) < 1) (O : ValuationSubring L)
    (hO : ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1) (S : Subring L)
    (hS : ∀ g, v g ≤ 1 → algebraMap F L g ∈ S) (b : L) (w418262 : b ∈ S) (g : F) (hg : v g = 1)
    (hb : b ^ 8 = algebraMap F L g) :
    ∃ (c : K) (z' s' : L), z' ∈ S ∧ s' ∈ S ∧ O.valuation s' = 1 ∧
      (b - algebraMap K L c) * s' = algebraMap F L π * z' := by
  obtain ⟨c, hc⟩ := hres g hg.le
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero, hg] at hc
    exact lt_irrefl _ hc
  set p : Polynomial K := Polynomial.X ^ 8 - Polynomial.C c with w218842
  have w295639 : p.Monic := Polynomial.monic_X_pow_sub_C c (by norm_num)
  have hp := (IsAlgClosed.splits p).eq_prod_roots_of_monic w295639
  have hnd : p.roots.Nodup :=
    Polynomial.nodup_roots (Polynomial.separable_X_pow_sub_C c (by norm_num) hc0)
  have w000881 : b ^ 8 - algebraMap K L c = (p.roots.map (fun r => b - algebraMap K L r)).prod := by
    have h := congrArg (Polynomial.aeval b) hp
    rw [map_multiset_prod, Multiset.map_map] at h
    simpa [w218842, Function.comp_def] using h
  have w783857 : algebraMap F L (g - algebraMap K F c) = b ^ 8 - algebraMap K L c := by
    rw [map_sub, hb, ← IsScalarTower.algebraMap_apply]
  have w740289 := w936074 F L v O hO _ hc
  have hconst : ∀ r : K, algebraMap K L r ∈ S := fun r => by
    rw [IsScalarTower.algebraMap_apply K F L]
    exact hS _ (w733475 K F v w573381 r)
  obtain ⟨w575353, hr0, w875241⟩ : ∃ w575353 ∈ p.roots, O.valuation (b - algebraMap K L w575353) < 1 := by
    by_contra w264725
    simp only [not_exists, not_and, not_lt] at w264725
    have h1 : 1 ≤ ((p.roots.map (fun r => b - algebraMap K L r)).map O.valuation).prod := by
      apply Multiset.one_le_prod
      intro a ha
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ha
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
      exact w264725 r hr
    rw [← map_multiset_prod, ← w000881, ← w783857] at h1
    exact absurd w740289 (not_lt.2 h1)
  refine ⟨w575353, algebraMap F L ((g - algebraMap K F c) / π),
    ((p.roots.erase w575353).map (fun r => b - algebraMap K L r)).prod, ?_, ?_, ?_, ?_⟩
  · exact hS _ (w355456 K F v w573381 π hπ _ hc)
  · apply Subring.multiset_prod_mem
    intro a ha
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 ha
    exact sub_mem w418262 (hconst r)
  · rw [map_multiset_prod]
    apply Multiset.prod_eq_one
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ha
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
    have w713276 : r ≠ w575353 := ((Multiset.Nodup.mem_erase_iff hnd).1 hr).1
    have h1 : O.valuation (algebraMap K L (w575353 - r)) = 1 := by
      rw [IsScalarTower.algebraMap_apply K F L]
      exact w616789 F L v O hO _ (w677714 K F v w573381 _ (sub_ne_zero.2 w713276.symm))
    have heq : b - algebraMap K L r = (b - algebraMap K L w575353) + algebraMap K L (w575353 - r) := by
      rw [map_sub]
      ring
    rw [heq, Valuation.map_add_eq_of_lt_right _ (h1 ▸ w875241), h1]
  · have w452736 : π ≠ 0 := by
      rintro rfl
      simp [w875373] at hπ
    rw [Multiset.prod_map_erase (f := fun r => b - algebraMap K L r) hr0, ← w000881, ← w783857, ← map_mul,
      mul_div_cancel₀ _ w452736]

theorem w580627 (K F L : Type) [Field K] [Field F] [Field L] [Algebra K F] [Algebra F L]
    [Algebra K L] (O : ValuationSubring L) (π : F) (S : Subring L)
    (hconst : ∀ r : K, algebraMap K L r ∈ S) (w617143 w020316 : L)
    (h1 : ∃ (c : K) (z' s' : L), z' ∈ S ∧ s' ∈ S ∧ O.valuation s' = 1 ∧
      (w617143 - algebraMap K L c) * s' = algebraMap F L π * z')
    (h2 : ∃ (c : K) (z' s' : L), z' ∈ S ∧ s' ∈ S ∧ O.valuation s' = 1 ∧
      (w020316 - algebraMap K L c) * s' = algebraMap F L π * z') (hz2 : w020316 ∈ S) :
    (∃ (c : K) (z' s' : L), z' ∈ S ∧ s' ∈ S ∧ O.valuation s' = 1 ∧
      (w617143 + w020316 - algebraMap K L c) * s' = algebraMap F L π * z') ∧
    (∃ (c : K) (z' s' : L), z' ∈ S ∧ s' ∈ S ∧ O.valuation s' = 1 ∧
      (w617143 * w020316 - algebraMap K L c) * s' = algebraMap F L π * z') := by
  obtain ⟨c1, w223984, s1, hy1, hs1, hv1, e1⟩ := h1
  obtain ⟨c2, y2, s2, hy2, w344415, w291978, e2⟩ := h2
  have hc1 : algebraMap K L c1 ∈ S := hconst c1
  refine ⟨⟨c1 + c2, w223984 * s2 + y2 * s1, s1 * s2, add_mem (mul_mem hy1 w344415) (mul_mem hy2 hs1),
    mul_mem hs1 w344415, by rw [map_mul, hv1, w291978, one_mul], ?_⟩,
    ⟨c1 * c2, w223984 * w020316 * s2 + algebraMap K L c1 * y2 * s1, s1 * s2, ?_, mul_mem hs1 w344415,
      by rw [map_mul, hv1, w291978, one_mul], ?_⟩⟩
  · rw [map_add]
    linear_combination s2 * e1 + s1 * e2
  · exact add_mem (mul_mem (mul_mem hy1 hz2) w344415) (mul_mem (mul_mem hc1 hy2) hs1)
  · rw [map_mul]
    linear_combination w020316 * s2 * e1 + algebraMap K L c1 * s1 * e2

theorem w469852 (K F L : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Field L] [Algebra K F] [Algebra F L]
    [Algebra K L] [IsScalarTower K F L] (v : Valuation F Γ) (w573381 : w877358 K v) (π : F) (hπ : w875373 (v π) = 1)
    (hres : ∀ g, v g ≤ 1 → ∃ c : K, v (g - algebraMap K F c) < 1) (O : ValuationSubring L)
    (hO : ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1) (b : Fin 4 → L) (hb : ∀ i, ∃ g, v g = 1 ∧ b i ^ 8 = algebraMap F L g)
    (z : L) (hz : z ∈ Subring.closure ({x : L | ∃ g : F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b)) :
    ∃ (c : K) (z' s' : L), z' ∈ Subring.closure ({x : L | ∃ g : F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b) ∧ s' ∈ Subring.closure ({x : L | ∃ g : F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b) ∧
      O.valuation s' = 1 ∧ (z - algebraMap K L c) * s' = algebraMap F L π * z' := by
  have hS : ∀ g, v g ≤ 1 → algebraMap F L g ∈
      Subring.closure ({x : L | ∃ g : F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b) :=
    fun g hg => Subring.subset_closure (Or.inl ⟨g, hg, rfl⟩)
  have hconst : ∀ r : K, algebraMap K L r ∈
      Subring.closure ({x : L | ∃ g : F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b) := by
    intro r
    rw [IsScalarTower.algebraMap_apply K F L]
    exact hS _ (w733475 K F v w573381 r)
  have w452736 : π ≠ 0 := by
    rintro rfl
    simp [w875373] at hπ
  induction hz using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨g, hg, rfl⟩ | ⟨i, rfl⟩
    · obtain ⟨c, hc⟩ := hres g hg
      refine ⟨c, algebraMap F L ((g - algebraMap K F c) / π), 1,
        hS _ (w355456 K F v w573381 π hπ _ hc), one_mem _, map_one _, ?_⟩
      rw [mul_one, ← map_mul, mul_div_cancel₀ _ w452736, map_sub, ← IsScalarTower.algebraMap_apply]
    · obtain ⟨g, hg, w052579⟩ := hb i
      exact w999210 K F L v w573381 π hπ hres O hO _ hS (b i)
        (Subring.subset_closure (Or.inr ⟨i, rfl⟩)) g hg w052579
  | zero => exact ⟨0, 0, 1, zero_mem _, one_mem _, map_one _, by simp⟩
  | one => exact ⟨1, 0, 1, zero_mem _, one_mem _, map_one _, by simp⟩
  | add x y hx hy h1 h2 => exact (w580627 K F L O π _ hconst x y h1 h2 hy).1
  | neg x hx h1 =>
    obtain ⟨c, z', s', hz', hs', hv', e⟩ := h1
    refine ⟨-c, -z', s', neg_mem hz', hs', hv', ?_⟩
    rw [map_neg]
    linear_combination -e
  | mul x y hx hy h1 h2 => exact (w580627 K F L O π _ hconst x y h1 h2 hy).2

theorem w134318 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) (hlg : w553964 γ = 0) (w364971 : w553964 δ = 0)
    (w088828 : w875373 δ = 1) : γ = δ ^ w875373 γ := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hlg w364971 w088828 ⊢
  rw [← WithZero.coe_zpow, WithZero.coe_inj]
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  rw [toAdd_zpow]
  have hy : (ofLex (Multiplicative.toAdd y)).2 = -1 := by omega
  ext
  · simp [hlg, w364971]
  · simp [hy]

theorem w057962 (δ : Γ) (hδ : δ ≠ 0) (hl : w553964 δ = 0) (w088828 : w875373 δ = 1) : δ < 1 := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl w088828
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
  have hy : Multiplicative.toAdd y = toLex ((0 : ℝ), (-1 : ℤ)) := by
    apply ofLex.injective
    ext
    · simpa using hl
    · simp only [ofLex_toLex]; omega
  rw [hy, Prod.Lex.lt_iff]
  right
  simp

theorem w774121 (K F L : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Field L] [Algebra K F] [Algebra F L]
    [Algebra K L] [IsScalarTower K F L] (v : Valuation F Γ) (w573381 : w877358 K v) (π : F) (hπ : w875373 (v π) = 1)
    (hres : ∀ g, v g ≤ 1 → ∃ c : K, v (g - algebraMap K F c) < 1) (w : Fin 4 → F) (hw : ∀ i, w i ≠ 0)
    (w376869 : ∀ i, (8 : ℤ) ∣ w875373 (v (w i))) (a : Fin 4 → L) (ha : ∀ i, a i ^ 8 = algebraMap F L (w i))
    (hgen : Algebra.adjoin F (Set.range a) = ⊤) (O : ValuationSubring L)
    (hO : ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1) :
    ∃ b : Fin 4 → L, (∀ i, ∃ g, v g = 1 ∧ b i ^ 8 = algebraMap F L g) ∧ ∀ y ∈ O, ∃ z s : L,
      z ∈ Subring.closure ({x : L | ∃ g : F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b) ∧ s ∈ Subring.closure ({x : L | ∃ g : F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b) ∧ O.valuation s = 1 ∧ y * s = z := by
  have hlg := w573381.1
  have w737661 : v π ≠ 0 := by
    intro h
    rw [h] at hπ
    simp [w875373] at hπ
  have w452736 : π ≠ 0 := fun h => w737661 (by rw [h, map_zero])
  have w752077 : v π < 1 := w057962 (v π) w737661 (hlg π) hπ
  have w107972 : ∀ g : F, g ≠ 0 → v g = v π ^ w875373 (v g) := fun g hg =>
    w134318 _ _ ((map_ne_zero v).2 hg) w737661 (hlg g) (hlg π) hπ
  have hp0 : algebraMap F L π ≠ 0 := (map_ne_zero _).2 w452736
  have w181692 : ∀ i, w875373 (v (w i)) = 8 * (w875373 (v (w i)) / 8) := fun i =>
    (Int.mul_ediv_cancel' (w376869 i)).symm
  let b : Fin 4 → L := fun i => a i / algebraMap F L π ^ (w875373 (v (w i)) / 8)
  have hb : ∀ i, ∃ g, v g = 1 ∧ b i ^ 8 = algebraMap F L g := by
    intro i
    refine ⟨w i / π ^ (8 * (w875373 (v (w i)) / 8)), ?_, ?_⟩
    · rw [map_div₀, map_zpow₀, ← w181692 i, ← w107972 (w i) (hw i)]
      exact div_self ((map_ne_zero v).2 (hw i))
    · simp only [b, div_pow, ha i, map_div₀, map_zpow₀]
      rw [← zpow_natCast (_ ^ _), ← zpow_mul, mul_comm]
      norm_num
  set S : Subring L := Subring.closure
    ({x : L | ∃ g : F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b) with hS
  have w799368 : ∀ x ∈ S, x ∈ O := by
    intro x hx
    have hle : S ≤ O.toSubring := by
      rw [hS, Subring.closure_le]
      rintro x (⟨g, hg, rfl⟩ | ⟨i, rfl⟩)
      · exact (hO g).2 hg
      · obtain ⟨g, hg1, w359144⟩ := hb i
        by_cases w055743 : b i = 0
        · rw [w055743]
          exact O.zero_mem
        have h1 : b i ^ 8 ∈ O := w359144 ▸ (hO g).2 hg1.le
        rcases O.mem_or_inv_mem (b i) with h | h
        · exact h
        · have e : b i = b i ^ 8 * (b i)⁻¹ ^ 7 := by
            rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero _ w055743)]
            ring
          show b i ∈ O
          rw [e]
          exact mul_mem h1 (pow_mem h 7)
    exact hle hx
  have w084684 : algebraMap F L π ∈ S := Subring.subset_closure (Or.inl ⟨π, w752077.le, rfl⟩)
  have w175621 : O.valuation (algebraMap F L π) < 1 := by
    refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 ((hO π).2 w752077.le)) fun h => ?_
    have hi : (algebraMap F L π)⁻¹ ∈ O :=
      (O.valuation_le_one_iff _).1 (by rw [map_inv₀, h, inv_one])
    rw [← map_inv₀, hO, map_inv₀] at hi
    have : (1 : Γ) ≤ v π := by
      calc (1 : Γ) = v π * (v π)⁻¹ := (mul_inv_cancel₀ w737661).symm
        _ ≤ v π := mul_le_of_le_one_right' hi
    exact absurd w752077 (not_lt.2 this)
  have w515693 : ∀ c : K, c ≠ 0 → O.valuation (algebraMap K L c) = 1 := by
    intro c hc
    have hc' : algebraMap K F c ≠ 0 := (map_ne_zero _).2 hc
    have h1 : v (algebraMap K F c) = 1 := by rw [w107972 _ hc', w573381.2 c, zpow_zero]
    rw [IsScalarTower.algebraMap_apply K F L]
    apply le_antisymm ((O.valuation_le_one_iff _).2 ((hO _).2 h1.le))
    have hi : (algebraMap F L (algebraMap K F c))⁻¹ ∈ O := by
      rw [← map_inv₀]
      exact (hO _).2 (by rw [map_inv₀, h1, inv_one])
    rw [← O.valuation_le_one_iff, map_inv₀] at hi
    have w713276 : O.valuation (algebraMap F L (algebraMap K F c)) ≠ 0 :=
      (map_ne_zero _).2 ((map_ne_zero _).2 hc')
    calc (1 : O.ValueGroup) = O.valuation (algebraMap F L (algebraMap K F c)) *
          (O.valuation (algebraMap F L (algebraMap K F c)))⁻¹ := (mul_inv_cancel₀ w713276).symm
      _ ≤ O.valuation (algebraMap F L (algebraMap K F c)) := mul_le_of_le_one_right' hi
  have w728969 : Algebra.adjoin F (Set.range b) = ⊤ := by
    rw [eq_top_iff, ← hgen, Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have e : a i = algebraMap F L (π ^ (w875373 (v (w i)) / 8)) * b i := by
      simp only [b, map_zpow₀]
      rw [mul_div_cancel₀ _ (zpow_ne_zero _ hp0)]
    rw [e]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin ⟨i, rfl⟩)
  have hrep : ∀ y : L, ∃ n : ℕ, ∃ z0 ∈ S, y * algebraMap F L π ^ n = z0 := by
    intro y
    have hy : y ∈ Algebra.adjoin F (Set.range b) := w728969 ▸ Algebra.mem_top
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact ⟨0, x, Subring.subset_closure (Or.inr hx), by simp⟩
    | algebraMap g =>
      by_cases hg : g = 0
      · exact ⟨0, 0, S.zero_mem, by simp [hg]⟩
      refine ⟨(-w875373 (v g)).toNat, algebraMap F L (g * π ^ (-w875373 (v g)).toNat),
        Subring.subset_closure (Or.inl ⟨_, ?_, rfl⟩), by simp⟩
      have w173606 := w107972 g hg
      generalize w875373 (v g) = m at w173606 ⊢
      rw [map_mul, map_pow, w173606, ← zpow_natCast, ← zpow_add₀ w737661]
      have hm : m + ((-m).toNat : ℤ) = ((m + ((-m).toNat : ℤ)).toNat : ℤ) :=
        (Int.toNat_of_nonneg (by omega)).symm
      rw [hm, zpow_natCast]
      exact pow_le_one' w752077.le _
    | add x y _ _ hx hy =>
      obtain ⟨n1, w617143, w922698, e1⟩ := hx
      obtain ⟨w570428, w020316, hz2, e2⟩ := hy
      refine ⟨n1 + w570428, w617143 * algebraMap F L π ^ w570428 + w020316 * algebraMap F L π ^ n1,
        S.add_mem (S.mul_mem w922698 (S.pow_mem w084684 _)) (S.mul_mem hz2 (S.pow_mem w084684 _)), ?_⟩
      rw [← e1, ← e2]
      ring
    | mul x y _ _ hx hy =>
      obtain ⟨n1, w617143, w922698, e1⟩ := hx
      obtain ⟨w570428, w020316, hz2, e2⟩ := hy
      refine ⟨n1 + w570428, w617143 * w020316, S.mul_mem w922698 hz2, ?_⟩
      rw [← e1, ← e2]
      ring
  have hdesc : ∀ n : ℕ, ∀ y ∈ O, ∀ z0 ∈ S, y * algebraMap F L π ^ n = z0 →
      ∃ z ∈ S, ∃ s ∈ S, O.valuation s = 1 ∧ y * s = z := by
    intro n
    induction n with
    | zero =>
      intro y _ z0 w333658 e
      exact ⟨z0, w333658, 1, S.one_mem, map_one _, by rw [← e]; simp⟩
    | succ n ih =>
      intro y hy z0 w333658 e
      obtain ⟨c, z', s', hz', hs', hs1, hc⟩ := w469852 K F L v w573381 π hπ hres O hO b hb z0 w333658
      have hc0 : c = 0 := by
        by_contra hc0
        have h1 := w515693 c hc0
        have e2 : algebraMap K L c * s' = z0 * s' - algebraMap F L π * z' := by
          rw [← hc]
          ring
        have hy1 : O.valuation y ≤ 1 := (O.valuation_le_one_iff _).2 hy
        have w922698 : O.valuation z' ≤ 1 := (O.valuation_le_one_iff _).2 (w799368 z' hz')
        have hA : O.valuation (z0 * s') < 1 := by
          rw [← e, map_mul, hs1, mul_one, map_mul, map_pow, pow_succ, ← mul_assoc]
          refine lt_of_le_of_lt (mul_le_mul_left (mul_le_one' hy1 (pow_le_one' w175621.le _)) _) ?_
          rwa [one_mul]
        have hB : O.valuation (algebraMap F L π * z') < 1 := by
          rw [map_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_right' w922698) w175621
        have hC := O.valuation.map_sub (z0 * s') (algebraMap F L π * z')
        rw [← e2, map_mul, h1, hs1, one_mul] at hC
        exact absurd (lt_of_le_of_lt hC (max_lt hA hB)) (lt_irrefl _)
      rw [hc0, map_zero, sub_zero] at hc
      have w694113 : (y * s') * algebraMap F L π ^ n = z' := by
        apply mul_left_cancel₀ hp0
        rw [← hc, ← e]
        ring
      obtain ⟨z, hz, s, hs, w497691, w033666⟩ := ih (y * s') (mul_mem hy (w799368 s' hs')) z' hz' w694113
      exact ⟨z, hz, s' * s, S.mul_mem hs' hs, by rw [map_mul, hs1, w497691, one_mul],
        by rw [← w033666]; ring⟩
  refine ⟨b, hb, fun y hy => ?_⟩
  obtain ⟨n, z0, w333658, e⟩ := hrep y
  obtain ⟨z, hz, s, hs, hs1, e'⟩ := hdesc n y hy z0 w333658 e
  exact ⟨z, s, hz, hs, hs1, e'⟩

theorem w467169 : w875373 (1 : Γ) = 0 := by
  unfold w875373
  simp
  rfl

theorem w843031 (γ : Γ) (h : w553964 γ = 0) : γ ≤ 1 ↔ 0 ≤ w875373 γ := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · simp [w875373]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h ⊢
  rw [← WithZero.coe_one, WithZero.coe_le_coe, ← Multiplicative.toAdd_le, toAdd_one,
    Prod.Lex.le_iff]
  simp only [ofLex_zero, Prod.fst_zero, Prod.snd_zero, h, lt_irrefl, true_and, false_or]
  omega


theorem w060405 (K F L : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Field L] [Algebra K F] [Algebra F L]
    [Algebra K L] [IsScalarTower K F L] (D : Derivation K F F) (w764856 : Derivation K L L)
    (hDL : ∀ g, w764856 (algebraMap F L g) = algebraMap F L (D g)) (u : Fin 4 → F) (a : Fin 4 → L)
    (hF : w030724 K F) (hD : v078632 D) (hu : ∀ i, u i ≠ 0) (hu0 : u 0 = 1)
    (w552858 : w985607 K u (fun _ e => 8 ∣ e)) (ha : ∀ i, a i ^ 8 = algebraMap F L (u i))
    (hgen : Algebra.adjoin F (Set.range a) = ⊤) (v : Valuation F Γ) (w573381 : w877358 K v) (ht : ∃ t, w875373 (v t) ≠ 0)
    (O : ValuationSubring L) (hO : ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1) :
    (∀ y ∈ O, w764856 y ∈ O) ∧ O ∈ v566686 K L := by
  obtain ⟨v', hv', ⟨π, hπ⟩, w920957⟩ := w467105 K F v w573381 ht
  have hres := w633930 K F hF v' hv' ⟨π, by rw [hπ]; exact one_ne_zero⟩
  have hreg : ∀ g, v' g ≤ 1 → v' (D g) ≤ 1 := hD.reg v' hv'
  have w494166 : ∀ g, algebraMap F L g ∈ O ↔ v' g ≤ 1 := fun g => (hO g).trans (w920957 g).symm
  have hA := w552858 v' hv' ⟨π, hπ⟩
  have w376869 : ∀ i, (8 : ℤ) ∣ w875373 (v' (u i)) := by
    intro i
    have hi : (8 : ℤ) ∣ w875373 (v' (u i)) - w875373 (n746359 v' u) := hA i
    have h0 : (8 : ℤ) ∣ w875373 (v' (u 0)) - w875373 (n746359 v' u) := hA 0
    rw [hu0, map_one, w467169, zero_sub, dvd_neg] at h0
    simpa using dvd_add hi h0
  obtain ⟨b, hb, hy⟩ := w774121 K F L v' hv' π hπ hres u hu w376869 a ha hgen O w494166
  have hH := fun z hz => w123710 K F L D w764856 hDL v' hv' hreg O w494166 b hb z hz
  have w002002 : ∀ s : L, O.valuation s = 1 → s ≠ 0 ∧ s⁻¹ ∈ O := by
    intro s hs
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs
    refine ⟨hs0, ?_⟩
    rw [← O.valuation_le_one_iff, map_inv₀, hs, inv_one]
  have hconst : ∀ c : K, algebraMap K L c ∈ O := by
    intro c
    rw [IsScalarTower.algebraMap_apply K F L, w494166, w843031 _ (hv'.1 _), hv'.2 c]
  have w610826 : O.valuation (algebraMap F L π) < 1 := by
    have hle : v' π ≤ 1 := (w843031 _ (hv'.1 π)).2 (by rw [hπ]; norm_num)
    have w237831 : v' π ≠ 1 := by
      intro h; rw [h, w467169] at hπ; exact zero_ne_one hπ
    have w452736 : π ≠ 0 := by rintro rfl; rw [map_zero] at hπ; simp [w875373] at hπ
    refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 ((w494166 π).2 hle)) fun h => w237831 ?_
    have hinv : v' π⁻¹ ≤ 1 := by
      rw [← w494166, map_inv₀, ← O.valuation_le_one_iff, map_inv₀, h, inv_one]
    have h1 : v' π * v' π⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ w452736, map_one]
    refine le_antisymm hle ?_
    calc (1 : Γ) = v' π * v' π⁻¹ := h1.symm
      _ ≤ v' π * 1 := mul_le_mul_right hinv _
      _ = v' π := mul_one _
  have w222448 : ∀ z ∈ Subring.closure
      ({x : L | ∃ g : F, v' g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b),
      ∃ c : K, O.valuation (z - algebraMap K L c) < 1 := by
    intro z hz
    obtain ⟨c, z', s', hz', -, hs', he⟩ := w469852 K F L v' hv' π hπ hres O w494166 b hb z hz
    refine ⟨c, ?_⟩
    have w376300 := (hH z' hz').1
    have w291978 := congrArg O.valuation he
    rw [map_mul, map_mul, hs', mul_one] at w291978
    rw [w291978]
    calc O.valuation (algebraMap F L π) * O.valuation z'
        ≤ O.valuation (algebraMap F L π) * 1 :=
          mul_le_mul_right ((O.valuation_le_one_iff _).2 w376300) _
      _ = O.valuation (algebraMap F L π) := mul_one _
      _ < 1 := w610826
  refine ⟨fun y w598112 => ?_, hconst, fun y w598112 => ?_⟩
  · obtain ⟨z, s, hz, hs, w401429, w336925⟩ := hy y w598112
    obtain ⟨-, hDz⟩ := hH z hz
    obtain ⟨-, hDs⟩ := hH s hs
    obtain ⟨hs0, hsi⟩ := w002002 s w401429
    have w215061 : w764856 y = (w764856 z - y * w764856 s) * s⁻¹ := by
      rw [← w336925, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_sub_cancel_left, mul_comm s,
        mul_assoc, mul_inv_cancel₀ hs0, mul_one]
    rw [w215061]
    exact mul_mem (sub_mem hDz (mul_mem w598112 hDs)) hsi
  · obtain ⟨z, s, hz, hs, w401429, w336925⟩ := hy y w598112
    obtain ⟨w684624, hcz⟩ := w222448 z hz
    obtain ⟨cs, hcs⟩ := w222448 s hs
    have w629137 : cs ≠ 0 := by
      rintro rfl
      rw [map_zero, sub_zero, w401429] at hcs
      exact lt_irrefl _ hcs
    refine ⟨w684624 / cs, ?_⟩
    have w713276 : algebraMap K L cs ≠ 0 := (map_ne_zero _).2 w629137
    have e : algebraMap K L w684624 / algebraMap K L cs * algebraMap K L cs = algebraMap K L w684624 :=
      div_mul_cancel₀ _ w713276
    have w036682 : (y - algebraMap K L (w684624 / cs)) * s =
        (z - algebraMap K L w684624) - algebraMap K L (w684624 / cs) * (s - algebraMap K L cs) := by
      rw [← w336925, map_div₀]
      linear_combination -e
    have w677075 := congrArg O.valuation w036682
    rw [map_mul, w401429, mul_one] at w677075
    rw [w677075]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hcz ?_)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hconst _))) hcs

theorem w025269 (K L : Type) [Field K] [Field L] [Algebra K L] (w764856 : Derivation K L L)
    (ω : Ω[L⁄K]) (hω : ω ∈ w097822 K L) (O : ValuationSubring L)
    (hc : ∀ c : K, algebraMap K L c ∈ O) (hO : ∀ y ∈ O, w764856 y ∈ O) :
    w764856.liftKaehlerDifferential ω ∈ O := by
  simp only [w097822, Submodule.mem_iInf] at hω
  have h := hω O hc
  clear hω
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, w515693, u, w204069, rfl⟩ := hx
    rw [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]
    exact mul_mem w515693 (hO u w204069)
  | zero => rw [map_zero]; exact zero_mem O
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [← algebraMap_smul L a x, LinearMap.map_smul, smul_eq_mul]
    exact mul_mem (hc a) hx

theorem w752256 (K L : Type) [Field K] [Field L] [Algebra K L] (w764856 : Derivation K L L)
    (hinj : ∀ ω : Ω[L⁄K], w764856.liftKaehlerDifferential ω = 0 → ω = 0)
    (hconst : ∀ x : L, (∀ O : ValuationSubring L, (∀ c : K, algebraMap K L c ∈ O) → (∀ y ∈ O, w764856 y ∈ O) →
      x ∈ O) → ∃ c : K, x = algebraMap K L c) :
    w236986 K L ≤ 1 := by
  classical
  let φ : w097822 K L →ₗ[K] L :=
    (w764856.liftKaehlerDifferential.restrictScalars K).comp (w097822 K L).subtype
  have hφ : ∀ ω, φ ω ∈ K ∙ (1 : L) := by
    intro ω
    obtain ⟨c, hc⟩ := hconst _ fun O hc hO => w025269 K L w764856 ω ω.2 O hc hO
    rw [Submodule.mem_span_singleton]
    exact ⟨c, by rw [← Algebra.algebraMap_eq_smul_one]; exact hc.symm⟩
  let ψ := φ.codRestrict (K ∙ (1 : L)) hφ
  have hψ : Function.Injective ψ := by
    intro a b hab
    have hab' : w764856.liftKaehlerDifferential (a : Ω[L⁄K]) = w764856.liftKaehlerDifferential b :=
      congrArg Subtype.val hab
    apply Subtype.ext
    have h0 := hinj ((a : Ω[L⁄K]) - b) (by rw [map_sub]; exact sub_eq_zero.2 hab')
    exact sub_eq_zero.1 h0
  unfold w236986
  calc finrank K (w097822 K L) ≤ finrank K (K ∙ (1 : L)) :=
        LinearMap.finrank_le_finrank_of_injective hψ
    _ ≤ 1 := (finrank_span_singleton one_ne_zero).le

end v738330

theorem w955548 : v748001 := by
  intro K F _ _ _ _ _ D u v hC hD hu hu0 w552858 w573381 ht
  obtain ⟨L, _, _, _, _, a, hfin, hgen, ha, hL⟩ := v738330.w527079 K F hC u
  obtain ⟨w764856, hDL⟩ := v738330.w579922 K F L D
  obtain ⟨t0, w846707, w494229⟩ := hC.1
  have w378312 : w764856 (algebraMap F L t0) ≠ 0 := by
    rw [hDL]
    intro h
    have h' : D t0 = 0 := (algebraMap F L).injective (by rw [h, map_zero])
    obtain ⟨c, hc⟩ := hD.ker t0 h'
    exact w846707 (hc ▸ isAlgebraic_algebraMap c)
  have hinj := v738330.w672242 K F L t0 w494229 w764856 w378312
  have hK : ∀ (w : Valuation F Γ), w877358 K w → (∃ t, w875373 (w t) ≠ 0) → ∀ O : ValuationSubring L,
      (∀ g, algebraMap F L g ∈ O ↔ w g ≤ 1) → (∀ y ∈ O, w764856 y ∈ O) ∧ O ∈ v566686 K L :=
    fun w hw w895881 O hO => v738330.w060405 K F L D w764856 hDL u a hC hD hu hu0 w552858 ha hgen w hw w895881 O hO
  refine ⟨L, inferInstance, inferInstance, IsScalarTower.toAlgHom K F L, a, hL, ?_,
    fun i => by simpa using ha i, ?_⟩
  · refine v738330.w752256 K L w764856 hinj fun x hx => ?_
    refine v738330.w560379 K F L (fun g hg => hD.const g hg) x fun w hw w895881 O hO => ?_
    exact hx O (hK w hw w895881 O hO).2.1 (hK w hw w895881 O hO).1
  · obtain ⟨O, hO⟩ := v738330.w643507 F L v
    exact ⟨O, (hK v w573381 ht O hO).2, fun g => by simpa using hO g⟩

end w439130.w559789.w451509
