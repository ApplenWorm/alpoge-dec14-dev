module
public import P.M13569

@[expose] public section

noncomputable section

namespace w439130.w250134

open IntermediateField Module Polynomial

variable {F K k L : Type} [Field F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra F k] [Algebra K L]
  [Algebra k L] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [Algebra.IsPushout F K k L]

private theorem w730717 {R A : Type} [Field R] [CommRing A]
    [Algebra R A] {x : A} (hx : Transcendental R x) : LinearIndependent R fun n : ℕ ↦ x ^ n := by
  have := (basisMonomials R).linearIndependent.map' (aeval x).toLinearMap
    (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp hx))
  convert this using 1
  ext n
  simp

private theorem w125828 {R A : Type} [CommRing R] [CommRing A]
    [Algebra R A] {x : A} (h : LinearIndependent R fun n : ℕ ↦ x ^ n) : Transcendental R x := by
  refine transcendental_iff.mpr fun p hp ↦ Polynomial.ext fun n ↦ ?_
  rw [aeval_eq_sum_range] at hp
  rw [coeff_zero]
  by_cases hn : n ∈ Finset.range (p.natDegree + 1)
  · exact linearIndependent_iff'.mp h _ _ hp n hn
  · exact coeff_eq_zero_of_natDegree_lt (by simp at hn; omega)

variable (F k) in
include F in
theorem w845187 : Submodule.span k (Set.range (algebraMap K L)) = ⊤ := by
  have hb : IsBaseChange k (IsScalarTower.toAlgHom F K L).toLinearMap :=
    (Algebra.IsPushout.symm (inferInstance : Algebra.IsPushout F K k L)).out
  let b := hb.basis (Basis.ofVectorSpace F K)
  refine eq_top_iff.mpr (b.span_eq.symm.le.trans (Submodule.span_mono ?_))
  rintro _ ⟨i, rfl⟩
  exact ⟨_, (hb.basis_apply _ i).symm⟩

theorem w236244 {ι : Type} [Fintype ι] (u : ι → K) {c : ι → k}
    (h : ∑ i, c i • algebraMap K L (u i) = 0) :
    c ∈ Submodule.span k ((fun (a : ι → F) i ↦ algebraMap F k (a i)) '' {a | ∑ i, a i • u i = 0}) := by
  classical
  have : Algebra.IsPushout F k K L := Algebra.IsPushout.symm inferInstance
  let b := Basis.ofVectorSpace F k
  let T := Finset.univ.biUnion fun i ↦ (b.repr (c i)).support
  have hc : ∀ i, c i = ∑ j ∈ T, b.repr (c i) j • b j := fun i ↦ by
    conv_lhs => rw [← b.linearCombination_repr (c i), Finsupp.linearCombination_apply]
    exact Finsupp.sum_of_support_subset _
      (fun j hj ↦ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hj⟩) _ fun _ _ ↦ zero_smul _ _
  have hli := w807277 (K := k) K L b.linearIndependent
  have key : ∑ j ∈ T, (∑ i, b.repr (c i) j • u i) • algebraMap k L (b j) = 0 := by
    rw [← h]
    simp_rw [Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_rhs => rw [hc i]
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
    ring
  have hsum : c = ∑ j ∈ T, b j • fun i ↦ algebraMap F k (b.repr (c i) j) := by
    funext i
    rw [Finset.sum_apply]
    conv_lhs => rw [hc i]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, Algebra.smul_def, mul_comm]
  rw [hsum]
  exact Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, linearIndependent_iff'.mp hli T _ key j hj, rfl⟩)

theorem w351135 [Algebra.IsAlgebraic F k] {s : Set K}
    (h : adjoin k (algebraMap K L '' s) = ⊤) : adjoin F s = ⊤ := by
  set K0 := adjoin F s
  let M : IntermediateField F L := K0.map (IsScalarTower.toAlgHom F K L)
  let C : IntermediateField F L := (IsScalarTower.toAlgHom F k L).fieldRange
  have : Algebra.IsAlgebraic F C := ⟨fun z ↦ by
    obtain ⟨c, hc⟩ := AlgHom.mem_fieldRange.mp z.2
    exact isAlgebraic_iff.mpr (hc ▸ (Algebra.IsAlgebraic.isAlgebraic c).algHom _)⟩
  have htop : ∀ z : L, z ∈ M ⊔ C := by
    let N : IntermediateField k L := (M ⊔ C).toSubfield.toIntermediateField fun c ↦
      (le_sup_right : C ≤ M ⊔ C) (AlgHom.mem_fieldRange.mpr ⟨c, rfl⟩)
    have hle : adjoin k (algebraMap K L '' s) ≤ N := adjoin_le_iff.mpr (by
      rintro _ ⟨y, hy, rfl⟩
      exact (le_sup_left : M ≤ M ⊔ C) ((mem_map _).mpr ⟨y, subset_adjoin F s hy, rfl⟩))
    intro z
    exact hle (by rw [h]; exact mem_top)
  set V := Submodule.span k (Set.range fun y : K0 ↦ algebraMap K L y)
  have hV : ∀ z : L, z ∈ V := by
    intro z
    have hz : z ∈ (M ⊔ C).toSubalgebra := htop z
    rw [sup_toSubalgebra_of_isAlgebraic_right, ← Subalgebra.mem_toSubmodule,
      ← Subalgebra.mul_toSubmodule] at hz
    refine (Submodule.mul_le.mpr (fun m hm n hn ↦ ?_) hz : z ∈ V.restrictScalars F)
    obtain ⟨y, hy, rfl⟩ := (mem_map _).mp hm
    obtain ⟨c, rfl⟩ := AlgHom.mem_fieldRange.mp hn
    have e : IsScalarTower.toAlgHom F K L y * IsScalarTower.toAlgHom F k L c =
        c • algebraMap K L y := by
      simp [Algebra.smul_def, mul_comm]
    rw [Submodule.restrictScalars_mem, e]
    exact Submodule.smul_mem V c (Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩)
  refine eq_top_iff.mpr fun w _ ↦ ?_
  have hw := w510378 (F := F) (k := k) (L := L) (u := fun y : K0 ↦ (y : K)) (w := w)
    (hV _)
  exact (Submodule.span_le (p := Subalgebra.toSubmodule K0.toSubalgebra)).mpr
    (by rintro _ ⟨y, rfl⟩; exact y.2) hw

variable (k L) in
theorem w607619 {s : Set K} (h : adjoin F s = ⊤) :
    adjoin k (algebraMap K L '' s) = ⊤ := by
  set E := adjoin k (algebraMap K L '' s)
  have hle : adjoin F s ≤ (E.restrictScalars F).comap (IsScalarTower.toAlgHom F K L) :=
    adjoin_le_iff.mpr fun y hy ↦ subset_adjoin k _ ⟨y, hy, rfl⟩
  have hK : ∀ w : K, algebraMap K L w ∈ E := fun w ↦ hle (by rw [h]; exact mem_top)
  refine eq_top_iff.mpr fun z _ ↦ ?_
  have hz : z ∈ Submodule.span k (Set.range (algebraMap K L)) := by
    rw [w845187 F k]; trivial
  exact (Submodule.span_le (p := Subalgebra.toSubmodule E.toSubalgebra)).mpr
    (by rintro _ ⟨w, rfl⟩; exact hK w) hz

variable (k L) in
theorem w621115 {x : K} :
    Transcendental k (algebraMap K L x) ↔ Transcendental F x := by
  refine ⟨fun h hx ↦ h ((hx.algebraMap (A := L)).tower_top k), fun h ↦ ?_⟩
  apply w125828
  simpa using w807277 (F := F) k L
    (w730717 h)

variable (k L) in
theorem w692973 {x : K} (hx : Transcendental F x) :
    finrank F⟮x⟯ K = finrank k⟮algebraMap K L x⟯ L := by
  let y := Basis.ofVectorSpace F⟮x⟯ K
  let Y : _ → L := fun j ↦ algebraMap K L (y j)
  have hgen : LinearIndependent F fun n : ℕ ↦ AdjoinSimple.gen F x ^ n :=
    LinearIndependent.of_comp (F⟮x⟯.val.toLinearMap)
      (by convert w730717 hx using 1; ext n; simp)
  have w428092 : F⟮x⟯.map (IsScalarTower.toAlgHom F K L) ≤ k⟮algebraMap K L x⟯.restrictScalars F := by
    rw [adjoin_map, Set.image_singleton, adjoin_simple_le_iff]
    exact mem_adjoin_simple_self k _
  generalize hX : algebraMap K L x = X at w428092
  have hk : LinearIndependent k fun q : ℕ × _ ↦ X ^ q.1 * Y q.2 := by
    convert w807277 k L
      (linearIndependent_smul hgen y.linearIndependent) using 1
    ext q
    simp [Y, ← hX, Algebra.smul_def]
  have hli : LinearIndependent k⟮X⟯ Y := by
    open IntermediateField.algebraAdjoinAdjoin in
    rw [← LinearIndependent.iff_fractionRing (Algebra.adjoin k {X}) k⟮X⟯, linearIndependent_iff']
    intro s g hg j hj
    have hp : ∀ j, ∃ q : k[X], aeval X q = g j := fun j ↦ by
      have h' : (g j : L) ∈ (aeval (R := k) X).range := by
        rw [← Algebra.adjoin_singleton_eq_range_aeval]
        exact (g j).2
      exact (AlgHom.mem_range _).mp h'
    choose p hp using hp
    set N := s.sup fun j ↦ (p j).natDegree
    have hsum : ∑ q ∈ Finset.range (N + 1) ×ˢ s, (p q.2).coeff q.1 • (X ^ q.1 * Y q.2) = 0 := by
      rw [Finset.sum_product_right, ← hg]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hd := Finset.le_sup (f := fun j ↦ (p j).natDegree) hj
      rw [Subalgebra.smul_def, ← hp j, aeval_eq_sum_range' (n := N + 1) (by omega),
        smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun n _ ↦ (smul_mul_assoc _ _ _).symm
    have hz := linearIndependent_iff'.mp hk _ _ hsum
    have hpj : p j = 0 := Polynomial.ext fun n ↦ by
      rw [coeff_zero]
      have hd := Finset.le_sup (f := fun j ↦ (p j).natDegree) hj
      by_cases hn : n ≤ N
      · exact hz (n, j) (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), hj⟩)
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
    exact Subtype.ext (by rw [← hp j, hpj, map_zero]; rfl)
  have w217862 : ⊤ ≤ Submodule.span k⟮X⟯ (Set.range Y) := by
    have hK : ∀ w : K, algebraMap K L w ∈ Submodule.span k⟮X⟯ (Set.range Y) := by
      intro w
      have hw : w ∈ Submodule.span F⟮x⟯ (Set.range y) := by rw [y.span_eq]; trivial
      induction hw using Submodule.span_induction with
      | mem v w573381 =>
        obtain ⟨j, rfl⟩ := w573381
        exact Submodule.subset_span ⟨j, rfl⟩
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
      | smul a v _ w573381 =>
        have ha : algebraMap K L a ∈ k⟮X⟯ := w428092 ((mem_map _).mpr ⟨a, a.2, rfl⟩)
        have e : algebraMap K L (a • v) = (⟨_, ha⟩ : k⟮X⟯) • algebraMap K L v := by
          rw [Algebra.smul_def, map_mul]; rfl
        rw [e]
        exact Submodule.smul_mem _ _ w573381
    intro z _
    have hz : z ∈ Submodule.span k (Set.range (algebraMap K L)) := by
      rw [w845187 F k]; trivial
    exact (Submodule.span_le (p := (Submodule.span k⟮X⟯ (Set.range Y)).restrictScalars k)).mpr
      (by rintro _ ⟨w, rfl⟩; exact hK w) hz
  rw [finrank_eq_nat_card_basis y, finrank_eq_nat_card_basis (Basis.mk hli w217862)]

variable (k L) in
theorem w118304 (E : Submodule F K) :
    finrank k (Submodule.span k (algebraMap K L '' (E : Set K))) = finrank F E := by
  let b := Basis.ofVectorSpace F E
  have hli := w807277 k L
    (b.linearIndependent.map' E.subtype E.ker_subtype)
  have w477261 : Submodule.span k (Set.range fun i ↦ algebraMap K L ((E.subtype ∘ b) i)) =
      Submodule.span k (algebraMap K L '' (E : Set K)) := by
    refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩
      exact ⟨_, (b i).2, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      have hw' : (⟨w, hw⟩ : E) ∈ Submodule.span F (Set.range b) := by rw [b.span_eq]; trivial
      have := Submodule.mem_map_of_mem
        (f := (IsScalarTower.toAlgHom F K L).toLinearMap ∘ₗ E.subtype) hw'
      rw [Submodule.map_span, ← Set.range_comp] at this
      exact Submodule.span_le_restrictScalars F k _ this
  rw [← (LinearEquiv.ofEq _ _ w477261).finrank_eq, finrank_eq_nat_card_basis (Basis.span hli),
    finrank_eq_nat_card_basis b]

end w439130.w250134
