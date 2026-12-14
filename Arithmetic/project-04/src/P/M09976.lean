module
public import P.M69096
public import P.M62924

@[expose] public section

noncomputable section
namespace w439130.v875870
open AlgebraicGeometry CategoryTheory KaehlerDifferential IsLocalRing w439130.V.w052580

namespace w103097

private theorem w793572 {O K E : Type} [CommRing O] [Field K] [AddCommGroup E] [Module K E]
    (φ : O →+* K) {m l r : ℕ} (P : Matrix (Fin m) (Fin l) O) (Q : Matrix (Fin l) (Fin r) O)
    (u : Fin r → E) (i : Fin m) :
    ∑ j, φ (P i j) • ∑ q, φ (Q j q) • u q = ∑ q, φ ((P * Q) i q) • u q := by
  simp_rw [Finset.smul_sum, smul_smul, ← map_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← map_sum, Matrix.mul_apply]

private theorem w702259 {O K E : Type} [CommRing O] [Field K] [AddCommGroup E] [Module K E]
    (φ : O →+* K) {r : ℕ} (u : Fin r → E) (i : Fin r) :
    ∑ q, φ ((1 : Matrix (Fin r) (Fin r) O) i q) • u q = u i := by
  simp [Matrix.one_apply]

private theorem w220922 {O : Type} [CommRing O] [IsLocalRing O] {n s : ℕ}
    (M : Matrix (Fin s) (Fin n) O) (N : Matrix (Fin n) (Fin s) O) (h : N * M = 1) :
    ∃ I : Fin n → Fin s, IsUnit (M.submatrix I id).det := by
  let f := residue O
  have h' : N.map f * M.map f = 1 := by
    rw [← Matrix.map_mul, h, Matrix.map_one f (map_zero f) (map_one f)]
  have w477261 : Submodule.span (ResidueField O) (Set.range (M.map f)) = ⊤ := by
    have hr := range_vecMulLinear (M.map f)
    rw [LinearMap.range_eq_top.mpr fun y => ⟨Matrix.vecMul y (N.map f), by
      simp [Matrix.vecMul_vecMul, h']⟩] at hr
    exact hr.symm
  obtain ⟨ι, a, ha, w217862, hli⟩ := exists_linearIndependent' (ResidueField O) (M.map f)
  have : Finite ι := Finite.of_injective a ha
  have : Fintype ι := Fintype.ofFinite ι
  let β := Module.Basis.mk hli (by rw [w217862, w477261])
  have hcard : Fintype.card ι = n := by
    rw [← Module.finrank_eq_card_basis β, Module.finrank_fin_fun]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨a ∘ e.symm, ?_⟩
  have w382661 : LinearIndependent (ResidueField O) fun l => (M.submatrix (a ∘ e.symm) id).map f l :=
    hli.comp e.symm e.symm.injective
  have hu : IsUnit ((M.submatrix (a ∘ e.symm) id).map f).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp w382661)
  have w557112 : f (M.submatrix (a ∘ e.symm) id).det = ((M.submatrix (a ∘ e.symm) id).map f).det :=
    f.map_det _
  rw [← w557112] at hu
  exact (residue_ne_zero_iff_isUnit _).mp hu.ne_zero

private theorem w911203 {O K E : Type} [CommRing O] [IsLocalRing O] [Field K]
    [AddCommGroup E] [Module K E] (φ : O →+* K) (hφ : Function.Injective φ) {n s : ℕ}
    {v : Fin n → E} {w : Fin s → E} (w573381 : LinearIndependent K v) (M : Matrix (Fin s) (Fin n) O)
    (N : Matrix (Fin n) (Fin s) O) (hM : ∀ j, w j = ∑ i, φ (M j i) • v i)
    (hN : ∀ i, v i = ∑ j, φ (N i j) • w j) :
    ∃ (I : Fin n → Fin s) (B : Matrix (Fin n) (Fin n) O),
      LinearIndependent K (fun l => w (I l)) ∧ ∀ i, v i = ∑ l, φ (B i l) • w (I l) := by
  have hNM : N * M = 1 := by
    ext i q
    have hsum :
        ∑ p, (φ ((N * M) i p) - φ ((1 : Matrix (Fin n) (Fin n) O) i p)) • v p = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, w702259, ← w793572 φ N M v i]
      simp_rw [← hM, ← hN, sub_self]
    exact hφ (sub_eq_zero.mp (Fintype.linearIndependent_iff.mp w573381 _ hsum q))
  obtain ⟨I, hI⟩ := w220922 M N hNM
  set A := M.submatrix I id with hA
  refine ⟨I, A⁻¹, ?_, fun i => ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have hw : ∀ l, w (I l) = ∑ p, φ (A l p) • v p := fun l => hM (I l)
    simp_rw [hw, Finset.smul_sum, smul_smul] at hg
    rw [Finset.sum_comm] at hg
    simp_rw [← Finset.sum_smul] at hg
    have h0 := Fintype.linearIndependent_iff.mp w573381 _ hg
    have hvm : Matrix.vecMul g (A.map φ) = 0 := by
      ext p; simpa [Matrix.vecMul, dotProduct] using h0 p
    have hAB : A.map φ * (A⁻¹).map φ = 1 := by
      rw [← Matrix.map_mul, Matrix.mul_nonsing_inv A hI,
        Matrix.map_one φ (map_zero φ) (map_one φ)]
    intro l
    have := congrFun (congrArg (fun y => Matrix.vecMul y ((A⁻¹).map φ)) hvm) l
    simpa [Matrix.vecMul_vecMul, hAB] using this
  · have hw : ∀ l, w (I l) = ∑ p, φ (A l p) • v p := fun l => hM (I l)
    simp_rw [hw, w793572 φ A⁻¹ A v i, Matrix.nonsing_inv_mul A hI, w702259]

private theorem w444226 {k K : Type} [Field k] [Field K] [Algebra k K] {s : ℕ}
    (t : Fin s → K) {f : K} (hf : f ∈ Algebra.adjoin k (Set.range t)) :
    ∃ g : Fin s → K, (∀ j, g j ∈ Algebra.adjoin k (Set.range t)) ∧
      D k K f = ∑ j, g j • D k K (t j) := by
  induction hf using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    refine ⟨Pi.single j 1, fun i => ?_, ?_⟩
    · rcases eq_or_ne i j with rfl | hij
      · simp
      · simp [hij]
    · simp [Pi.single_apply]
  | algebraMap c =>
    exact ⟨0, fun _ => Subalgebra.zero_mem _, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨ga, hga, w838079⟩ := ha
    obtain ⟨gb, hgb, w826361⟩ := hb
    refine ⟨ga + gb, fun j => Subalgebra.add_mem _ (hga j) (hgb j), ?_⟩
    simp [w838079, w826361, add_smul, Finset.sum_add_distrib]
  | mul a b ha' hb' ha hb =>
    obtain ⟨ga, hga, w838079⟩ := ha
    obtain ⟨gb, hgb, w826361⟩ := hb
    refine ⟨fun j => a * gb j + b * ga j, fun j => Subalgebra.add_mem _
      (Subalgebra.mul_mem _ ha' (hgb j)) (Subalgebra.mul_mem _ hb' (hga j)), ?_⟩
    rw [Derivation.leibniz, w838079, w826361]
    simp [add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]

private theorem w994500 {k A K : Type} [Field k] [CommRing A] [Field K]
    [Algebra k A] [Algebra k K] [Algebra A K] [IsScalarTower k A K] {n : ℕ}
    (β : Module.Basis (Fin n) A Ω[A⁄k]) (a : Fin n → A) (hβ : ∀ i, β i = D k A (a i)) (g : A) :
    D k K (algebraMap A K g) =
      ∑ i, algebraMap A K (β.repr (D k A g) i) • D k K (algebraMap A K (a i)) := by
  rw [← map_D k k A K]
  conv_lhs => rw [← β.sum_repr (D k A g)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.map_smul, hβ, map_D, algebraMap_smul]

private theorem w538060 {k A O K : Type} [Field k] [CommRing A]
    [CommRing O] [Field K] [Algebra k A] [Algebra k K] [Algebra A K]
    [IsScalarTower k A K] [Algebra A O] [Algebra O K] [IsScalarTower A O K] [IsFractionRing A K]
    (p : Ideal A) [p.IsPrime] [IsLocalization.AtPrime O p] {n : ℕ}
    (β : Module.Basis (Fin n) A Ω[A⁄k]) (a : Fin n → A) (hβ : ∀ i, β i = D k A (a i)) :
    (∀ o : O, ∃ c : Fin n → O, D k K (algebraMap O K o) =
        ∑ i, algebraMap O K (c i) • D k K (algebraMap O K (algebraMap A O (a i)))) ∧
      LinearIndependent K fun i => D k K (algebraMap O K (algebraMap A O (a i))) := by
  simp_rw [← IsScalarTower.algebraMap_apply]
  refine ⟨fun o => ?_, ?_⟩
  · obtain ⟨⟨f, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl o
    have hs : algebraMap A K s ≠ 0 := by
      refine (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr fun h => s.2 ?_
      rw [h]; exact p.zero_mem
    set o := IsLocalization.mk' O f s with ho
    have w936555 : algebraMap O K o * algebraMap A K s = algebraMap A K f := by
      rw [IsScalarTower.algebraMap_apply A O K s, IsScalarTower.algebraMap_apply A O K f,
        ← map_mul, ho, IsLocalization.mk'_spec]
    refine ⟨fun i => (algebraMap A O (β.repr (D k A f) i) - o * algebraMap A O
      (β.repr (D k A s) i)) * IsLocalization.mk' O 1 s, ?_⟩
    have hinv : algebraMap O K (IsLocalization.mk' O (1 : A) s) = (algebraMap A K s)⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [IsScalarTower.algebraMap_apply A O K s, ← map_mul, IsLocalization.mk'_spec, map_one,
        map_one]
    have hf := w994500 (K := K) β a hβ f
    have w599326 := w994500 (K := K) β a hβ s
    rw [← w936555, Derivation.leibniz] at hf
    have key : algebraMap A K s • D k K (algebraMap O K o) =
        ∑ i, (algebraMap A K (β.repr (D k A f) i) - algebraMap O K o *
          algebraMap A K (β.repr (D k A s) i)) • D k K (algebraMap A K (a i)) := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, ← w599326]
      rw [← hf]; abel
    have hc : ∀ i, algebraMap O K ((algebraMap A O (β.repr (D k A f) i) - o * algebraMap A O
        (β.repr (D k A s) i)) * IsLocalization.mk' O 1 s) = (algebraMap A K s)⁻¹ *
        (algebraMap A K (β.repr (D k A f) i) - algebraMap O K o *
          algebraMap A K (β.repr (D k A s) i)) := fun i => by
      rw [map_mul, hinv, map_sub, map_mul, ← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply, mul_comm]
    simp_rw [hc, mul_smul, ← Finset.smul_sum, ← key, smul_smul, inv_mul_cancel₀ hs, one_smul]
    rfl
  · have := (β.linearIndependent.of_isLocalizedModule K (nonZeroDivisors A) (map k k A K))
    convert this using 1
    ext i
    simp [hβ, map_D]

private theorem w079887 {k : Type} [Field k] {U : (Spec (CommRingCat.of k)).Opens}
    {y : Spec (CommRingCat.of k)} (hy : y ∈ U) : U = ⊤ := by
  refine top_unique fun z _ => ?_
  rwa [Subsingleton.elim z y]

private theorem w098690 {k : Type} [Field k] (V : w667230 k) (x : V.X) :
    ∃ b : Fin V.dim → V.X.presheaf.stalk x,
      (∀ a : V.X.presheaf.stalk x, ∃ c : Fin V.dim → V.X.presheaf.stalk x,
        D k V.K (algebraMap _ V.K a) =
          ∑ i, algebraMap _ V.K (c i) • D k V.K (algebraMap _ V.K (b i))) ∧
      LinearIndependent V.K fun i => D k V.K (algebraMap _ V.K (b i)) := by
  obtain ⟨U, -, W, hW, hx, e, w387345⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := V.dim)
      (f := V.toBase) x
  obtain rfl := w079887 (e hx)
  let φ : k →+* Γ(V.X, W) :=
    (V.toBase.appLE ⊤ W e).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  have hφ : φ.IsStandardSmoothOfRelativeDimension V.dim :=
    (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := V.dim)).right _
      (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv w387345
  let := φ.toAlgebra
  have w480449 : Algebra.IsStandardSmoothOfRelativeDimension V.dim k Γ(V.X, W) := hφ
  have : Nonempty W := ⟨⟨x, hx⟩⟩
  have : IsScalarTower k Γ(V.X, W) V.K := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    rw [V.algebraMap_eq, RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra]
    simp only [φ, Scheme.Hom.appLE, Scheme.germToFunctionField]
    rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp]
    congr 1
    simp only [Scheme.Hom.appTop, Category.assoc, TopCat.Presheaf.germ_res]
    rfl
  have := functionField_isFractionRing_of_isAffineOpen V.X W hW
  let := TopCat.Presheaf.algebra_section_stalk V.X.presheaf (⟨x, hx⟩ : W)
  have := functionField_isScalarTower V.X W ⟨x, hx⟩
  have := hW.isLocalization_stalk ⟨x, hx⟩
  obtain ⟨ι, σ, _, _, P, hP⟩ := w480449.out
  have hcard : Cardinal.mk ((Set.range P.map)ᶜ : Set ι) = Cardinal.mk (Fin V.dim) := by
    rw [Cardinal.mk_fin, P.basisKaehler.mk_eq_rank'', P.rank_kaehlerDifferential, hP]
  obtain ⟨eqv⟩ := Cardinal.eq.mp hcard
  have hβ : ∀ i, P.basisKaehler.reindex eqv i = D k _ (P.val (eqv.symm i)) := fun i => by simp
  obtain ⟨h₁, h₂⟩ := w538060 (O := V.X.presheaf.stalk x)
    (K := V.K) (hW.primeIdealOf ⟨x, hx⟩).asIdeal _ _ hβ
  exact ⟨fun i => algebraMap Γ(V.X, W) _ (P.val (eqv.symm i)), h₁, h₂⟩

end w103097

open w103097

theorem w496060 : w103097 := by
  intro w045178 k _ V U s t x ht hx
  obtain ⟨b, hb₁, hb₂⟩ := w098690 V x
  have hreg : ∀ f ∈ Algebra.adjoin k (Set.range t), w078076 x f :=
    fun f hf => (ht f).2 hf x hx
  have w525770 : ∀ j, w078076 x (t j) := fun j => hreg _ (Algebra.subset_adjoin ⟨j, rfl⟩)
  choose τ hτ using w525770
  choose M hM using fun j => hb₁ (τ j)
  have hN : ∀ i, ∃ c : Fin s → V.X.presheaf.stalk x,
      D k V.K (algebraMap _ V.K (b i)) = ∑ j, algebraMap _ V.K (c j) • D k V.K (t j) := by
    intro i
    set g := algebraMap (V.X.presheaf.stalk x) V.K (b i) with hg
    obtain ⟨α, β, hαβ, hβ, hb⟩ := w045178 k V U x g hx ⟨b i, rfl⟩
    obtain ⟨w903241, w165561, w202556⟩ := w444226 t ((ht α).1 fun y hy => (hαβ y hy).1)
    obtain ⟨w720465, w312361, w509188⟩ := w444226 t ((ht β).1 fun y hy => (hαβ y hy).2)
    have hc : ∀ j, w078076 x (β⁻¹ * (w903241 j - g * w720465 j)) := fun j =>
      (w461946 x).mul_mem hβ.2.2 ((w461946 x).sub_mem (hreg _ (w165561 j))
        ((w461946 x).mul_mem ⟨b i, rfl⟩ (hreg _ (w312361 j))))
    choose c hc using hc
    refine ⟨c, ?_⟩
    have hL : β • D k V.K g = D k V.K α - g • D k V.K β := by
      rw [← hb, Derivation.leibniz]; abel
    have hD : D k V.K g = β⁻¹ • (D k V.K α - g • D k V.K β) := by
      rw [← hL, smul_smul, inv_mul_cancel₀ hβ.1, one_smul]
    simp_rw [hD, hc, w202556, w509188, Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib, ← sub_smul,
      Finset.smul_sum, smul_smul]
  choose N hN using hN
  obtain ⟨I, B, hli, hB⟩ := w911203 (algebraMap (V.X.presheaf.stalk x) V.K)
    (w860346 x) hb₂ M N (fun j => by simpa only [hτ] using hM j) hN
  refine ⟨I, hli, fun f ⟨o, ho⟩ => ?_⟩
  obtain ⟨c, hc⟩ := hb₁ o
  refine ⟨fun l => algebraMap _ V.K (∑ i, c i * B i l), fun l => ⟨_, rfl⟩, ?_⟩
  rw [← ho, hc]
  simp_rw [hB, Finset.smul_sum, smul_smul, ← map_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← map_sum]

end w439130.v875870
