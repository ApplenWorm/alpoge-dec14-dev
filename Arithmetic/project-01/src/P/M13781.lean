import P.M18148

set_option autoImplicit false

noncomputable section

open MvPolynomial w341306 Set Matrix

namespace w675311.E.w447294
variable {k L ι J : Type} [Field k] [Field L] [Algebra k L]

theorem v532100 (S : Submodule k L) [Infinite k] (p : Polynomial L) {u : Polynomial k} (u0 : u ≠ 0)
    (h : ∀ t, u.eval t ≠ 0 → p.eval (algebraMap k L t) ∈ S) : p.eval 0 ∈ S := by
  by_contra n
  obtain ⟨π, a, b⟩ := S.exists_le_ker_of_notMem n
  have e : ∀ t, (∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.monomial i (π (p.coeff i))).eval t = π (p.eval (algebraMap k L t)) := fun t => by
    rw [p.eval_eq_sum_range, map_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_monomial, ← map_pow, mul_comm (p.coeff i), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  generalize (∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.monomial i (π (p.coeff i))) = f at e
  have z := (mul_eq_zero.1 (Polynomial.funext (p := u * f) (q := 0) fun t => by
    rw [Polynomial.eval_mul, Polynomial.eval_zero]
    exact mul_eq_zero.2 (or_iff_not_imp_left.2 fun q => (e t).trans (b (h t q))))).resolve_left u0
  have := e 0
  rw [z, map_zero] at this
  exact a (this.symm.trans Polynomial.eval_zero)

theorem w387345 {d : ℕ} {F : MvPolynomial ι k} (h : F.IsHomogeneous d) (c : L) (x : ι → L) : aeval (fun i => c * x i) F = c ^ d * aeval x F := by
  rw [F.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α m => ?_
  simp only [aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← h.degree_eq_sum_deg_support m]
  ring

theorem int [Fintype ι] {d : ℕ} {F : J → MvPolynomial ι k} (h : ∀ j, (F j).IsHomogeneous d) {η : ι → L} (z : ∀ j, aeval η (F j) = 0) (T : Set ι)
    (n : ∀ (K : Type) [Field K] (φ : k →+* K) (x : ι → K), (∀ j, eval₂ φ x (F j) = 0) → (∀ i ∈ T, x i = 0) → x = 0) (i : ι) :
    IsIntegral (Algebra.adjoin k (η '' T)) (η i) := by
  have e := iInf_valuationSubring_superset (s := ((Algebra.adjoin k (η '' T)).toSubring : Set L))
  rw [Subring.closure_eq] at e
  refine e.le (Subring.mem_iInf.2 fun ⟨V, v⟩ => by_contra fun q => ?_)
  obtain ⟨l, -, m⟩ := Finset.exists_max_image Finset.univ (fun j => V.valuation (η j)) ⟨i, Finset.mem_univ i⟩
  have p : 1 < V.valuation (η l) := (not_le.1 (mt (V.valuation_le_one_iff _).1 q)).trans_le (m i (Finset.mem_univ i))
  have p0 := zero_lt_one.trans p
  let y : ι → V := fun j => ⟨(η l)⁻¹ * η j, (V.valuation_le_one_iff _).1 (by
    rw [map_mul, map_inv₀]
    exact (inv_mul_le_one₀ p0).2 (m j (Finset.mem_univ j)))⟩
  let φ : k →+* V := (algebraMap k L).codRestrict V fun c => v (Subalgebra.algebraMap_mem _ c)
  have := congrFun (n _ ((IsLocalRing.residue V).comp φ) (IsLocalRing.residue V ∘ y) (fun j => by
    have : eval₂ φ y (F j) = 0 := Subtype.ext ((eval₂_comp_left V.subtype φ y (F j)).trans ((w387345 (h j) _ η).trans (by rw [z, mul_zero]; rfl)))
    rw [← eval₂_comp_left, this, map_zero]) fun j t => (IsLocalRing.residue_eq_zero_iff _).2 ((V.valuation_lt_one_iff _).2 (by
      change V.valuation ((η l)⁻¹ * η j) < 1
      rw [map_mul, map_inv₀]
      exact (inv_mul_lt_one₀ p0).2 (((V.valuation_le_one_iff _).2 (v (Algebra.subset_adjoin ⟨j, t, rfl⟩))).trans_lt p)))) l
  rw [Function.comp_apply, show y l = 1 from Subtype.ext (inv_mul_cancel₀ ((map_ne_zero _).1 p0.ne')), map_one] at this
  exact one_ne_zero this

theorem v113546 [Fintype ι] (D : Derivation k L L) (x : ι → L) (f : MvPolynomial ι k) : D (aeval x f) = ∑ i, aeval x (pderiv i f) * D (x i) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g a b => simp [a, b, add_mul, Finset.sum_add_distrib]
  | mul_X f j a => simp [a, add_mul, Finset.sum_add_distrib, Pi.single_apply, Finset.mul_sum, mul_assoc, apply_ite]

def ev (x : ι → L) : Derivation k L L →ₗ[L] ι → L := ⟨⟨fun D i => D (x i), fun _ _ => rfl⟩, fun _ _ => rfl⟩
section
variable [CharZero k] (w015032 : w752521)
include w015032
theorem w766155 {x : ι → L} (h : ∀ y : L, IsAlgebraic (IntermediateField.adjoin k (range x)) y) : Function.Injective (ev (k := k) x) :=
  (injective_iff_map_eq_zero _).2 fun D z => Derivation.ext fun y => ((w015032 k L).1 _ y).1 (h y) D (forall_mem_range.2 (congrFun z))
theorem v255836 [Fintype ι] {x : ι → L} (h : ∀ y : L, IsAlgebraic (IntermediateField.adjoin k (range x)) y)
    (r : Module.finrank L (Derivation k L L) = Fintype.card ι) : AlgebraicIndependent k x := by
  classical
  have := Module.Finite.of_injective _ (w766155 w015032 h)
  refine algebraicIndependent_of_finite_type' (algebraMap k L).injective fun t _ _ i n a => ?_
  obtain ⟨D, e⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [r])).1 (w766155 w015032 h) (Pi.single i 1)
  refine one_ne_zero (((congrFun e i).trans (Pi.single_eq_same _ _)).symm.trans (((w015032 k L).1 _ _).1 (IntermediateField.isAlgebraic_adjoin_iff.2 a) D ?_))
  rintro _ ⟨j, m, rfl⟩
  exact (congrFun e j).trans (Pi.single_eq_of_ne (ne_of_mem_of_not_mem m n) _)
theorem v616128 {r : ℕ} (h : Module.finrank L (Derivation k L L) = r + 1) (x : Fin (r + 1 + 1) → L) : ¬ AlgebraicIndependent k x := fun i => by
  have := Module.finite_of_finrank_eq_succ h
  obtain ⟨δ, e⟩ := (w015032 k L).2.1 _ x i
  have l : LinearIndependent L δ := .of_comp (ev x) (by
    convert (Pi.basisFun L (Fin (r + 1 + 1))).linearIndependent using 1
    ext a b
    exact (e a b).trans (by simp [Pi.single_apply, eq_comm]))
  simpa [h] using l.fintype_card_le_finrank
theorem v301926 (de : w723644) {N n : ℕ} {ξ : Fin N → L} (top : IntermediateField.adjoin k (range ξ) = ⊤) {I : Ideal (v288669 N k)} (h : ∀ f, aeval ξ f = 0 ↔ f ∈ I)
    {w : Fin (n + 1) → Fin N → L} (f : w012146 I (algebraMap k L) ξ w) : Module.finrank L (Derivation k L L) = n + 1 := by
  have e : LinearMap.range (ev (k := k) ξ) = Submodule.span L (range w) := SetLike.ext' (Eq.trans (Set.ext fun v => ⟨?_, fun t => ?_⟩) f.2.symm)
  · rw [← LinearMap.finrank_range_of_inj (w766155 w015032 fun y => isAlgebraic_algebraMap (⟨y, top.ge trivial⟩ : IntermediateField.adjoin k (range ξ))), e,
      finrank_span_eq_card f.1, Fintype.card_fin]
  · rintro ⟨D, rfl⟩ g m
    exact (v113546 D ξ g).symm.trans (by rw [(h g).2 m, map_zero])
  · exact (de N k L ξ v top fun g z => t g ((h g).1 z)).imp fun D q => funext q
end

variable {N c r : ℕ}
theorem w079847 {A K : Type} [CommRing A] [CommRing K] (φ : A →+* K) (g : Matrix (Fin N) (Fin N) A) (x : Fin N → K) (F : v288669 N A) :
    eval₂ φ x (subst g F) = eval₂ φ (g.map φ *ᵥ x) F ∧ ∀ j, eval₂ φ x (pderiv j (subst g F)) = ∑ i, φ (g i j) * eval₂ φ (g.map φ *ᵥ x) (pderiv i F) := by
  unfold subst
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add f f' a b => exact ⟨by rw [map_add, eval₂_add, eval₂_add, a.1, b.1], fun j => by simp only [map_add, eval₂_add, a.2, b.2, mul_add, Finset.sum_add_distrib]⟩
  | mul_X f i a =>
    have e : eval₂ φ x (∑ j, C (g i j) * X j) = (g.map φ *ᵥ x) i := by simp [eval₂_sum, mulVec, dotProduct]
    have e' : ∀ j, pderiv j (∑ j, C (g i j) * X j : v288669 N A) = C (g i j) := fun j => by simp [Pi.single_apply]
    refine ⟨by rw [map_mul, aeval_X, eval₂_mul, eval₂_mul, a.1, e, eval₂_X], fun j => ?_⟩
    rw [map_mul, aeval_X, Derivation.leibniz, e', smul_eq_mul, smul_eq_mul, eval₂_add, eval₂_mul, eval₂_mul, a.1, a.2, e, eval₂_C]
    simp [mul_add, Finset.sum_add_distrib, Pi.single_apply, Finset.mul_sum, apply_ite, mul_comm, mul_left_comm]

theorem v569334 (l : Fin r → v288669 N k) (h : ∀ i, (l i).IsHomogeneous 1) (κ : Fin (N - r) → Fin N) : ∃ g : Matrix (Fin N) (Fin N) k, ∀ (K : Type) [Field K] (φ : k →+* K) (x : Fin N → K),
    (∀ i, eval₂ φ (g.map φ *ᵥ x) (l i) = 0) ∧ (g.map φ *ᵥ x = 0 → ∀ a, x (κ a) = 0) := by
  have sp : ∀ i, ∃ m : Fin N → k, ∑ j, m j • (X j : v288669 N k) = l i := fun i => by
    rw [← Submodule.mem_span_range_iff_exists_fun, ← homogeneousSubmodule_one_eq_span_X]
    exact h i
  choose M e using sp
  obtain ⟨W, i, z⟩ : ∃ W : Fin (N - r) → Fin N → k, LinearIndependent k W ∧ ∀ a b, ∑ j, M b j * W a j = 0 := by
    obtain ⟨W, i⟩ := exists_linearIndependent_of_le_finrank (R := k) (M := LinearMap.ker (Matrix.of M).mulVecLin) (n := N - r) (by
      have a := (Matrix.of M).mulVecLin.finrank_range_add_finrank_ker
      have b := (LinearMap.range (Matrix.of M).mulVecLin).finrank_le
      rw [Module.finrank_fin_fun] at a b
      omega)
    exact ⟨_, i.map' _ (Submodule.ker_subtype _), fun a b => congrFun (LinearMap.mem_ker.1 (W a).2) b⟩
  refine ⟨Matrix.of fun i j => ∑ a, if κ a = j then W a i else 0, fun K _ φ x => ?_⟩
  have q : (Matrix.of fun i j => ∑ a, if κ a = j then W a i else 0).map φ *ᵥ x = ∑ a, x (κ a) • (φ ∘ W a) := funext fun i => by
    simp only [mulVec, dotProduct, map_apply, of_apply, map_sum, Finset.sum_mul, apply_ite φ, map_zero, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp [mul_comm]
  rw [q]
  let _ := φ.toAlgebra
  have i' : LinearIndependent K fun a => φ ∘ W a := (linearIndependent_algebraMap_comp_iff (R := k) (S := K)).2 i
  refine ⟨fun b => ?_, Fintype.linearIndependent_iff.1 i' fun a => x (κ a)⟩
  have z' : ∀ a, ∑ j, φ (M b j) * φ (W a j) = 0 := fun a => by simpa only [map_sum, map_mul, map_zero] using congrArg φ (z a b)
  rw [← e b]
  simp only [eval₂_sum, smul_eq_C_mul, eval₂_mul, eval₂_C, eval₂_X, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [← mul_zero (x (κ a)), ← z' a, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem v179057 (g : Matrix (Fin N) (Fin N) k) (x : Fin N → L) : Algebra.adjoin k (range (g.map (algebraMap k L) *ᵥ x)) ≤ Algebra.adjoin k (range x) :=
  Algebra.adjoin_le (range_subset_iff.2 fun i => show ∑ j, algebraMap k L (g i j) * x j ∈ Algebra.adjoin k (range x) from sum_mem fun j _ => mul_mem (Subalgebra.algebraMap_mem _ (g i j)) (Algebra.subset_adjoin (mem_range_self j)))

theorem w482381 (o : v119115) [Fintype J] {d : ℕ} {G : J → v288669 N k} (hG : ∀ j, (G j).IsHomogeneous d) {ξ : Fin N → L} (z : ∀ j, aeval ξ (G j) = 0)
    (l : Fin r → v288669 N k) (h : ∀ i, (l i).IsHomogeneous 1) (nz : ∀ (K : Type) [Field K] (φ : k →+* K) x, w662836 (gen G) φ x → ∃ i, eval₂ φ x (l i) ≠ 0)
    (μ : Fin (N - r) → J) (κ : Fin (N - r) → Fin N) : ∃ (p : Polynomial L) (u : Polynomial k), u ≠ 0 ∧ p.eval 0 = aeval ξ (v015178 G μ κ) ∧ ∀ t, u.eval t ≠ 0 →
      ∃ (η : Fin N → L) (H : Fin (N - r) → v288669 N k), Algebra.adjoin k (range η) = Algebra.adjoin k (range ξ) ∧ (∀ j, aeval η (H j) = 0) ∧
        (∀ i, IsIntegral (Algebra.adjoin k (η '' (range κ)ᶜ)) (η i)) ∧ aeval η (v015178 H id κ) = p.eval (algebraMap k L t) := by
  classical
  obtain ⟨g₁, hg⟩ := v569334 l h κ
  obtain ⟨g, w586492, g1⟩ : ∃ g : Matrix (Fin N) (Fin N) (Polynomial k), g.map (Polynomial.evalRingHom 0) = 1 ∧ g.map (Polynomial.evalRingHom 1) = g₁ :=
    ⟨Matrix.of fun i j => Polynomial.C ((1 : Matrix _ _ k) i j) + Polynomial.X * Polynomial.C ((g₁ - 1) i j), by ext; simp, by ext; simp⟩
  have e : ∀ (t : k) (K : Type) [Field K] (φ : k →+* K) x j, eval₂ (φ.comp (Polynomial.evalRingHom t)) x (subst g (map Polynomial.C (G j))) =
      eval₂ φ ((g.map (Polynomial.evalRingHom t)).map φ *ᵥ x) (G j) := fun t K _ φ x j => by
    rw [(w079847 _ _ _ _).1, eval₂_map]
    congr 1
    exact RingHom.ext fun a => congrArg φ Polynomial.eval_C
  obtain ⟨u, m, u1, hu⟩ := o.w721993 N (Polynomial k) (J ⊕ {i // i ∉ range κ}) k (Sum.elim (fun j => subst g (map Polynomial.C (G j))) fun i => X i.1)
    (Sum.elim (fun _ => d) fun _ => 1) (Polynomial.evalRingHom 1) (Sum.forall.2 ⟨fun j => (o.subst N _ _).2.2.1 g d ((hG j).map _), fun i => isHomogeneous_X _ _⟩) fun K _ φ x q => by
      refine (nz K φ (g₁.map φ *ᵥ x) (((o.gen N k J G).1 K φ _).1.2 ⟨fun t => q.1 (funext fun i => ?_), fun j => ?_⟩)).elim fun i n => n ((hg K φ x).1 i)
      · by_cases s : i ∈ range κ
        · obtain ⟨a, rfl⟩ := s
          exact (hg K φ x).2 t a
        · exact (eval₂_X _ x i).symm.trans (q.2 _ (Ideal.subset_span ⟨.inr ⟨i, s⟩, rfl⟩))
      · rw [← g1, ← e]
        exact q.2 _ (Ideal.subset_span ⟨.inl j, rfl⟩)
  have dt : ∀ t, g.det.eval t = (g.map (Polynomial.evalRingHom t)).det := fun t => (Polynomial.evalRingHom t).map_det g
  obtain ⟨p, hp⟩ : ∃ p : Polynomial L, ∀ t, p.eval (algebraMap k L t) =
      (Matrix.of fun a b => ∑ i, algebraMap k L (g.map (Polynomial.evalRingHom t) i (κ b)) * aeval ξ (pderiv i (G (μ a)))).det :=
    ⟨(Matrix.of fun a b => ∑ i, (g i (κ b)).map (algebraMap k L) * Polynomial.C (aeval ξ (pderiv i (G (μ a))))).det, fun t => by
      rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
      congr 1
      ext
      simp only [RingHom.mapMatrix_apply, map_apply, of_apply, Polynomial.coe_evalRingHom, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map_apply]⟩
  refine ⟨p, u * g.det, mul_ne_zero (fun q => u1 (q ▸ map_zero _)) fun q => by simpa [q] using (dt 0).trans (congrArg det w586492), ?_, fun t n => ?_⟩
  · rw [← map_zero (algebraMap k L), hp, w586492, v015178, AlgHom.map_det]
    congr 1
    ext
    simp [Matrix.one_apply]
  rw [Polynomial.eval_mul, mul_ne_zero_iff, dt] at n
  have w368920 := e t
  rw [hp]
  generalize g.map (Polynomial.evalRingHom t) = a at n w368920
  have s : a.map (algebraMap k L) *ᵥ (a⁻¹.map (algebraMap k L) *ᵥ ξ) = ξ := by
    rw [mulVec_mulVec, ← Matrix.map_mul, mul_nonsing_inv _ n.2.isUnit, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
  have s' := v179057 a⁻¹ ξ
  generalize a⁻¹.map (algebraMap k L) *ᵥ ξ = η at s s'
  subst s
  have y : ∀ j, aeval η (subst a (G j)) = 0 := fun j => (w079847 _ a η _).1.trans (z j)
  refine ⟨η, fun j => subst a (G (μ j)), le_antisymm s' (v179057 a η), fun j => y _,
    int (fun j => (o.subst N _ _).2.2.1 a d (hG j)) y _ fun K _ φ x q q' => funext fun i => ?_, ?_⟩
  · have := RingHom.mem_ker.1 ((Ideal.span_le (I := RingHom.ker (eval₂Hom (φ.comp (Polynomial.evalRingHom t)) x))).2 (by
      rintro _ ⟨j | j, rfl⟩
      · exact RingHom.mem_ker.2 ((w368920 K φ x j).trans ((w079847 φ a x _).1.symm.trans (q j)))
      · exact RingHom.mem_ker.2 ((eval₂_X _ x j.1).trans (q' j j.2))) (hu i))
    rw [map_mul, map_pow, eval₂Hom_C, eval₂Hom_X'] at this
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.1 this).resolve_left ((map_ne_zero φ).2 n.1))
  · rw [v015178, AlgHom.map_det]
    congr 1
    ext i j
    exact (w079847 (algebraMap k L) a η _).2 _

end w675311.E.w447294
