import P.M35042
import P.M08067
set_option autoImplicit false

noncomputable section

open MvPolynomial w341306 w341306.w959108 Matrix IntermediateField

namespace w675311.B.w930921
section
variable {k E R ι : Type} [Field k] [Field E] [Field R] [Algebra E R]

theorem w542906 {U : Set R} {a : R} (h : a ∈ adjoin E U) : ∃ T : Set E, T.Finite ∧ ∀ F : Subfield R, U ⊆ F → (∀ t ∈ T, algebraMap E R t ∈ F) → a ∈ F := by
  induction h using adjoin_induction with
  | mem x hx => exact ⟨∅, Set.finite_empty, fun F u _ => u hx⟩
  | algebraMap x => exact ⟨{x}, Set.finite_singleton x, fun F _ v => v x rfl⟩
  | inv x _ u => exact u.imp fun T h => ⟨h.1, fun F u v => inv_mem (h.2 F u v)⟩
  | add x y _ _ u v =>
    obtain ⟨T, a, b⟩ := u
    obtain ⟨T', a', b'⟩ := v
    exact ⟨T ∪ T', a.union a', fun F u v => add_mem (b F u fun t m => v t (.inl m)) (b' F u fun t m => v t (.inr m))⟩
  | mul x y _ _ u v =>
    obtain ⟨T, a, b⟩ := u
    obtain ⟨T', a', b'⟩ := v
    exact ⟨T ∪ T', a.union a', fun F u v => mul_mem (b F u fun t m => v t (.inl m)) (b' F u fun t m => v t (.inr m))⟩

variable [Algebra k E] [Algebra k R] [IsScalarTower k E R]
theorem w281695 {w : ι → R} (h : ∀ f : MvPolynomial ι E, aeval w f = 0 → f ∈ Ideal.span (map (algebraMap k E) '' {g | aeval w g = 0})) {c : E}
    (m : algebraMap E R c ∈ adjoin k (Set.range w)) : ∃ a, algebraMap k E a = c := by
  classical
  obtain ⟨π, hπ⟩ := (Algebra.linearMap k E).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap k E).injective)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : MvPolynomial ι E →+ MvPolynomial ι k, ∀ f α, (Φ f).coeff α = π (f.coeff α) :=
    ⟨⟨⟨AddMonoidAlgebra.map π.toAddMonoidHom, by simp⟩, fun f g => MvPolynomial.ext _ _ fun α => by simp⟩, fun f α => by simp⟩
  have p1 : ∀ g f, Φ (map (algebraMap k E) g * f) = g * Φ f := fun g f => MvPolynomial.ext _ _ fun α => by
    simp only [hΦ, coeff_mul, coeff_map, map_sum, ← Algebra.smul_def, map_smul, smul_eq_mul]
  have p2 : ∀ a, Φ (C a) = C (π a) := fun a => MvPolynomial.ext _ _ fun α => by rw [hΦ, coeff_C, coeff_C, apply_ite π, map_zero]
  have w042049 : ∀ f ∈ Ideal.span (map (algebraMap k E) '' {g | aeval w g = 0}), ∀ g, aeval w (Φ (f * g)) = 0 := fun f m => by
    induction m using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨x, m, rfl⟩ := hx
      exact fun g => by rw [p1, map_mul, m, zero_mul]
    | zero => simp
    | add x y _ _ u v => exact fun g => by rw [add_mul, map_add, map_add, u, v, add_zero]
    | smul c x _ u => exact fun g => by rw [smul_eq_mul, mul_comm c, mul_assoc]; exact u _
  obtain ⟨r, s, e⟩ := (mem_adjoin_range_iff k w _).1 m
  by_cases z : aeval w s = 0
  · rw [z, div_zero, map_eq_zero] at e
    exact ⟨0, (map_zero _).trans e.symm⟩
  have := w042049 _ (h (map (algebraMap k E) r * C 1 - map (algebraMap k E) s * C c) (by simp [aeval_map_algebraMap, e, mul_div_cancel₀ _ z])) 1
  rw [mul_one, map_sub, p1, p1, p2, p2, show π 1 = 1 by simpa using LinearMap.congr_fun hπ 1] at this
  refine ⟨π c, (algebraMap E R).injective ?_⟩
  rw [e, ← IsScalarTower.algebraMap_apply, eq_div_iff z, mul_comm]
  exact (sub_eq_zero.1 (by simpa using this)).symm

theorem v452872 (k : Type) [Field k] [Algebra k E] [IsAlgClosed E] {H : Type} [Finite H] {N : ℕ} (x : H → Fin N → R) (hx : ∀ h, adjoin E {w | ∃ i j, w = x h i / x h j} = ⊤)
    {T : Set E} (hT : T.Finite) : ∃ (E₀ : IntermediateField k E) (R₀ : IntermediateField E₀ R) (x₀ : H → Fin N → R₀), E₀.FG ∧ T ⊆ E₀ ∧ (∀ h i, (x₀ h i : R) = x h i) ∧
      w803620.v775441 E₀ R₀ ∧ ∀ h, adjoin E₀ {w | ∃ i j, w = x₀ h i / x₀ h j} = ⊤ := by
  classical
  choose S s1 s2 using fun u : H × H × Fin N => w542906 ((hx u.1).ge (mem_top (x := x u.2.1 u.2.2)))
  obtain ⟨g, hg⟩ := IsNoetherian.noetherian (RingHom.ker (aeval (R := E) fun u : H × Fin N => x u.1 u.2))
  obtain ⟨E₀, fg, t1, t2, w823203⟩ : ∃ E₀ : IntermediateField k E, E₀.FG ∧ T ⊆ E₀ ∧ (∀ u, S u ⊆ E₀) ∧ ∀ f ∈ g, ↑f.coeffs ⊆ (E₀ : Set E) :=
    ⟨adjoin k (T ∪ ((⋃ u, S u) ∪ g.biUnion coeffs)), fg_adjoin_of_finite (hT.union ((Set.finite_iUnion s1).union (Finset.finite_toSet _))),
      fun t m => subset_adjoin _ _ (.inl m), fun u t m => subset_adjoin _ _ (.inr (.inl (Set.mem_iUnion.2 ⟨u, m⟩))),
      fun f m t n => subset_adjoin _ _ (.inr (.inr (Finset.mem_biUnion.2 ⟨f, m, n⟩)))⟩
  refine ⟨E₀, adjoin E₀ (Set.range fun u : H × Fin N => x u.1 u.2), fun h i => ⟨x h i, subset_adjoin _ _ ⟨(h, i), rfl⟩⟩, fg, t1, fun _ _ => rfl, fun a ha => ?_, fun h => ?_⟩
  · obtain ⟨c, e⟩ : ∃ c, algebraMap E R c = a := by
      have := ((ha.algHom (IntermediateField.val _)).tower_top E).isIntegral
      exact minpoly.mem_range_of_degree_eq_one E _ (IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible this))
    obtain ⟨b, rfl⟩ := w281695 (k := E₀) (fun f m => Ideal.span_mono (fun q n => by
      obtain ⟨q, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap E₀ E)).2 fun t u => ⟨⟨t, w823203 q n u⟩, rfl⟩
      exact ⟨q, (aeval_map_algebraMap E _ q).symm.trans (hg.le (Ideal.subset_span n)), rfl⟩) (hg.ge m)) (e ▸ a.2)
    exact mem_bot.2 ⟨b, Subtype.ext e⟩
  · refine map_injective (IntermediateField.val _) (le_antisymm (map_mono _ le_top) ?_)
    rw [← AlgHom.fieldRange_eq_map, fieldRange_val, adjoin_le_iff, Set.range_subset_iff]
    intro u
    rw [SetLike.mem_coe, ← mem_toSubfield]
    refine s2 (h, u) _ ?_ fun t m => IntermediateField.algebraMap_mem _ (⟨t, t2 _ m⟩ : E₀)
    rintro _ ⟨i, j, rfl⟩
    exact ⟨_, subset_adjoin _ _ ⟨i, j, rfl⟩, rfl⟩

theorem v957260 [Algebra.IsAlgebraic k E] (F : IntermediateField k R) (h : adjoin E (F : Set R) = ⊤) : Algebra.trdeg E R = Algebra.trdeg k F := by
  have : Algebra.IsAlgebraic F R := ⟨fun a => by
    obtain ⟨T, -, e⟩ := w542906 (h.ge (mem_top (x := a)))
    exact mem_algebraicClosure_iff.1 (e (algebraicClosure F R).toSubfield (fun y m => (algebraicClosure F R).algebraMap_mem ⟨y, m⟩)
      fun t _ => mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic (R := k) t).algebraMap.tower_top F))⟩
  have := (trdeg_add_eq k E (A := R)).trans (trdeg_add_eq k F).symm
  rwa [trdeg_eq_zero, trdeg_eq_zero (R := F), zero_add, add_zero] at this

theorem w825663 (w015032 : w752521) [CharZero k] {q : ℕ} {x : Fin q → E} (b : IsTranscendenceBasis k x) (D : Derivation k R R) (h : ∀ a, D (algebraMap E R (x a)) = 0) (y : E) :
    D (algebraMap E R y) = 0 := by
  obtain ⟨δ, hδ⟩ := (w015032 k E).2.1 q x b.1
  simp only [((w015032 k R).2.2 E).2 q x δ b hδ D y, h, mul_zero, Finset.sum_const_zero]
end

theorem w884758 {R : Type} [Field R] [CharZero R] {S : Set R} {y : R} (h : IsAlgebraic (adjoin ℚ S) y) : IsAlgebraic (Subring.closure S) y := by
  have e : ∀ a, a ∈ adjoin ℚ S ↔ a ∈ Subfield.closure S := fun a =>
    ⟨fun m => (show adjoin ℚ S ≤ (Subfield.closure S).toIntermediateField fun q => SubfieldClass.ratCast_mem _ q from adjoin_le_iff.2 Subfield.subset_closure) m,
      fun m => Subfield.closure_le (t := (adjoin ℚ S).toSubfield).2 (subset_adjoin ℚ S) m⟩
  let _ : Algebra (Subring.closure S) (adjoin ℚ S) := ((Subring.closure S).subtype.codRestrict (adjoin ℚ S) fun a => (e _).2 (Subfield.subring_closure_le S a.2)).toAlgebra
  have : IsScalarTower (Subring.closure S) (adjoin ℚ S) R := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic (Subring.closure S) (adjoin ℚ S) := ⟨fun a => (isAlgebraic_algebraMap_iff (A := R) Subtype.val_injective).1 (by
    obtain ⟨u, hu, v, w573381, z⟩ := Subfield.mem_closure_iff.1 ((e _).1 a.2)
    rw [show algebraMap _ R a = u / v from z.symm, div_eq_mul_inv]
    exact (isAlgebraic_algebraMap (⟨u, hu⟩ : Subring.closure S)).mul (isAlgebraic_algebraMap (⟨v, w573381⟩ : Subring.closure S)).inv)⟩
  exact h.restrictScalars _

theorem w431180 {R : Type} [Field R] [CharZero R] {N : ℕ} (x : Fin N → R) (D : Derivation ℚ R R) (P : v288669 N ℚ) : D (aeval x P) = ∑ i, aeval x (pderiv i P) * D (x i) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, Derivation.map_algebraMap, pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]
  | add P Q u v => simp only [map_add, u, v, add_mul, Finset.sum_add_distrib]
  | mul_X P l u => simp [u, pderiv_X, Pi.single_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, apply_ite (aeval x)]
theorem v113546 {A R : Type} [CommRing A] [Field R] [CharZero R] {N : ℕ} (φ : A →+* R) (x : Fin N → R) (D : Derivation ℚ R R) (P : v288669 N A) (h : ∀ α, D (φ (P.coeff α)) = 0) :
    D (eval₂ φ x P) = ∑ i, eval₂ φ x (pderiv i P) * D (x i) := by
  have m : ∀ α : Fin N →₀ ℕ, D (eval₂ φ x (monomial α 1)) = ∑ i, eval₂ φ x (pderiv i (monomial α 1)) * D (x i) := fun α => by
    have := w431180 x D (monomial α 1)
    simpa [pderiv_monomial, aeval_monomial, eval₂_monomial] using this
  rw [P.as_sum]
  simp only [eval₂_sum, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← mul_one (P.coeff α), ← C_mul_monomial]
  simp only [eval₂_mul, eval₂_C, Derivation.leibniz, h, m, pderiv_C, smul_eq_mul, mul_zero, add_zero, Finset.mul_sum, mul_assoc]

theorem v563462 {A R : Type} [CommRing A] [Field R] {N d : ℕ} (φ : A →+* R) (x : Fin N → R) (c : R) {P : v288669 N A} (h : P.IsHomogeneous d) : eval₂ φ (c • x) P = c ^ d * eval₂ φ x P := by
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α m => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← h (mem_support_iff.1 m), ← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
  exact mul_left_comm _ _ _

theorem push {E L : Type} [Field E] [Field L] (f : E →+* L) {p m : ℕ} (O : ValuationSubring L) {u : Fin (p + 1) → E} {π : (Fin m → Fin p) → E} {M' M : Matrix (Fin p) (Fin p) E} (h : M' * M = 1)
    (q : ∀ i (I : Fin m → Fin p), u i * w668941 π (fun t => M' (I t)) ∈ O.comap f) :
    M'.map f * M.map f = 1 ∧ ∀ i (I : Fin m → Fin p), f (u i) * w668941 (f ∘ π) (fun t => M'.map f (I t)) ∈ O := by
  refine ⟨(Matrix.map_mul (L := M') (M := M) (f := f)).symm.trans (by rw [h, Matrix.map_one _ f.map_zero f.map_one]), fun i I => ?_⟩
  have := ValuationSubring.mem_comap.1 (q i I)
  rw [map_mul, w668941, map_sum] at this
  simp only [map_mul, map_prod] at this
  exact this

theorem v891008 {L : Type} [Field L] {p m : ℕ} (O : ValuationSubring L) {c : L} {π : (Fin m → Fin p) → L} {M' M : Matrix (Fin p) (Fin p) L} (h : M' * M = 1)
    (q : ∀ I : Fin m → Fin p, c * w668941 π (fun t => M' (I t)) ∈ O) {v : Fin m → Fin p → L} (w573381 : ∀ t b, (v t ᵥ* M) b ∈ O) : c * w668941 π v ∈ O := by
  have e : ∀ t a, v t a = ∑ b, (v t ᵥ* M) b * M' b a := fun t a => by
    change _ = (v t ᵥ* M ᵥ* M') a
    rw [vecMul_vecMul, mul_eq_one_comm.1 h, vecMul_one]
  convert sum_mem fun I (_ : I ∈ Finset.univ) => mul_mem (prod_mem fun t (_ : t ∈ Finset.univ) => w573381 t (I t)) (q I) using 1
  generalize (fun t => v t ᵥ* M) = u at e
  simp only [w668941, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.prod_congr rfl fun t _ => e t (A t), Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun I _ => by rw [Finset.prod_mul_distrib]; ring

theorem w199536 (w015032 : w752521) (w916319 : w826678) {N n d p : ℕ} {E R J : Type} [Field E] [CharZero E] [Field R] [CharZero R] [Algebra E R] [Fintype J] {τ : Fin p → E}
    {G : J → v288669 N E} {x : Fin N → R} (b : IsTranscendenceBasis ℚ τ) (le : w533583 n p E R) (f : w128340 n d 0 0 G) (pt : w037192 G x) (D : Derivation ℚ E E)
    (h : ∀ j α, D ((G j).coeff α) = 0) (y : E) : D y = 0 := by
  obtain ⟨K, w456038, w475049⟩ : ∃ K : IntermediateField ℚ E, (∀ j α, (G j).coeff α ∈ K) ∧ ∀ a : K, D a = 0 :=
    ⟨adjoin ℚ {a | D a = 0}, fun j α => subset_adjoin _ _ (h j α), fun a => ((w015032 ℚ E).1 _ _).1 (isAlgebraic_algebraMap a) D fun _ => id⟩
  obtain ⟨ι, t, ht⟩ := exists_isTranscendenceBasis' ℚ K
  have w465623 := ht.1.map' (f := K.val) Subtype.val_injective
  have : Finite ι := Cardinal.lt_aleph0_iff_finite.1 ((w465623.cardinalMk_le_trdeg.trans_eq b.cardinalMk_eq_trdeg.symm).trans_lt (Cardinal.lt_aleph0_of_finite _))
  obtain ⟨q, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  replace ht := ht.comp_equiv e.symm
  generalize t ∘ e.symm = s at ht
  refine w825663 (R := E) w015032 ((ht.1.map' (f := K.val) Subtype.val_injective).isTranscendenceBasis_of_trdeg_le_of_finite ?_) D (fun a => w475049 (s a)) y
  rw [← b.cardinalMk_eq_trdeg, Cardinal.mk_fin, Cardinal.mk_fin, Nat.cast_le]
  obtain ⟨l, hl⟩ := Function.ne_iff.1 pt.1.1
  obtain ⟨e, γ, c⟩ := f.2.2
  obtain ⟨w, w247127, w187560, w850106⟩ : ∃ w : Fin N → R, w l = 1 ∧ (∀ j, eval₂ (algebraMap E R) w (G j) = 0) ∧ adjoin E (Set.range w) = ⊤ :=
    ⟨(x l)⁻¹ • x, inv_mul_cancel₀ hl, fun j => by rw [v563462 _ _ _ (f.1 j), pt.1.2 _ (Ideal.subset_span ⟨j, rfl⟩), mul_zero], eq_top_iff.2 (pt.2.ge.trans (adjoin_le_iff.2 (by
      rintro _ ⟨i, j, rfl⟩
      rw [← mul_div_mul_left _ _ (inv_ne_zero hl)]
      exact div_mem (subset_adjoin _ _ ⟨i, rfl⟩) (subset_adjoin _ _ ⟨j, rfl⟩))))⟩
  obtain ⟨S, ι, κ, -, u, v⟩ := w916319 N n 0 0 e d E R J (algebraMap E R) G γ l w f.1 c w247127 w187560
  refine le q (K.val ∘ s) ⟨N, w, w ∘ S, w850106, fun i => w884758 (((w015032 ℚ R).1 _ _).2 fun D' z => ?_)⟩
  have w617143 : ∀ i ∉ Set.range κ, D' (w i) = 0 := fun i m => by
    rw [v, not_and_or, not_not, not_not] at m
    rcases m with rfl | ⟨a, rfl⟩
    exacts [w247127 ▸ D'.map_one_eq_zero, z _ (.inr ⟨a, rfl⟩)]
  refine by_contra fun ne => ?_
  obtain ⟨a, rfl⟩ : i ∈ Set.range κ := by_contra fun m => ne (w617143 i m)
  rw [v015178, ← coe_eval₂Hom, RingHom.map_det] at u
  have inj : κ.Injective := fun a b e => by_contra fun o => u.ne_zero (det_zero_of_column_eq o fun r => by simp [e])
  refine ne (congrFun (eq_zero_of_mulVec_eq_zero u.ne_zero (v := fun a => D' (w (κ a))) (funext fun r => ?_)) a)
  have := v113546 (algebraMap E R) w D' (G (ι r)) fun α => w825663 w015032 ht D' (fun a => z _ (.inl ⟨a, rfl⟩)) ⟨_, w456038 _ α⟩
  rw [w187560, map_zero] at this
  exact (Fintype.sum_of_injective κ inj _ _ (fun i m => by rw [w617143 i m, mul_zero]) fun _ => rfl).trans this.symm

theorem w514042 {E L J : Type} [Field E] [Field L] (f : E →+* L) {N : ℕ} (G : J → v288669 N E) (P : MvPolynomial (J × (Fin N →₀ ℕ)) ℤ) : w236494 (w910061 f G) P = f (w236494 G P) :=
  DFunLike.congr_fun (show w236494 (w910061 f G) = f.comp (w236494 G) from ringHom_ext' (RingHom.ext_int _ _) fun u => by simp [w236494, w910061, coeff_map]) P

theorem v651521 (w015032 : w752521) (el : w451000) {N c d p m : ℕ} {K E L J : Type} [Field K] [Field E] [Field L] [CharZero K] [CharZero L] [Algebra w340002 K] [Algebra K E] [Algebra E L] [Fintype J]
    {τ : Fin p → K} {δ : Fin p → Derivation w340002 K K} (tb : IsTranscendenceBasis ℚ τ) (hδ : ∀ a b, δ a (τ b) = if a = b then 1 else 0) {π : (Fin m → Fin p) → K} (O : ValuationSubring L)
    (f : K →+* L) (hf : ∀ a, algebraMap E L (algebraMap K E a) = f a) :
    ((∃ (z : Fin p → K) (M' : Matrix (Fin p) (Fin p) K), M' * (Matrix.of fun a b => δ a (z b) / z b) = 1 ∧ ∀ i (I : Fin m → Fin p), v122109 τ i * w668941 π (fun t => M' (I t)) ∈ O.comap f) →
      ∃ (z : Fin p → L) (M M' : Matrix (Fin p) (Fin p) L), M' * Mᵀ = 1 ∧ (∀ (D : Derivation ℚ L L) b, ∑ a, M b a * D (algebraMap E L (algebraMap K E (τ a))) = D (z b) / z b) ∧
        ∀ i (I : Fin m → Fin p), algebraMap E L (v122109 (fun a => algebraMap K E (τ a)) i) * w668941 (f ∘ π) (fun t => M' (I t)) ∈ O) ∧
    ∀ G : J → v288669 N K, (∀ j, (G j).IsHomogeneous d) → (w206144 c (O.comap f) G → ∃ (α : Fin p → J × (Fin N →₀ ℕ)) (M' : Matrix (Fin p) (Fin p) K),
      M' * (Matrix.of fun a b => δ a ((G (α b).1).coeff (α b).2)) = 1 ∧ ∀ i (I : Fin m → Fin p), v122109 τ i * w668941 π (fun t => M' (I t)) ∈ O.comap f) →
      ∀ D : Fin m → Derivation ℚ L L, w206144 c O (w910061 (algebraMap E L) (w910061 (algebraMap K E) G)) → (∀ t j α, D t (algebraMap E L ((w910061 (algebraMap K E) G j).coeff α)) ∈ O) →
        ∀ i, algebraMap E L (v122109 (fun a => algebraMap K E (τ a)) i) * w668941 (f ∘ π) (fun t a => D t (algebraMap E L (algebraMap K E (τ a)))) ∈ O := by
  let _ := f.toAlgebra
  have rep : ∀ (D : Derivation ℚ L L) x, D (f x) = ∑ a, f (δ a x) * D (f (τ a)) := ((w015032 ℚ L).2.2 K).2 p τ (fun a => (δ a).restrictScalars ℚ) tb hδ
  have b : ∀ G : J → v288669 N K, w910061 (algebraMap E L) (w910061 (algebraMap K E) G) = w910061 f G := fun G => funext fun j => (MvPolynomial.map_map _ _ _).trans (congrArg (MvPolynomial.map · (G j)) (RingHom.ext hf))
  have cf : ∀ (G : J → v288669 N K) j α, (w910061 (algebraMap K E) G j).coeff α = algebraMap K E ((G j).coeff α) := fun G j α => coeff_map _ _ _
  simp only [← w292640, hf, b, cf]
  refine ⟨fun ⟨z, M', w617143, w020316⟩ => ⟨fun b => f (z b), ((Matrix.of fun a b => δ a (z b) / z b).map f)ᵀ, _, (push f O w617143 w020316).1, fun D b => ?_, (push f O w617143 w020316).2⟩, fun G hG k D g hD i => ?_⟩
  · rw [rep D (z b), Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply, map_div₀, div_mul_eq_mul_div]
  · obtain ⟨e⟩ := el N c d J
    obtain ⟨g1, l, g2⟩ := (e.good L O (w910061 f G) fun j => (hG j).map f).1 g
    rw [w514042] at g2
    obtain ⟨α, M', w617143, w020316⟩ := k ((e.good K _ _ hG).2 ⟨fun j α => ValuationSubring.mem_comap.2 (coeff_map f (G j) α ▸ g1 j α), l, w297681 O _ _ g2⟩)
    refine v891008 O (push f O w617143 w020316).1 ((push f O w617143 w020316).2 i) fun t b => ?_
    have := hD t (α b).1 (α b).2
    rw [rep] at this
    simpa only [vecMul, dotProduct, Matrix.map_apply, Matrix.of_apply, mul_comm] using this

theorem v044035 (w015032 : w752521) (w916319 : w826678) (fs : w291412) (w807418 : w803620.w825979) (w628036 : ∀ (K : Type) [Field K] [CharZero K] [Algebra w340002 K] (O : ValuationSubring K), Over ℚ O → Over w340002 O)
    (el : w451000) (co : w470504) (va : w260089) : w884158 := by
  intro N n d p E L R J H _ _ _ _ _ _ _ _ _ _ ⟨h₀⟩ τ G x p0 tb tr gt le hG
  classical
  have : CharZero R := charZero_of_injective_algebraMap (algebraMap E R).injective
  let _ : Algebra w340002 E := (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] E).toRingHom.toAlgebra
  choose T t1 t2 using fun h => fs N n d 0 0 E J (G h) (hG h).1
  obtain ⟨K, F, y, fg, s, hy, ge, top⟩ := v452872 w340002 x (fun h => (hG h).2.2) (T := Set.range τ ∪ ⋃ h, (T h ∪ ⋃ j, (G h j).coeffs))
    ((Set.finite_range τ).union (Set.finite_iUnion fun h => (t1 h).union (Set.finite_iUnion fun j => Finset.finite_toSet _)))
  obtain ⟨τ₀, rfl⟩ : ∃ τ₀ : Fin p → K, (fun a => algebraMap K E (τ₀ a)) = τ := ⟨fun a => ⟨τ a, s (.inl ⟨a, rfl⟩)⟩, rfl⟩
  choose G₀ hG₀ using fun h j => (mem_range_map_iff_coeffs_subset (f := algebraMap K E) (x := G h j)).2 fun t u =>
    ⟨⟨t, s (.inr (Set.mem_iUnion.2 ⟨h, .inr (Set.mem_iUnion.2 ⟨j, u⟩)⟩))⟩, rfl⟩
  have w002935 : ∀ h, w128340 n d 0 0 (G₀ h) := fun h => t2 h K (algebraMap K E) (G₀ h) Subtype.val_injective
    (fun t u => ⟨⟨t, s (.inr (Set.mem_iUnion.2 ⟨h, .inl u⟩))⟩, rfl⟩) (funext (hG₀ h))
  have cf : ∀ h j α, (G h j).coeff α = algebraMap K E ((G₀ h j).coeff α) := fun h j α => by rw [← hG₀, coeff_map]
  have w269002 : IsTranscendenceBasis ℚ τ₀ := IsTranscendenceBasis.of_comp (IsScalarTower.toAlgHom ℚ K E) Subtype.val_injective tb
  have w437151 : IsTranscendenceBasis w340002 τ₀ := (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ w340002).1 w269002
  have al : Algebra.IsAlgebraic K E := by
    have := trdeg_add_eq ℚ K (A := E)
    rw [← tb.cardinalMk_eq_trdeg, ← w269002.cardinalMk_eq_trdeg, Cardinal.mk_fin, add_comm] at this
    exact trdeg_eq_zero_iff.1 ((Cardinal.add_nat_inj p).1 (this.trans (zero_add _).symm))
  have w902116 : adjoin E (F : Set R) = ⊤ := eq_top_iff.2 ((hG h₀).2.2.ge.trans (adjoin.mono _ _ _ (by
    rintro _ ⟨i, j, rfl⟩
    exact div_mem (hy h₀ i ▸ (y h₀ i).2) (hy h₀ j ▸ (y h₀ j).2))))
  have dg := v957260 F w902116
  rw [← Subtype.range_coe (s := (F : Set R))] at w902116
  have w569592 : w803620.v021549 w340002 K := fg_top_iff.2 (essFiniteType_iff.2 fg)
  have w535932 : (⊤ : IntermediateField K F).FG := top h₀ ▸ fg_adjoin_of_finite ((Set.finite_range fun u : Fin N × Fin N => y h₀ u.1 / y h₀ u.2).subset fun _ ⟨i, j, e⟩ => ⟨(i, j), e.symm⟩)
  obtain ⟨δ, hδ⟩ := (w015032 w340002 K).2.1 p τ₀ w437151.1
  have pt : ∀ h, w037192 (G₀ h) (y h) := fun h => ⟨⟨fun z => (hG h).2.1.1 (funext fun i => (hy h i).symm.trans (congrArg Subtype.val (congrFun z i))), fun f m =>
    (show gen (G₀ h) ≤ RingHom.ker (eval₂Hom (algebraMap K F) (y h)) from Ideal.span_le.2 (Set.range_subset_iff.2 fun j => (map_eq_zero F.val).1 (by
      have := (hG h).2.1.2 _ (Ideal.subset_span ⟨j, rfl⟩)
      rw [← hG₀, ← aeval_def, aeval_map_algebraMap, ← funext (hy h)] at this
      exact (comp_aeval_apply (y h) F.val (G₀ h j)).trans this))) m⟩, top h⟩
  obtain ⟨m, π, w837908, c⟩ := co N n d p K F J H τ₀ δ (fun h => G₀ (h.getD h₀)) (fun h => y (h.getD h₀)) ⟨w569592, w437151, hδ⟩ (dg.symm.trans tr) ge
    (w807418 K E R F F.val w535932 ⟨w902116, dg⟩ gt) (va n p K E F R F.val τ₀ w569592 w437151 ge (dg.symm.trans tr) ⟨fun _ => rfl, w902116, dg⟩ le) (fun h => ⟨w002935 _, pt _⟩) p0 fun h D z => by
      obtain ⟨D', e⟩ := ((w015032 w340002 E).2.2 K).1 D
      refine Derivation.ext fun a => (map_eq_zero (algebraMap K E)).1 ((e a).symm.trans ?_)
      exact w199536 w015032 w916319 tb le (hG (h.getD h₀)).1 (hG _).2 (D'.restrictScalars ℚ) (fun j α => by rw [cf]; exact (e _).trans (by rw [z, map_zero])) _
  obtain rfl : (fun h => w910061 (algebraMap K E) (G₀ h)) = G := funext fun h => funext (hG₀ h)
  refine ⟨m, (algebraMap E L).comp (algebraMap K E) ∘ π, fun z => w837908 (funext fun I => (map_eq_zero _).1 (congrFun z I)), fun O hO => ?_⟩
  obtain ⟨c1, c2⟩ := c (O.comap ((algebraMap E L).comp (algebraMap K E))) (w628036 K _ fun a => by
    rw [ValuationSubring.mem_comap, RingHom.map_rat_algebraMap]
    exact hO a)
  obtain ⟨u, v⟩ := v651521 (N := N) (c := N - (n + 1)) (d := d) (E := E) (J := J) (π := π) w015032 el w269002 hδ O ((algebraMap E L).comp (algebraMap K E)) fun _ => rfl
  exact ⟨u c1, fun h => v (G₀ h) (w002935 h).1 (c2 (some h))⟩
end w675311.B.w930921
