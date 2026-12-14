import P.M98056

set_option autoImplicit false
noncomputable section
namespace w399838.Z.w342249
open MvPolynomial Matrix Module
variable {σ κ E : Type} [Fintype σ] [Fintype κ] [Field E] [Algebra E ℂ] {R : ℕ} (w807418 : DenseRange (algebraMap E ℂ)) {t : σ → ℂ}
  (ht : AlgebraicIndependent E t) (n : Fintype.card κ ≤ R) (I : σ → κ)
include w807418 ht n
theorem v537254 {L : Type} [Field L] [Algebra (MvPolynomial σ E) L] [Algebra E L] (K : Type) [Field K] [Algebra (MvPolynomial σ E) K]
    [IsFractionRing (MvPolynomial σ E) K] [Algebra K L] [IsScalarTower (MvPolynomial σ E) K L] [CharZero K] {y : κ → L}
    (hI : ∀ p : MvPolynomial σ E, aeval y (rename I p) = algebraMap _ L p) (top : ∀ z : L, ∃ p q : MvPolynomial κ E, aeval y p / aeval y q = z)
    (Q : κ → Polynomial (MvPolynomial σ E)) (q : ∀ j, Q j ≠ 0 ∧ (Q j).natDegree ≤ R ∧ (∀ i, ((Q j).coeff i).totalDegree ≤ R) ∧
      Polynomial.aeval (y j) (Q j) = 0) {ω : L} {c : ℝ} (g : ∀ τ : L →ₐ[E] ℂ, ‖τ ω‖ ≤ c * (1 + ‖τ ∘ y‖) ^ R) :
    ∃ a b : MvPolynomial κ E, a.totalDegree ≤ (2 * R ^ R + 1) * (R + 1) ^ 4 ∧ b.totalDegree ≤ (2 * R ^ R + 1) * (R + 1) ^ 4 ∧
      aeval y b ≠ 0 ∧ ω * aeval y b = aeval y a := by
  classical
  have w731930 := IsScalarTower.algebraMap_apply (MvPolynomial σ E) K L
  have nz : ∀ {p : MvPolynomial σ E}, p ≠ 0 → algebraMap _ K p ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ K)).2
  have hC : ∀ a : E, algebraMap (MvPolynomial σ E) L (C a) = algebraMap E L a := fun a => by rw [← hI, rename_C, aeval_C]
  have dp : ∀ s : Finset κ, (∏ j ∈ s, (Q j).leadingCoeff).totalDegree ≤ R * R := fun s => (totalDegree_finset_prod _ _).trans
    ((Finset.sum_le_card_nsmul _ _ R fun j _ => (q j).2.2.1 _).trans (Nat.mul_le_mul_right R (s.card_le_univ.trans n)))
  obtain ⟨Δ, d0, d1, d2⟩ : ∃ Δ : MvPolynomial σ E, Δ ≠ 0 ∧ Δ.totalDegree ≤ R * R ∧ ∀ j, w451435 σ E (R * R + R) (algebraMap _ L Δ * y j) :=
    ⟨_, Finset.prod_ne_zero_iff.2 fun j _ => Polynomial.leadingCoeff_ne_zero.2 (q j).1, dp .univ, fun j => by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), map_mul, mul_assoc]; exact (w972652 (dp _)).mul (v485831 (q j).2.2.1 (q j).2.2.2)⟩
  have w726233 := (totalDegree_rename_le I Δ).trans d1
  have w113447 : ∀ k (l : List κ), l.length ≤ k → ∃ p : MvPolynomial κ E, p.totalDegree ≤ (R + 1) ^ 2 * k ∧ w451435 σ E ((R + 1) ^ 2 * k) (aeval y p) ∧
      algebraMap _ L Δ ^ k * (l.map y).prod = aeval y p := fun k => by
    induction k with
    | zero => exact fun l a => ⟨rename I 1, by simp, hI 1 ▸ w972652 (by simp), by simp [List.length_eq_zero_iff.1 (Nat.le_zero.1 a)]⟩
    | succ k h =>
      rintro (_ | ⟨j, l⟩) a
      · obtain ⟨p, a, b, e⟩ := h [] k.zero_le
        exact ⟨rename I Δ * p, (totalDegree_mul _ _).trans (by nlinarith), by rw [map_mul, hI]; exact ((w972652 d1).mul b).up (by nlinarith),
          by rw [map_mul, hI, ← e]; ring⟩
      obtain ⟨p, a, b, e⟩ := h l (Nat.le_of_succ_le_succ a)
      have := totalDegree_mul (rename I Δ) (X j)
      rw [totalDegree_X] at this
      exact ⟨rename I Δ * X j * p, (totalDegree_mul _ _).trans (by nlinarith), by
        rw [map_mul, map_mul, hI, aeval_X]; exact ((d2 j).mul b).up (by nlinarith), by
        rw [map_mul, map_mul, hI, aeval_X, ← e, List.map_cons, List.prod_cons]; ring⟩
  obtain ⟨T, t1, t2, w823203⟩ := box (K := K) (u := y) (R := R) (fun j =>
    have a := (Polynomial.map_ne_zero_iff (IsFractionRing.injective _ K)).2 (q j).1
    have b := (Polynomial.aeval_map_algebraMap K _ _).trans (q j).2.2.2
    ⟨IsAlgebraic.isIntegral ⟨_, a, b⟩, (Polynomial.natDegree_le_of_dvd (minpoly.dvd K _ b) a).trans
      (Polynomial.natDegree_map_le.trans (q j).2.1)⟩) .univ
  have mem : ∀ p : MvPolynomial κ E, aeval y p ∈ Algebra.adjoin K (y '' (Finset.univ : Finset κ)) := fun p => by
    induction p using MvPolynomial.induction_on with
    | C a => rw [aeval_C, ← hC, w731930]; exact Subalgebra.algebraMap_mem _ _
    | add _ _ a b => rw [map_add]; exact add_mem a b
    | mul_X _ j a => rw [map_mul, aeval_X]; exact mul_mem a (Algebra.subset_adjoin ⟨j, by simp, rfl⟩)
  obtain ⟨B, w747348, w583709, w462446⟩ := exists_linearIndependent K (T : Set L)
  have := (T.finite_toSet.subset w747348).fintype
  let b := (Basis.mk w462446 fun z _ => by
    obtain ⟨p, q, rfl⟩ := top z
    rw [Subtype.range_coe, w583709, ← w823203, div_eq_mul_inv]
    exact Subalgebra.mul_mem _ (mem p) ((IsIntegral.of_mem_of_fg _ ⟨T, w823203.symm⟩ _ (mem q)).inv_mem (mem q))).isUnitSMul
      fun _ => (pow_ne_zero ((R + 1) ^ 2) (nz d0)).isUnit
  have := Finite.of_basis b
  have : ∀ i, ∃ p : MvPolynomial κ E, p.totalDegree ≤ (R + 1) ^ 4 ∧ w451435 σ E ((R + 1) ^ 4) (b i) ∧ b i = aeval y p := fun i => by
    obtain ⟨l, a, e⟩ := t2 i (w747348 i.2)
    obtain ⟨p, u, v, w⟩ := w113447 ((R + 1) ^ 2) l (a.trans ((Nat.mul_le_mul_left R n).trans (by nlinarith)))
    rw [Basis.isUnitSMul_apply, Basis.mk_apply, Algebra.smul_def, map_pow, ← w731930, ← e, w]
    exact ⟨p, u.trans (pow_add _ 2 2).ge, v.up (pow_add _ 2 2).ge, rfl⟩
  choose p p1 p2 w042049 using this
  have w773159 : (R * R + R) * R ≤ (R + 1) ^ 4 := by ring_nf; omega
  have z : w451435 σ E ((R + 1) ^ 4) (algebraMap _ L Δ ^ R * ω) := (w451435.v376620 (s := .univ) (f := fun o : Option κ => algebraMap _ L Δ * o.elim 1 y)
    (by rintro (_ | j); exacts [(mul_one (algebraMap _ L Δ)).symm ▸ (w972652 d1).up (Nat.le_add_right _ _), d2 j]) R c fun τ e => by
      simp only [map_mul, norm_mul, map_pow, norm_pow, ← Finset.mul_sum, mul_pow]
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left ((g ⟨τ, fun a => hC a ▸ e a⟩).trans (mul_le_mul (le_abs_self c) (pow_le_pow_left₀ (by positivity) (by
        simpa using (pi_norm_le_iff_of_nonneg (x := τ ∘ y) (by positivity)).2 fun j => Finset.single_le_sum (f := fun j => ‖τ (y j)‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ j)) R) (by positivity) (abs_nonneg c))) (by positivity)).up w773159
  choose M m1 w066881 using fun i j => v159054 w807418 ht K ((p2 i).mul (p2 j))
  choose w w247127 w187560 using fun i => v159054 w807418 ht K (z.mul (p2 i))
  have e : (algebraMap _ K).mapMatrix (of M) = Algebra.traceMatrix K b := Matrix.ext w066881
  have cd : ∀ A : Matrix B B (MvPolynomial σ E), (∀ i j, (A i j).totalDegree ≤ (R + 1) ^ 4 + (R + 1) ^ 4) → ∀ f : MvPolynomial κ E,
      f.totalDegree ≤ (R + 1) ^ 4 → (rename I A.det * f).totalDegree ≤ (2 * R ^ R + 1) * (R + 1) ^ 4 := fun A a f u => by
    have : Fintype.card B ≤ R ^ R := (Set.toFinset_card B).ge.trans ((Finset.card_le_card (Set.toFinset_subset.2 w747348)).trans (t1.trans (by
      obtain rfl | o := R.eq_zero_or_pos
      exacts [by rw [Finset.card_univ, Nat.le_zero.1 n], Nat.pow_le_pow_right o n])))
    exact (totalDegree_mul _ _).trans ((add_le_add ((totalDegree_rename_le _ _).trans ((w810398 a).trans (Nat.mul_le_mul_right _ this))) u).trans
      (le_of_eq (by ring)))
  refine ⟨∑ i, rename I (cramer (of M) w i) * p i, rename I (of M).det * rename I Δ ^ R, totalDegree_finsetSum_le fun i _ => cd _
    (fun k l => by rw [updateCol_apply]; split_ifs; exacts [w247127 k, m1 k l]) _ (p1 i), cd _ m1 _ ((totalDegree_pow _ _).trans (by nlinarith)), ?_, ?_⟩ <;>
    simp only [map_mul, map_pow, map_sum, hI, ← w042049]
  · rw [w731930, w731930, RingHom.map_det, e]
    exact mul_ne_zero ((map_ne_zero _).2 (Algebra.discr_not_zero_of_basis K b)) (pow_ne_zero _ ((map_ne_zero _).2 (nz d0)))
  rw [mul_comm, mul_assoc, ← b.sum_equivFun (_ * ω), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, ← mul_assoc, w731930, w731930 (cramer _ _ _), ← map_mul, cramer_eq_adjugate_mulVec, RingHom.map_mulVec, ← RingHom.mapMatrix_apply,
    RingHom.map_adjugate, RingHom.map_det, e, show algebraMap _ K ∘ w = _ from (funext w187560).trans
      (Algebra.traceMatrix_of_basis_mulVec b _).symm, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  rfl
theorem w972899 (P : Ideal (MvPolynomial κ E)) [P.IsPrime] (i : ∀ p, rename I p ∈ P → p = 0) (q : ∀ j, ∃ Q : MvPolynomial (Option σ) E, Q ≠ 0 ∧
      Q.totalDegree ≤ R ∧ rename (·.elim j I) Q ∈ P) {a b : MvPolynomial κ E} {c : ℝ} (o : b ∉ P)
    (g : ∀ x : κ → ℂ, (∀ p ∈ P, aeval x p = 0) → aeval x b ≠ 0 → ‖aeval x a / aeval x b‖ ≤ c * (1 + ‖x‖) ^ R) :
    ∃ a' b' : MvPolynomial κ E, a'.totalDegree ≤ (2 * R ^ R + 1) * (R + 1) ^ 4 ∧ b'.totalDegree ≤ (2 * R ^ R + 1) * (R + 1) ^ 4 ∧
      b' ∉ P ∧ a * b' - a' * b ∈ P := by
  obtain ⟨L, _, _, y, k, top⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra E L) (y : κ → L), (∀ p : MvPolynomial κ E, aeval y p = 0 ↔ p ∈ P) ∧
      ∀ z : L, ∃ p q : MvPolynomial κ E, aeval y p / aeval y q = z := by
    let φ := (IsScalarTower.toAlgHom E _ (FractionRing (_ ⧸ P))).comp (Ideal.Quotient.mkₐ E P)
    refine ⟨_, inferInstance, inferInstance, φ ∘ X, ?_⟩
    rw [← aeval_unique]
    refine ⟨fun p => (map_eq_zero_iff _ (IsFractionRing.injective (_ ⧸ P) _)).trans Ideal.Quotient.eq_zero_iff_mem, fun z => ?_⟩
    obtain ⟨⟨p⟩, ⟨q⟩, -, e⟩ := IsFractionRing.div_surjective (A := _ ⧸ P) z
    exact ⟨p, q, e⟩
  let := ((aeval y).comp (rename I) : MvPolynomial σ E →ₐ[E] L).toAlgebra
  have : FaithfulSMul (MvPolynomial σ E) L := (faithfulSMul_iff_algebraMap_injective _ _).2
    ((injective_iff_map_eq_zero _).2 fun p e => i p ((k _).1 e))
  let := FractionRing.liftAlgebra (MvPolynomial σ E) L
  have := (algebraMap E ℂ).charZero
  choose Q w087246 w105579 w358612 using q
  obtain ⟨a', b', u, v, w, e⟩ := v537254 w807418 ht n I (FractionRing (MvPolynomial σ E)) (fun _ => rfl) top (fun j => optionEquivLeft E σ (Q j))
    (fun j => ⟨(map_ne_zero_iff _ (AlgEquiv.injective _)).2 (w087246 j), (natDegree_optionEquivLeft E _).trans_le
      ((degreeOf_le_totalDegree _ _).trans (w105579 j)), fun i => (totalDegree_coeff_optionEquivLeft_le _ _ _ _).trans (w105579 j), by
        rw [← (k _).2 (w358612 j)]
        induction Q j using MvPolynomial.induction_on with
        | C a => simp [RingHom.algebraMap_toAlgebra]
        | add _ _ a b => simp [a, b]
        | mul_X _ i a => cases i <;> simp [a, RingHom.algebraMap_toAlgebra]⟩) (ω := aeval y a / aeval y b) (c := c) fun τ => by
      have e : ∀ p : MvPolynomial κ E, aeval (τ ∘ y) p = τ (aeval y p) := fun p => (comp_aeval_apply y τ p).symm
      rw [map_div₀, ← e, ← e]
      exact g _ (fun p m => by rw [e, (k p).2 m, map_zero]) (e b ▸ (map_ne_zero τ).2 (mt (k b).1 o))
  exact ⟨a', b', u, v, mt (k _).2 w, (k _).1 (by rw [map_sub, map_mul, map_mul, ← e, mul_right_comm, div_mul_cancel₀ _ (mt (k b).1 o), sub_self])⟩
omit w807418 ht in
theorem v343061 {G : Set (MvPolynomial κ ℂ)} [(Ideal.span G).IsPrime] {S : Set ℂ} (s : S.Countable) (h : ∀ P ∈ G, ∀ m, P.coeff m ∈ S)
    (ex : ∀ E : Subfield ℂ, Countable E → ∃ t : σ → ℂ, AlgebraicIndependent E t)
    (mv : ∀ t, AlgebraicIndependent ℚ t → ∃ x ∈ zeroLocus ℂ (.span G), x ∘ I = t) (q : ∀ j, ∃ Q : MvPolynomial (Option σ) ℤ, Q ≠ 0 ∧
      Q.totalDegree ≤ R ∧ map (Int.castRingHom ℂ) (rename (·.elim j I) Q) ∈ G) {a b} {c : ℝ} (o : b ∉ Ideal.span G)
    (g : ∀ x ∈ zeroLocus ℂ (.span G), eval x b ≠ 0 → ‖eval x a / eval x b‖ ≤ c * (1 + ‖x‖) ^ R) :
    ∃ a' b' : MvPolynomial κ ℂ, a'.totalDegree ≤ (2 * R ^ R + 1) * (R + 1) ^ 4 ∧ b'.totalDegree ≤ (2 * R ^ R + 1) * (R + 1) ^ 4 ∧
      b' ∉ Ideal.span G ∧ a * b' - a' * b ∈ Ideal.span G := by
  obtain ⟨D, d, w807418⟩ := TopologicalSpace.exists_countable_dense ℂ
  obtain ⟨E, e, l⟩ : ∃ E : Subfield ℂ, Countable E ∧ (S ∪ D) ∪ (.range a.coeff ∪ .range b.coeff) ⊆ E := ⟨.closure _, Cardinal.mk_le_aleph0_iff.1
    ((Subfield.cardinalMk_closure_le_max _).trans (max_le ((s.union d).union ((Set.countable_range _).union
      (Set.countable_range _))).le_aleph0 le_rfl)), Subfield.subset_closure⟩
  have w384715 : ∀ p : MvPolynomial κ ℂ, (∀ m, p.coeff m ∈ E) → ∃ p', map (algebraMap E ℂ) p' = p := fun p u =>
    mem_range_map_iff_coeffs_subset.2 fun z m => (mem_coeffs_iff.1 m).elim fun i v => ⟨⟨_, u i⟩, v.2.symm⟩
  have dg : ∀ {A B τ : Type} [CommRing A] [CommRing B] (f : A →+* B) (p : MvPolynomial τ A), (map f p).totalDegree ≤ p.totalDegree :=
    fun f p => Finset.sup_mono (support_map_subset f p)
  obtain ⟨a, rfl⟩ := w384715 a fun m => l (.inr (.inl ⟨m, rfl⟩))
  obtain ⟨b, rfl⟩ := w384715 b fun m => l (.inr (.inr ⟨m, rfl⟩))
  obtain ⟨t, ht⟩ := ex E e
  obtain ⟨x, x1, rfl⟩ := mv t (ht.restrictScalars (algebraMap ℚ E).injective)
  obtain ⟨a', b', u, v, w, z⟩ := w972899 (E := E) (w807418.mono fun z m => ⟨⟨z, l (.inl (.inr m))⟩, rfl⟩) ht n I ((Ideal.span G).comap (map (algebraMap E ℂ)))
    (fun p m => ht.eq_zero_of_aeval_eq_zero p (by rw [← aeval_rename, ← aeval_map_algebraMap ℂ]; exact x1 _ m))
    (fun j => (q j).elim fun Q r => ⟨map (Int.castRingHom E) Q, (map_ne_zero_iff _ (map_injective _ (RingHom.injective_int _))).2 r.1,
      (dg _ Q).trans r.2.1, Ideal.subset_span (by rw [← map_rename, MvPolynomial.map_map, RingHom.eq_intCast' (.comp _ _)]; exact r.2.2)⟩)
    (a := a) (c := c) o fun x m => by
      simp only [aeval_def, ← eval_map]
      exact g x (zeroLocus_span (K := ℂ) G ▸ fun p r => (w384715 p fun i => l (.inl (.inl (h p r i)))).elim fun p' f => by
        rw [← f, aeval_map_algebraMap]; exact m p' (Ideal.subset_span (f ▸ r :)))
  exact ⟨_, _, (dg _ a').trans u, (dg _ b').trans v, w, by simpa only [map_sub, map_mul] using Ideal.mem_comap.1 z⟩
end w399838.Z.w342249
