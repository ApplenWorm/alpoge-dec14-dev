import P.M96421
import P.M47031
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w901613.w546555
open MvPolynomial IntermediateField E291425 Matrix
open w955610 (v343061 v159054 w001567 Over w082618)
noncomputable section
open w955610.v855993 (v023688 w249703 w734810)
variable {κ Ω : Type} [Field κ] [IsAlgClosed κ] [Field Ω] [Algebra κ Ω] {m e : ℕ} {ι ι' : Fin 3 → w704041 κ 1} {q : w704041 κ 2}
  {H : w704041 κ 1}

theorem w824027 (h : H.IsHomogeneous e) {t t' : Fin 2 → κ} (hD : t 0 * t' 1 - t 1 * t' 0 ≠ 0) (h0 : v023688 t t' H = 0) :
    H = 0 := by
  have : H * (X 0 * C (t' 1) - X 1 * C (t' 0)) = 0 := MvPolynomial.funext fun y => by
    rw [map_mul, map_zero, mul_eq_zero, or_iff_not_imp_right]
    intro hy
    simp only [map_sub, map_mul, eval_X, eval_C] at hy
    have h1 := w249703 t t' ((t 0 * y 1 - t 1 * y 0) / (y 0 * t' 1 - y 1 * t' 0)) H
    have h2 := w399216 h ((y 0 * t' 1 - y 1 * t' 0) / (t 0 * t' 1 - t 1 * t' 0)) fun i => algebraMap κ κ (t i) +
      algebraMap κ κ (t' i) * ((t 0 * y 1 - t 1 * y 0) / (y 0 * t' 1 - y 1 * t' 0))
    rw [← h1, h0, map_zero, mul_zero] at h2
    refine Eq.trans (congrArg (fun z => eval z H) (funext fun i => ?_)) h2
    generalize hA : y 0 * t' 1 - y 1 * t' 0 = A at hy
    generalize hB : t 0 * t' 1 - t 1 * t' 0 = B at hD
    change y i = A / B * (t i + t' i * ((t 0 * y 1 - t 1 * y 0) / A))
    field_simp
    rw [← hA, ← hB]
    revert i
    exact Fin.forall_fin_two.2 ⟨by ring, by ring⟩
  exact (mul_eq_zero.1 this).resolve_right fun h => hD (by simpa using congrArg (eval t) h)

theorem w954070 (h : H.IsHomogeneous e) (h0 : H ≠ 0) {t : Fin 2 → Ω} (ht : Transcendental κ (t 0 / t 1)) : aeval t H ≠ 0 := by
  have h1 : t 1 ≠ 0 := fun h => ht (by rw [h, div_zero]; exact isAlgebraic_zero)
  intro h2
  refine ht ⟨v023688 ![0, 1] ![1, 0] H, fun e => h0 (w824027 h (by simp) e), ?_⟩
  have := w399216 h (t 1)⁻¹ t
  rw [h2, mul_zero] at this
  rw [w249703, ← this]
  exact congrArg (fun z => aeval z H) (funext (Fin.forall_fin_two.2 ⟨by simp [div_eq_inv_mul], by simp [h1]⟩))

theorem w384365 (h : H.IsHomogeneous e) (he : 0 < e) : ∃ t, t ≠ 0 ∧ eval t H = 0 := by
  by_cases h0 : eval ![1, 0] H = 0
  · exact ⟨_, fun e => by simpa using congrFun e 0, h0⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (v023688 (![0, 1] : Fin 2 → κ) ![1, 0] H) (Polynomial.natDegree_pos_iff_degree_pos.1
    (he.trans_le (Polynomial.le_natDegree_of_ne_zero ((w734810 _ _ h).2.trans_ne h0)))).ne'
  exact ⟨_, fun e => by simpa using congrFun e 1, (w249703 ![0, 1] ![1, 0] z H).symm.trans hz⟩

omit [IsAlgClosed κ] in
theorem w682678.ex (h : w682678 m ι q) : ∃ i, ι i ≠ 0 := by
  by_contra hc
  exact one_ne_zero (h.nz 1 fun i => by rw [not_not.1 fun h => hc ⟨i, h⟩, map_zero])

theorem w682678.v375454 (h : w682678 m ι q) {G : w704041 κ 2} (hG : G.IsHomogeneous e) : bind₁ ι G = 0 ↔ q ∣ G := by
  refine ⟨fun h0 => by_contra fun hn => ?_, fun ⟨r, hr⟩ => by rw [hr, map_mul, h.on, zero_mul]⟩
  obtain ⟨i, hi⟩ := h.ex
  let g : w704041 κ 1 →ₐ[κ] FractionRing (w704041 κ 1) := IsScalarTower.toAlgHom _ _ _
  have hg : Function.Injective g := IsFractionRing.injective _ _
  have gi : g (ι i) ≠ 0 := (map_ne_zero_iff g hg).2 hi
  have h1 : ∀ (P : w704041 κ 2) n, P.IsHomogeneous n → bind₁ ι P = 0 → aeval ((g (ι i))⁻¹ • fun j => g (ι j)) P = 0 :=
    fun P n hP e => by rw [w399216 hP, ← comp_aeval_apply, show aeval ι P = 0 from e, map_zero, mul_zero]
  have h2 : ∀ j, ∃ c, ι j = C c * ι i := fun j => by
    rcases eq_or_ne i j with rfl | hij
    · exact ⟨1, by simp⟩
    obtain ⟨ρ, U, V, h3, h4⟩ := elim (w042895.w647353 h.hom.2 h.prime.ne_zero).1
      (w042895.w647353 hG fun e => hn (e ▸ dvd_zero q)).1 (h.prime.irreducible.isRelPrime_iff_not_dvd.2 hn) i j hij
    have h5 := h4 _ ((g (ι i))⁻¹ • fun j => g (ι j)) (inv_mul_cancel₀ gi)
    rw [h1 q m h.hom.2 h.on, h1 G e hG h0, mul_zero, mul_zero, add_zero] at h5
    obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one κ _ (IsAlgClosed.degree_eq_one_of_irreducible κ
      (minpoly.irreducible (IsAlgebraic.isIntegral ⟨ρ, h3, h5⟩)))
    refine ⟨c, hg ?_⟩
    rw [map_mul, show g (C c) = _ from (g.commutes c).trans hc, mul_comm]
    exact (mul_inv_cancel_left₀ gi _).symm
  obtain ⟨t, ht, h3⟩ := w384365 (h.hom.1 i) h.v585129
  exact ht (h.nz t fun j => (h2 j).elim fun c e => by rw [e, map_mul, h3, mul_zero])

theorem w682678.v308409 (h : w682678 m ι q) : ∃ (A B : w704041 κ 2) (n : ℕ), A.IsHomogeneous n ∧ B.IsHomogeneous n ∧ ¬ q ∣ A ∧
    X 0 * bind₁ ι A = X 1 * bind₁ ι B := by
  obtain ⟨hq, e⟩ := w042895.w647353 h.hom.2 h.prime.ne_zero
  have := w706308 hq (m + 3)
  rw [e] at this
  obtain ⟨A, hA, hi⟩ := this
  have h1 : ∀ (j) (P : w704041 κ 2), P.IsHomogeneous (m + 3 + m) → (X j * bind₁ ι P).IsHomogeneous (1 + m * (m + 3 + m)) :=
    fun j P hP => (isHomogeneous_X κ j).mul (hP.aeval ι h.hom.1)
  have h2 : ∀ c : _ → κ, (∑ i, c i • A i).IsHomogeneous (m + 3 + m) := fun c =>
    IsHomogeneous.sum _ _ _ fun i _ => smul_eq_C_mul (A i) (c i) ▸ (hA i).C_mul _
  obtain ⟨c, h3, h4⟩ := Fintype.not_linearIndependent_iff.1 (fun hl : LinearIndependent κ fun o : Fin 2 × Fin (m * (m + 3)) =>
      (⟨v023688 (![0, 1] : Fin 2 → κ) ![1, 0] (X o.1 * bind₁ ι (A o.2)), Polynomial.mem_degreeLT.2
        (Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.2 (Nat.lt_succ_of_le (w734810 _ _ (h1 _ _ (hA _))).1)))⟩ :
        Polynomial.degreeLT κ (1 + m * (m + 3 + m)).succ) => by
    have := hl.fintype_card_le_finrank
    rw [(Polynomial.degreeLTEquiv κ _).finrank_eq, Module.finrank_fin_fun, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin] at this
    nlinarith [h.v585129])
  have h5 := w824027 ((h1 0 _ (h2 fun i => c (0, i))).add (h1 1 _ (h2 fun i => c (1, i)))) (t := ![0, 1]) (t' := ![1, 0])
    (by simp) (by
      have := congrArg Subtype.val h3
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul,
        Submodule.coe_zero] at this
      simpa only [map_add, map_sum, map_smul, Finset.mul_sum, mul_smul_comm] using this)
  refine ⟨_, _, _, h2 fun i => c (0, i), (h2 fun i => c (1, i)).neg, fun hd => ?_, by
    rw [map_neg, mul_neg]; exact eq_neg_of_add_eq_zero_left h5⟩
  rw [(h.v375454 (h2 _)).2 hd, mul_zero, zero_add, mul_eq_zero, h.v375454 (h2 _)] at h5
  obtain ⟨⟨j, i⟩, h4⟩ := h4
  revert j
  exact Fin.forall_fin_two.2 ⟨fun h => h (congrFun (hi _ hd) i),
    fun h => h (congrFun (hi _ (h5.resolve_left (X_ne_zero _))) i)⟩

theorem w682678.w448229 (h : w682678 m ι q) {t : Fin 2 → Ω} (ht : Transcendental κ (t 0 / t 1)) :
    t 0 / t 1 ∈ adjoin κ (v343061 (v749107 ι t)) := by
  obtain ⟨A, B, n, hA, hB, h1, h2⟩ := h.v308409
  obtain ⟨i, hi⟩ := h.ex
  have h3 := w954070 (hA.aeval ι h.hom.1) (mt (h.v375454 hA).1 h1) ht
  have h4 := congrArg (aeval t) h2
  have h5 : v749107 ι t i ≠ 0 := w954070 (h.hom.1 i) hi ht
  have w911673 : ∀ P : w704041 κ 2, aeval ((v749107 ι t i)⁻¹ • v749107 ι t) P ∈ adjoin κ (v343061 (v749107 ι t)) := fun P =>
    (Algebra.adjoin_le (S := (adjoin κ (v343061 (v749107 ι t))).toSubalgebra) (s := Set.range ((v749107 ι t i)⁻¹ • v749107 ι t)) (by
      rintro _ ⟨j, rfl⟩; exact subset_adjoin κ _ ⟨j, i, (div_eq_inv_mul _ _).symm⟩))
      (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩)
  rw [map_mul, map_mul, aeval_X, aeval_X, aeval_bind₁, aeval_bind₁] at h4
  rw [comp_aeval_apply] at h3
  convert div_mem (w911673 B) (w911673 A) using 1
  rw [w399216 hA, w399216 hB, mul_div_mul_left _ _ (pow_ne_zero _ (inv_ne_zero h5)),
    div_eq_div_iff (show t 1 ≠ 0 from fun h => ht (by rw [h, div_zero]; exact isAlgebraic_zero))
      (show aeval (v749107 ι t) A ≠ 0 from h3)]
  exact h4.trans (mul_comm _ _)

theorem w758428 {R : Type} [CommRing R] [IsDomain R] [DecompositionMonoid R] {P Q r r' : Fin 3 → R}
    (h : ∀ i j, P i * Q j = P j * Q i) (h1 : IsRelPrime (∑ i, r i * Q i) (∑ i, r' i * Q i)) (h0 : ∑ i, r i * Q i ≠ 0) :
    ∃ w, ∀ j, P j = w * Q j := by
  have h2 : ∀ (r : Fin 3 → R) j, P j * ∑ i, r i * Q i = (∑ i, r i * P i) * Q j := fun r j => by
    simp only [Fin.sum_univ_three]
    linear_combination r 0 * h j 0 + r 1 * h j 1 + r 2 * h j 2
  obtain ⟨w, hw⟩ := h1.dvd_of_dvd_mul_right (z := ∑ i, r' i * Q i) (y := ∑ i, r i * P i) ⟨∑ i, r' i * P i, by
    rw [Fin.sum_univ_three fun i => r' i * Q i, Fin.sum_univ_three fun i => r' i * P i]
    linear_combination -r' 0 * h2 r 0 - r' 1 * h2 r 1 - r' 2 * h2 r 2⟩
  exact ⟨w, fun j => mul_right_cancel₀ h0 (by rw [h2, hw]; ring)⟩

theorem w682678.v584265 (h : w682678 m ι q) (h' : w682678 m ι' q) : ∃ M : Matrix (Fin 2) (Fin 2) κ, M.det ≠ 0 ∧
    ∀ t : Fin 2 → κ, v749107 ι' t = v749107 ι (M *ᵥ t) := by
  obtain ⟨A, B, n, hA, hB, h1, h2⟩ := h.v308409
  have a0 := mt (h'.v375454 hA).1 h1
  have w277002 : bind₁ ι' B ≠ 0 := fun e => mul_ne_zero (X_ne_zero _) (mt (h.v375454 hA).1 h1)
    (by rw [h2, (h.v375454 hB).2 ((h'.v375454 hB).1 e), mul_zero])
  obtain ⟨u, v, g, huv, hu, w573381⟩ := UniqueFactorizationMonoid.exists_reduced_factors' (bind₁ ι' B) _ a0
  have w586492 := left_ne_zero_of_mul (hu.trans_ne w277002)
  obtain ⟨w953869, w187344⟩ := w042895.w647353 (hB.aeval ι' h'.hom.1) w277002
  obtain ⟨w427552, dA⟩ := w042895.w647353 (hA.aeval ι' h'.hom.1) a0
  have w338389 := w953869.v873494 (Dvd.intro_left g hu)
  have w600593 := w427552.v873494 (Dvd.intro_left g w573381)
  have hd : v.totalDegree = u.totalDegree := by
    have e1 := totalDegree_mul_of_isDomain w586492 w338389.1
    have e2 := totalDegree_mul_of_isDomain w586492 w600593.1
    rw [hu, show (bind₁ ι' B).totalDegree = _ from w187344] at e1
    rw [w573381, show (bind₁ ι' A).totalDegree = _ from dA] at e2
    omega
  have hU : ∀ s, ((![u, v] : Fin 2 → w704041 κ 1) s).IsHomogeneous u.totalDegree := Fin.forall_fin_two.2 ⟨w338389.2, hd ▸ w600593.2⟩
  have hBA : ∀ s, ((![B, A] : Fin 2 → w704041 κ 2) s).IsHomogeneous n := Fin.forall_fin_two.2 ⟨hB, hA⟩
  have h3 : ∀ i, X 1 ^ m * bind₁ ι (aeval ![B, A] (ι i)) = bind₁ ι A ^ m * ι i := fun i => by
    rw [comp_aeval_apply, ← w399216 (h.hom.1 i), ← aeval_X_left_apply (ι i), ← w399216 (h.hom.1 i), aeval_X_left_apply]
    exact congrArg (fun z => aeval z (ι i)) (funext (Fin.forall_fin_two.2 ⟨h2.symm.trans (mul_comm _ _), mul_comm _ _⟩))
  have h4 : ∀ i, bind₁ ι' (aeval ![B, A] (ι i)) = g ^ m * aeval ![u, v] (ι i) := fun i => by
    rw [comp_aeval_apply, ← w399216 (h.hom.1 i)]
    exact congrArg (fun z => aeval z (ι i)) (funext (Fin.forall_fin_two.2 ⟨hu.symm, w573381.symm⟩))
  have h5 : ∀ i j, ι' i * aeval ![u, v] (ι j) = ι' j * aeval ![u, v] (ι i) := fun i j => by
    have hh := ((isHomogeneous_X κ i).mul ((h.hom.1 j).aeval _ hBA)).sub ((isHomogeneous_X κ j).mul ((h.hom.1 i).aeval _ hBA))
    have := (h'.v375454 hh).2 ((h.v375454 hh).1 (mul_left_cancel₀ (pow_ne_zero m (X_ne_zero (R := κ) (1 : Fin 2))) (by
      rw [map_sub, map_mul, map_mul, bind₁_X_right, bind₁_X_right]
      linear_combination ι i * h3 j - ι j * h3 i)))
    rw [map_sub, map_mul, map_mul, bind₁_X_right, bind₁_X_right, h4, h4] at this
    exact mul_left_cancel₀ (pow_ne_zero m w586492) (by linear_combination this)
  obtain ⟨N, r, -, hr⟩ := v560693 ι m h.hom.1 h.nz
  have w911673 : ∀ s, ∑ i, aeval ![u, v] (r s i) * aeval ![u, v] (ι i) = (![u, v] : Fin 2 → w704041 κ 1) s ^ (N + m) := fun s => by
    simpa only [map_sum, map_mul, map_pow, aeval_X] using congrArg (aeval (![u, v] : Fin 2 → w704041 κ 1)) (hr s)
  obtain ⟨w, hw⟩ := w758428 (r := fun i => aeval (![u, v] : Fin 2 → w704041 κ 1) (r 0 i))
      (r' := fun i => aeval (![u, v] : Fin 2 → w704041 κ 1) (r 1 i)) h5 (by rw [w911673 0, w911673 1]; exact huv.pow) (by rw [w911673 0]; exact pow_ne_zero _ w338389.1)
  obtain ⟨i, hi⟩ := h'.ex
  obtain ⟨w379032, w845117⟩ := w042895.w647353 (h'.hom.1 i) hi
  have w665339 := w379032.v873494 (Dvd.intro _ (hw i).symm)
  have w080424 : w.totalDegree = 0 := by_contra fun hn => by
    obtain ⟨t, ht, h7⟩ := w384365 w665339.2 (Nat.pos_of_ne_zero hn)
    exact ht (h'.nz t fun j => by rw [hw, map_mul, h7, zero_mul])
  have du : u.totalDegree = 1 := by
    have e0 := right_ne_zero_of_mul ((hw i).symm.trans_ne hi)
    rw [hw, totalDegree_mul_of_isDomain w665339.1 e0, w080424, zero_add, ((h.hom.1 i).aeval _ hU).totalDegree e0] at w845117
    exact (mul_eq_right₀ h.v585129.ne').1 w845117
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (w.coeff 0) h.v585129
  rw [du] at hU
  generalize (![u, v] : Fin 2 → w704041 κ 1) = U at hU hw
  have key : ∀ t : Fin 2 → κ, v749107 ι' t = v749107 ι ((Matrix.of fun s j => z * (pderiv j (U s)).coeff 0) *ᵥ t) := fun t =>
    funext fun j => by
      rw [v749107, v749107, hw, map_mul, totalDegree_eq_zero_iff_eq_C.1 w080424, aeval_C, ← hz, comp_aeval_apply]
      refine (w399216 (h.hom.1 j) z _).symm.trans (congrArg (fun y => aeval y (ι j)) (funext fun s => ?_))
      have := congrArg (aeval t) (hU s).sum_X_mul_pderiv
      rw [one_smul, map_sum] at this
      rw [Pi.smul_apply, ← this, smul_eq_mul, Finset.mul_sum]
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hc := totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 ((hU s).pderiv (i := l)).totalDegree_le)
      have hc' : aeval t (pderiv l (U s)) = (pderiv l (U s)).coeff 0 := by
        conv_lhs => rw [hc]
        rw [aeval_C]
        rfl
      rw [map_mul, aeval_X, hc']
      ring
  refine ⟨_, fun e => ?_, key⟩
  obtain ⟨t, ht, h7⟩ := Matrix.exists_mulVec_eq_zero_iff.2 e
  refine ht (h'.nz t fun j => (congrFun (key t) j).trans ?_)
  have := w399216 (h.hom.1 j) (0 : κ) 0
  rw [h7]
  rwa [zero_smul, zero_pow h.v585129.ne', zero_mul] at this

end
end w901613.w546555
