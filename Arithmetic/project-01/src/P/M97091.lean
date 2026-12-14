import P.M19154

set_option autoImplicit false
noncomputable section
namespace w258468.w338631
open MvPolynomial Set w803620 w955610 w740347.w196953.J Matrix
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n δ : ℕ}
theorem v113546 {A ι : Type} [CommRing A] [Algebra k A] [Fintype ι] (d : Derivation k A A) (w : ι → A) (F : MvPolynomial ι k) : d (aeval w F) = ∑ i, d (w i) * aeval w (pderiv i F) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q a b => simp only [map_add, a, b, mul_add, Finset.sum_add_distrib]
  | mul_X p j a =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, a, map_add, mul_add, Finset.sum_add_distrib, pderiv_X, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_eq_single j (fun i _ h => by simp [Pi.single_eq_of_ne' h]) (by simp)]
      simp [mul_comm]
    · exact Finset.sum_congr rfl fun i _ => by ring
theorem w387345 {ι : Type} {F : MvPolynomial ι k} (h : F.IsHomogeneous δ) (c : K) (w : ι → K) : aeval (fun i => c * w i) F = c ^ δ * aeval w F := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have : ∑ i ∈ m.support, m i = δ := by simpa [Finsupp.weight_apply, Finsupp.sum] using h (mem_support_iff.1 hm)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring
variable (D : Fin n → Derivation k K K)
def v152324 (r w : Fin (n + 2) → K) : Matrix (Fin (n + 2)) (Fin (n + 2)) K := Matrix.of (Fin.cons r (Fin.cons w fun a b => D a (w b)))
theorem w183201 {O : ValuationSubring K} (o : Over k O) {r w : Fin (n + 2) → K} (hr : ∀ i, r i ∈ O) (hw : ∀ i, w i ∈ O) : w588642 D O 1 (v152324 D r w).det 1 := by
  have s : ∀ (e : ℕ) (a g : K), a ∈ O → w588642 D O 1 g 1 → w588642 D O 1 ((-1) ^ e * a * g) 1 := fun e a g h q =>
    q.smul ((mul_one _).trans_le ((O.valuation_le_one_iff _).2 (mul_mem (pow_mem (neg_mem (one_mem O)) e) h)))
  rw [det_succ_row_zero]
  refine (w404386 D 1 1 k o).sum_mem fun j _ => s _ _ _ (hr j) ?_
  rw [det_succ_row_zero]
  exact (w404386 D 1 1 k o).sum_mem fun l _ => s _ _ _ (hw _) ⟨fun b => w (j.succAbove (l.succAbove b)), fun _ => hw _, by rw [one_mul, pow_one]; exact le_rfl⟩
theorem v569334 {w G : Fin (n + 2) → K} (g : G 0 ≠ 0) (h : w ⬝ᵥ G = 0) (h' : ∀ a, (fun b => D a (w b)) ⬝ᵥ G = 0) {r : Fin (n + 2) → K} (e : r ⬝ᵥ G = 1) :
    G 0 * (v152324 D r w).det = (v152324 D (Pi.single 0 1) w).det := by
  have u : ∀ s, v152324 D s w = (v152324 D r w).updateRow 0 s := fun s => by
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [updateRow_self]; rfl
    · rw [updateRow_ne (Fin.succ_ne_zero i)]; rfl
  have z : (v152324 D (G 0 • r + (-1 : K) • Pi.single 0 1) w).det = 0 := exists_mulVec_eq_zero_iff.1 ⟨G, fun q => g (congrFun q 0), funext fun i => by
    refine Fin.cases ?_ (fun i => Fin.cases h (fun a => h' a) i) i
    change (G 0 • r + (-1 : K) • Pi.single 0 1) ⬝ᵥ G = 0
    simp [add_dotProduct, e]⟩
  rw [u, det_updateRow_add, det_updateRow_smul, det_updateRow_smul, ← u, ← u] at z
  linear_combination z
theorem v072991 {w : Fin (n + 2) → K} (w247127 : w 1 = 1) (du : ∀ a b, D a (w b.succ.succ) = if a = b then 1 else 0) {c : K} (c0 : c ≠ 0) :
    (v152324 D (Pi.single 0 1) fun i => c * w i).det = c ^ (n + 1) := by
  have w570230 : w (Fin.succ 0) = 1 := w247127
  rw [det_eq_of_forall_row_eq_smul_add_const (B := Matrix.of (Fin.cons (Pi.single 0 1) (Fin.cons (fun i => c * w i) fun a b => c * D a (w b))))
    (Fin.cons 0 (Fin.cons 0 fun a => D a c / c)) (Fin.succ 0) rfl fun i j => by
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun a => ?_) i) i
      · simp [v152324]
      · simp [v152324]
      · change D a (c * w j) = c * D a (w j) + D a c / c * (c * w j)
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        field_simp]
  rw [det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun j _ => by simp, det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun j _ => by simp [w247127]]
  have : (c • (1 : Matrix (Fin n) (Fin n) K)).det = c ^ n := by simp
  rw [pow_succ' c, ← this]
  simp only [Fin.val_zero, pow_zero, one_mul, add_zero, of_apply, Fin.cons_zero, Pi.single_eq_same, submatrix_apply, Fin.succAbove_zero, Fin.cons_succ, w570230, mul_one]
  congr 2
  ext a b
  simp [du, one_apply]
theorem v675756 {w : Fin (n + 2) → K} (w247127 : w 1 = 1) (du : ∀ a b, D a (w b.succ.succ) = if a = b then 1 else 0) {F : MvPolynomial (Fin (n + 2)) k} (l : n + 2 < δ) (h : F.IsHomogeneous δ)
    (z : aeval w F = 0) (g : aeval w (pderiv 0 F) ≠ 0) (s : ∀ j, ∃ (e : ℕ) (H : Fin (n + 2) → MvPolynomial (Fin (n + 2)) k), ∑ i, H i * pderiv i F = X j ^ e) (i : Fin (n + 2)) :
    GT.v703907 D 1 ((aeval w (pderiv 0 F))⁻¹ * w i) := fun O _ o => by
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => O.valuation (w j)
  have w630743 : 1 ≤ O.valuation (w j) := by simpa [w247127] using hj 1
  have w271445 : w j ≠ 0 := O.valuation.pos_iff.1 (zero_lt_one.trans_le w630743)
  obtain ⟨c, hc⟩ : ∃ c, c * w j = 1 := ⟨_, inv_mul_cancel₀ w271445⟩
  have c0 := left_ne_zero_of_mul_eq_one hc
  have m : ∀ i, c * w i ∈ O := fun i => (O.valuation_le_one_iff _).1 (by rw [← map_one O.valuation, ← hc, map_mul, map_mul]; exact mul_le_mul' le_rfl (hj i))
  obtain ⟨e, H, hH⟩ := s j
  have w958869 : ∀ P : MvPolynomial (Fin (n + 2)) k, aeval (fun i => c * w i) P ∈ O := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => simpa using o a
    | add p q a b => rw [map_add]; exact add_mem a b
    | mul_X p j a => rw [map_mul, aeval_X]; exact mul_mem a (m j)
  have z' : aeval (fun i => c * w i) F = 0 := by rw [w387345 h, z, mul_zero]
  have g' := w387345 (h.pderiv (i := 0)) c w
  have q := v569334 D (w := fun i => c * w i) (G := fun i => aeval (fun i => c * w i) (pderiv i F)) (r := fun i => aeval (fun i => c * w i) (H i))
    (g'.trans_ne (mul_ne_zero (pow_ne_zero _ c0) g)) (by simpa [dotProduct, z'] using congrArg (aeval fun i => c * w i) h.sum_X_mul_pderiv)
    (fun a => (v113546 (D a) _ F).symm.trans (by rw [z', map_zero])) (by simpa [dotProduct, hc] using congrArg (aeval fun i => c * w i) hH)
  rw [v072991 D w247127 du c0, g'] at q
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt l
  have w752463 : c ∈ O := by simpa [w247127] using m 1
  obtain ⟨u, hu, v⟩ := (w183201 D o (fun i => w958869 (H i)) m).smul (g' := c ^ t * (c * w i)) ((mul_one _).trans_le ((O.valuation_le_one_iff _).2 (mul_mem (pow_mem w752463 t) (m i))))
  rw [one_mul, ← map_pow, O.valuation_le_iff] at v
  obtain ⟨a, ha⟩ := v
  refine ⟨a, fun i => ⟨u i, hu i⟩, (Eq.trans ha ?_).symm⟩
  rw [eq_inv_mul_iff_mul_eq₀ g]
  refine mul_left_cancel₀ (pow_ne_zero (n + 1) c0) ?_
  rw [Nat.add_sub_cancel] at q
  linear_combination w i * q
section
variable {ι μ : Type}
theorem v343061 {y : ι → K} {o : ι} {e : μ → ι} (h : AlgebraicIndependent k y) (he : Function.Injective e) (ho : ∀ i, e i ≠ o) : AlgebraicIndependent k fun i => y (e i) / y o := by
  have w253539 := h.ne_zero o
  have : ∀ P : MvPolynomial μ k, ∃ (d : ℕ) (Q : MvPolynomial ι k), aeval y Q = y o ^ d * aeval (fun i => y (e i) / y o) P ∧ aeval (Function.extend e X 1) Q = P := fun P => by
    have u : Function.extend e (X : μ → MvPolynomial μ k) 1 o = 1 := Function.extend_apply' _ _ _ fun ⟨i, q⟩ => ho i q
    induction P using MvPolynomial.induction_on with
    | C a => exact ⟨0, C a, by simp, by simp⟩
    | add p q a b =>
      obtain ⟨d, P, a1, a2⟩ := a
      obtain ⟨d', Q, w747348, w583709⟩ := b
      exact ⟨d + d', X o ^ d' * P + X o ^ d * Q, by simp only [map_add, map_mul, map_pow, aeval_X, a1, w747348]; ring, by simp only [map_add, map_mul, map_pow, aeval_X, a2, w583709, u]; ring⟩
    | mul_X p j a =>
      obtain ⟨d, P, a1, a2⟩ := a
      exact ⟨d + 1, P * X (e j), by simp only [map_mul, aeval_X, a1]; field_simp; ring, by simp only [map_mul, aeval_X, a2, he.extend_apply]⟩
  refine algebraicIndependent_iff.2 fun P p => ?_
  obtain ⟨d, Q, a, rfl⟩ := this P
  rw [p, mul_zero] at a
  rw [algebraicIndependent_iff.1 h Q a, map_zero]
theorem v791575 {A B : MvPolynomial ι k} (h : (A * B).IsHomogeneous δ) (z : A * B ≠ 0) (a : eval 0 A ≠ 0) : IsUnit A := by
  classical
  obtain ⟨m, hm, w544947⟩ := B.support.exists_min_image Finsupp.degree (support_nonempty.2 (right_ne_zero_of_mul z))
  have a' : A.coeff 0 ≠ 0 := by simpa [constantCoeff_eq] using a
  have c : (A * B).coeff m = A.coeff 0 * B.coeff m := by
    rw [coeff_mul]
    refine Finset.sum_eq_single (0, m) (fun p hp ne => ?_) (by simp)
    by_contra q
    have e : p.1 + p.2 = m := by simpa using hp
    have l := w544947 _ (mem_support_iff.2 (right_ne_zero_of_mul q))
    rw [← e, map_add] at l
    have p0 : p.1 = 0 := (Finsupp.degree_eq_zero_iff _).1 (by omega)
    exact ne (Prod.ext p0 (by rw [← e, p0, zero_add]))
  have d : m.degree = δ := by_contra fun q => mul_ne_zero a' (mem_support_iff.1 hm) (c.symm.trans (h.coeff_eq_zero q))
  have l : m.degree ≤ B.totalDegree := le_totalDegree hm
  have t := (h.totalDegree z).symm.trans (totalDegree_mul_of_isDomain (left_ne_zero_of_mul z) (right_ne_zero_of_mul z))
  rw [totalDegree_eq_zero_iff_eq_C.1 (show A.totalDegree = 0 by omega)]
  exact (IsUnit.mk0 _ a').map C
variable [IsAlgClosed k] [Fintype ι]
theorem w814753 {I : Ideal (MvPolynomial ι k)} {P : MvPolynomial ι k} (h : ∀ x, (∀ A ∈ I, eval x A = 0) → eval x P = 0) : P ∈ I.radical :=
  (vanishingIdeal_zeroLocus_eq_radical (K := k) I).le fun x hx => h x hx
end
variable [IsAlgClosed k]
theorem v224196 {A B : MvPolynomial (Fin (n + 3)) k} (a : eval 0 A = 0) (b : eval 0 B = 0) : ∃ x ≠ 0, eval x A = 0 ∧ eval x B = 0 := by
  classical
  by_contra! q
  let φ : ℕ → MvPolynomial (Fin (n + 3)) k →ₐ[k] MvPolynomial (Fin (n + 3)) k := fun j => aeval fun i => if i.1 < j then 0 else X i
  have pr : ∀ j, (RingHom.ker (φ j)).IsPrime := fun j => RingHom.ker_isPrime _
  have lt : ∀ j < 3, (RingHom.ker (φ j)).height < (RingHom.ker (φ (j + 1))).height := fun j l => Ideal.height_strict_mono_of_isPrime (lt_of_le_not_ge (fun P p => by
      have : (φ (j + 1)).comp (φ j) = φ (j + 1) := algHom_ext fun i => by
        by_cases u : i.1 < j
        · simp [φ, u, u.le]
        · simp [φ, u]
      rw [RingHom.mem_ker, ← this, AlgHom.comp_apply, RingHom.mem_ker.1 p, map_zero]) fun g => by
      simpa [φ] using @g (X ⟨j, by omega⟩) (by simp [φ]))
  have le : RingHom.ker (φ 3) ≤ RingHom.ker (eval (0 : Fin (n + 3) → k)) := fun P p => by
    have : (aeval (0 : Fin (n + 3) → k)).comp (φ 3) = aeval 0 := algHom_ext fun i => by by_cases u : i.1 < 3 <;> simp [φ, u]
    change aeval (0 : Fin (n + 3) → k) P = 0
    rw [← this, AlgHom.comp_apply, RingHom.mem_ker.1 p, map_zero]
  have mp : RingHom.ker (eval (0 : Fin (n + 3) → k)) ∈ (Ideal.span (({A, B} : Finset _) : Set _)).minimalPrimes := ⟨⟨RingHom.ker_isPrime _, Ideal.span_le.2 (by
      rw [Finset.coe_pair]
      exact pair_subset a b)⟩, fun p hp _ P m => hp.1.radical_le_iff.2 hp.2 (w814753 fun x hx => by
      obtain rfl : x = 0 := by_contra fun u => q x u (hx A (Ideal.subset_span (by simp))) (hx B (Ideal.subset_span (by simp)))
      exact m)⟩
  have h2 := ((Ideal.height_mono le).trans (Ideal.height_le_card_of_mem_minimalPrimes_span_finset mp)).trans (Nat.cast_le.2 Finset.card_le_two)
  have h0 := Order.add_one_le_of_lt (lt 0 (by omega))
  have h1 := Order.add_one_le_of_lt (lt 1 (by omega))
  have : (0 + 1 + 1 : ℕ∞) < (2 : ℕ) := ((add_le_add ((add_le_add bot_le le_rfl).trans h0) le_rfl).trans h1).trans_lt ((lt 2 (by omega)).trans_le h2)
  exact absurd this (by norm_num)
variable [CharZero k] {F : MvPolynomial (Fin (n + 3)) k} (l : 1 < δ) (h : F.IsHomogeneous δ) (s : ∀ x, (∀ i, eval x (pderiv i F) = 0) → x = 0)
include l h s
omit [IsAlgClosed k] in
theorem w489252 : pderiv 0 F ≠ 0 := fun q => by
  have := s (Pi.single 0 1) fun i => by
    have c : ⁅pderiv (R := k) (0 : Fin (n + 3)), pderiv (R := k) i⁆ = 0 := derivation_ext fun j => by
      simp only [Derivation.commutator_apply, pderiv_X, Pi.single_apply]
      split_ifs <;> simp
    have c' := congrArg (· F) c
    simp only [Derivation.commutator_apply, q, map_zero, sub_zero, Derivation.zero_apply] at c'
    have e := congrArg (eval (Pi.single 0 1)) (h.pderiv (i := i)).sum_X_mul_pderiv
    rw [Fin.sum_univ_succ, c'] at e
    simpa [Nat.sub_ne_zero_of_lt l] using e.symm
  simpa using congrFun this 0
theorem w844389 : Prime F := by
  have z : F ≠ 0 := fun q => w489252 l h s (by rw [q, map_zero])
  refine Irreducible.prime ⟨fun u => ?_, ?_⟩
  · have := totalDegree_le_of_dvd_of_isDomain (isUnit_iff_dvd_one.1 u) one_ne_zero
    rw [h.totalDegree z, totalDegree_one] at this
    omega
  · rintro A B rfl
    by_contra! q
    obtain ⟨x, x0, a, b⟩ := v224196 (by_contra fun u => q.1 (v791575 h z u)) (by_contra fun u => q.2 (v791575 (mul_comm A B ▸ h) (mul_comm A B ▸ z) u))
    exact x0 (s x fun i => by simp [a, b])
theorem gen : ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ξ : Fin (n + 3) → L), (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ {x | eval x F = 0}, eval x P = 0) ∧ aeval ξ (pderiv 0 F) ≠ 0 ∧
    AlgebraicIndependent k (ξ ∘ Fin.succ) := by
  have p := w844389 l h s
  have d := w489252 l h s
  have : (Ideal.span {F}).IsPrime := (Ideal.span_singleton_prime p.ne_zero).2 p
  let f : MvPolynomial (Fin (n + 3)) k →ₐ[k] FractionRing (MvPolynomial (Fin (n + 3)) k ⧸ Ideal.span {F}) := (IsScalarTower.toAlgHom k _ _).comp (Ideal.Quotient.mkₐ k (Ideal.span {F}))
  have e : ∀ P, aeval (f ∘ X) P = 0 ↔ F ∣ P := fun P => by
    rw [← aeval_unique f, ← Ideal.mem_span_singleton]
    exact (IsFractionRing.to_map_eq_zero_iff (R := _ ⧸ Ideal.span {F}) (x := Ideal.Quotient.mk _ P)).trans Ideal.Quotient.eq_zero_iff_mem
  refine ⟨_, inferInstance, inferInstance, f ∘ X, fun P => (e P).trans ⟨?_, fun q => Ideal.mem_span_singleton.1 (this.radical.le (w814753 fun x hx => q x (hx F (Ideal.mem_span_singleton_self F))))⟩,
    fun q => ?_, algebraicIndependent_iff.2 fun P q => by_contra fun u => ?_⟩
  · rintro ⟨H, rfl⟩ x hx
    rw [map_mul, show eval x F = 0 from hx, zero_mul]
  · have := totalDegree_le_of_dvd_of_isDomain ((e _).1 q) d
    rw [h.totalDegree p.ne_zero, (h.pderiv (i := 0)).totalDegree d] at this
    omega
  · rw [← aeval_rename, e] at q
    obtain ⟨H, q⟩ := q
    have z : F * H ≠ 0 := q ▸ fun v => u (rename_injective _ (Fin.succ_injective _) (v.trans (map_zero _).symm))
    have g := degreeOf_mul_eq (n := 0) p.ne_zero (right_ne_zero_of_mul z)
    have v : degreeOf 0 (F * H) = 0 := by_contra fun v => by
      rw [← q] at v
      obtain ⟨i, -, w⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.2 v)
      exact Fin.succ_ne_zero i w
    exact d (pderiv_eq_zero_of_notMem_vars fun w => mem_vars_iff_degreeOf_ne_zero.1 w (by omega))
omit l h s [IsAlgClosed k] [CharZero k] in
theorem v042171 {w : Fin (n + 2) → K} (top : IntermediateField.adjoin k (range w) = ⊤) (w247127 : w 1 = 1) (ind : AlgebraicIndependent k fun b : Fin n => w b.succ.succ)
    {G : MvPolynomial (Fin (n + 2)) k} (z : aeval w G = 0) (g : aeval w (pderiv 0 G) ≠ 0) : IsTranscendenceBasis k fun b : Fin n => w b.succ.succ := by
  refine ind.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun a => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = Algebra.adjoin k (range fun b : Fin n => w b.succ.succ) := ⟨_, rfl⟩
  have m : ∀ i : Fin (n + 1), w i.succ ∈ S := Fin.cases (w247127.symm ▸ one_mem S : w 1 ∈ S) fun b => hS ▸ Algebra.subset_adjoin ⟨b, rfl⟩
  rw [← hS]
  let v : Fin (n + 2) → Polynomial S := Fin.cons Polynomial.X fun i => Polynomial.C ⟨_, m i⟩
  have e : ∀ P : MvPolynomial (Fin (n + 2)) k, Polynomial.aeval (w 0) (aeval v P) = aeval w P := fun P =>
    DFunLike.congr_fun (show ((Polynomial.aeval (w 0)).restrictScalars k).comp (aeval v) = aeval w from algHom_ext (Fin.cases (by simp [v]) fun i => by simp [v])) P
  have a0 : IsAlgebraic S (w 0) := ⟨aeval v G, fun q => g (by
    have := v113546 (Polynomial.derivative'.restrictScalars k) v G
    rw [q, map_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ => by simp [v]] at this
    rw [← e, show aeval v (pderiv 0 G) = 0 by simpa [v] using this.symm, map_zero]), (e G).trans z⟩
  have ha : a ∈ IntermediateField.adjoin k (range w) := top.ge trivial
  induction ha using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact Fin.cases a0 (fun i => isAlgebraic_algebraMap (⟨_, m i⟩ : S)) i
  | algebraMap c => exact isAlgebraic_algebraMap (algebraMap k S c)
  | add x y _ _ p q => exact p.add q
  | inv x _ p => exact p.inv
  | mul x y _ _ p q => exact p.mul q
omit l in
theorem v202846 (w676138 : w846000) (l : n + 3 < δ) {ξ : Fin (n + 3) → K} (z : aeval ξ F = 0) (g : aeval ξ (pderiv 0 F) ≠ 0) (ind : AlgebraicIndependent k (ξ ∘ Fin.succ)) (W : IntermediateField k K)
    (hW : W = IntermediateField.adjoin k (range fun j => ξ j / ξ 1)) : W ≠ ⊥ ∧ ∃ (u : Fin (n + 1) → W) (D : Fin (n + 1) → Derivation k W W) (f : W), w387038 u D ∧ f ≠ 0 ∧
      GT.v703907 D 1 f ∧ ∀ i, GT.v703907 D 1 (f * u i) := by
  have x1 : ξ 1 ≠ 0 := ind.ne_zero 0
  let w : Fin (n + 3) → W := fun j => ⟨ξ j / ξ 1, hW ▸ IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩
  have w247127 : w 1 = 1 := Subtype.ext (div_self x1)
  have top : IntermediateField.adjoin k (range w) = ⊤ := IntermediateField.map_injective W.val (by
    rw [IntermediateField.adjoin_map, ← range_comp, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
    exact hW.symm)
  have w674330 := v343061 (o := 0) ind (Fin.succ_injective _) Fin.succ_ne_zero
  have e : ∀ d (P : MvPolynomial (Fin (n + 3)) k), P.IsHomogeneous d → W.val (aeval w P) = (ξ 1)⁻¹ ^ d * aeval ξ P := fun d P p => by
    rw [← w387345 p, ← AlgHom.comp_apply, comp_aeval]
    exact congrArg (aeval · P) (funext fun j => div_eq_inv_mul _ _)
  have z' : aeval w F = 0 := Subtype.ext ((e _ _ h).trans (by rw [z, mul_zero]; rfl))
  have g' : aeval w (pderiv 0 F) ≠ 0 := fun q => mul_ne_zero (pow_ne_zero _ (inv_ne_zero x1)) g ((e _ _ h.pderiv).symm.trans (by rw [q, map_zero]))
  obtain ⟨D, f, -⟩ := (w676138 k W (by rw [v021549, ← top]; exact IntermediateField.fg_adjoin_of_finite (finite_range w)) _ _ (v042171 top w247127 (.of_comp W.val w674330) z' g')).1
  have r := v675756 D w247127 f.dual l h z' g' fun j => (w814753 (I := Ideal.span (range fun i => pderiv i F)) (P := X j) fun x hx => by
    rw [s x fun i => hx _ (Ideal.subset_span ⟨i, rfl⟩), eval_X, Pi.zero_apply]).imp fun e => Ideal.mem_span_range_iff_exists_fun.1
  refine ⟨fun q => ?_, _, D, _, f, inv_ne_zero g', by simpa only [w247127, mul_one] using r 1, fun i => r _⟩
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 (q.le (w (Fin.succ (Fin.succ 0))).2)
  exact w674330.transcendental 0 (hc ▸ isAlgebraic_algebraMap c : IsAlgebraic k (w (Fin.succ (Fin.succ 0))).1)
omit l h s [IsAlgClosed k] [CharZero k] in
theorem w566256 {σ : ℕ} (l : n + 3 ≤ σ) (ξ : Fin (n + 3) → K) : ∃ a : Fin σ → MvPolynomial (Fin (n + 3)) k, (∀ i, (a i).totalDegree ≤ σ) ∧ (X 1 : MvPolynomial (Fin (n + 3)) k).totalDegree ≤ σ ∧
    (range fun i => aeval ξ (a i) / aeval ξ (X 1 : MvPolynomial (Fin (n + 3)) k)) = range fun j => ξ j / ξ 1 := by
  have u := Function.invFun_surjective (Fin.castLE_injective l)
  refine ⟨fun i => X (Function.invFun (Fin.castLE l) i), fun i => by rw [totalDegree_X]; omega, by rw [totalDegree_X]; omega, ?_⟩
  simp only [aeval_X]
  exact u.range_comp fun j => ξ j / ξ 1
end w258468.w338631
