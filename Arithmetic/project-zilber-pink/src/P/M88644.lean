module
public import P.M51105

@[expose] public section

noncomputable section

namespace w439130.V.w618655

open MvPolynomial Finset

variable {σ τ : Type}

private def w661807 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem w712935 {g : ℕ} {P : MvPolynomial σ ℤ} :
    v992012 g P ↔ P.totalDegree ≤ g ∧ w661807 P ≤ 2 ^ g := Iff.rfl

private theorem w572046 {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : w661807 P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

private theorem w983077 (P Q : MvPolynomial σ ℤ) :
    w661807 (P + Q) ≤ w661807 P + w661807 Q := by
  classical
  rw [w572046 (support_add (p := P) (q := Q)),
    w572046 (Finset.subset_union_left (s₂ := Q.support)),
    w572046 (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private theorem w342055 (P : MvPolynomial σ ℤ) : w661807 (-P) = w661807 P := by
  simp [w661807, support_neg, Int.natAbs_neg]

private theorem w502933 (m : σ →₀ ℕ) (c : ℤ) :
    w661807 (monomial m c) = c.natAbs := by
  classical
  unfold w661807
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [coeff_monomial]

private theorem w991755 : w661807 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, w502933]; rfl

private theorem w396325 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w661807 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, w661807 (f j) := by
  classical
  refine Finset.induction_on s (by simp [w661807]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (w983077 _ _).trans (Nat.add_le_add_left ih _)

private theorem w366653 (P Q : MvPolynomial σ ℤ) :
    w661807 (P * Q) ≤ w661807 P * w661807 Q := by
  calc w661807 (P * Q)
      = w661807 (∑ a ∈ P.support, ∑ b ∈ Q.support,
          monomial (a + b) (P.coeff a * Q.coeff b)) := by
        congr 1
        conv_lhs => rw [P.as_sum, Q.as_sum]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, monomial_mul_monomial]
    _ ≤ ∑ a ∈ P.support, w661807 (∑ b ∈ Q.support,
          monomial (a + b) (P.coeff a * Q.coeff b)) := w396325 _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (w396325 _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun b _ => w502933 _ _))
    _ = w661807 P * w661807 Q := by
        unfold w661807
        rw [Finset.sum_mul]
        simp only [Int.natAbs_mul, Finset.mul_sum]

private theorem w370471 (P : MvPolynomial σ ℤ) (k : ℕ) :
    w661807 (P ^ k) ≤ w661807 P ^ k := by
  induction k with
  | zero => simp [w991755]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (w366653 _ _).trans (Nat.mul_le_mul_right _ ih)

private theorem w705428 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w661807 (∏ j ∈ s, f j) ≤ ∏ j ∈ s, w661807 (f j) := by
  classical
  refine Finset.induction_on s (by simp [w991755]) fun a s ha ih => ?_
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  exact (w366653 _ _).trans (Nat.mul_le_mul_left _ ih)

private theorem w327675 {P : MvPolynomial τ ℤ} {R : MvPolynomial σ ℤ}
    {e : (τ →₀ ℕ) → σ →₀ ℕ} (he : Function.Injective e) (h : ∀ d, P.coeff d = R.coeff (e d)) :
    w661807 P ≤ w661807 R := by
  classical
  calc w661807 P = ∑ m ∈ P.support.image e, (R.coeff m).natAbs := by
        rw [Finset.sum_image fun a _ b _ hab => he hab]
        exact Finset.sum_congr rfl fun d _ => by rw [h]
    _ ≤ w661807 R := Finset.sum_le_sum_of_subset fun m hm => by
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm
        rw [mem_support_iff, ← h]
        exact mem_support_iff.mp hd

private theorem w039140 {f g : σ →₀ ℕ} (h : f ≤ g) :
    (f.sum fun _ e => e) ≤ g.sum fun _ e => e := by
  have hg : g = f + (g - f) := (add_tsub_cancel_of_le h).symm
  conv_rhs => rw [hg]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Nat.le_add_right _ _

private theorem w027250 (m : σ →₀ ℕ) (i : σ) : m i ≤ m.sum fun _ e => e := by
  have h := w039140 (Finsupp.single_le_iff.mpr (le_refl (m i)))
  rwa [Finsupp.sum_single_index rfl] at h

private theorem w652168 (m : σ →₀ ℕ) (c : ℤ) :
    (monomial m c).totalDegree ≤ m.sum fun _ e => e := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [totalDegree_monomial _ hc]

private theorem w276424 {ι : Type} {g : ℕ} (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, v992012 g (f i)) :
    (∑ i ∈ s, f i).totalDegree ≤ g ∧ w661807 (∑ i ∈ s, f i) ≤ s.card * 2 ^ g := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => (hf i hi).1), ?_⟩
  refine (w396325 _ _).trans ?_
  rw [← smul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun i hi => (hf i hi).2

private theorem w244490 {b : ℕ} (Q : σ → MvPolynomial τ ℤ)
    (hQ : ∀ i, v992012 b (Q i)) (m : σ →₀ ℕ) (c : ℤ) :
    (aeval Q (monomial m c)).totalDegree ≤ b * m.sum (fun _ e => e) ∧
      w661807 (aeval Q (monomial m c)) ≤ c.natAbs * 2 ^ (b * m.sum fun _ e => e) := by
  rw [aeval_monomial, algebraMap_eq]
  have w728137 : m.prod (fun i k => Q i ^ k) = ∏ i ∈ m.support, Q i ^ m i := rfl
  have w795580 : (m.sum fun _ e => e) = ∑ i ∈ m.support, m i := rfl
  rw [w728137, w795580]
  constructor
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, Finset.mul_sum]
    refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (totalDegree_pow _ _).trans ?_
    rw [mul_comm b]
    exact Nat.mul_le_mul_left _ (hQ i).1
  · refine (w366653 _ _).trans ?_
    rw [C_apply, w502933]
    refine Nat.mul_le_mul_left _ ((w705428 _ _).trans ?_)
    calc ∏ i ∈ m.support, w661807 (Q i ^ m i) ≤ ∏ i ∈ m.support, (2 ^ b) ^ m i :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
            (fun i _ => (w370471 _ _).trans (Nat.pow_le_pow_left (hQ i).2 _))
      _ = 2 ^ (b * ∑ i ∈ m.support, m i) := by
          simp_rw [← pow_mul]
          rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]

private theorem w957480 (m : σ ⊕ τ →₀ ℕ) (c : ℤ) :
    sumAlgEquiv ℤ σ τ (monomial m c) =
      monomial (m.comapDomain Sum.inl Sum.inl_injective.injOn)
        (monomial (m.comapDomain Sum.inr Sum.inr_injective.injOn) c) := by
  simp only [sumAlgEquiv, AlgEquiv.trans_apply, ← single_eq_monomial]
  rw [AddMonoidAlgebra.domCongr_single, AddMonoidAlgebra.curryAlgEquiv_single]
  rfl

private theorem w672789 (R : MvPolynomial (σ ⊕ τ) ℤ) (a : σ →₀ ℕ)
    (b : τ →₀ ℕ) : ((sumAlgEquiv ℤ σ τ R).coeff a).coeff b = R.coeff (a.sumElim b) := by
  classical
  induction R using MvPolynomial.induction_on' with
  | monomial m c =>
    have key : m = a.sumElim b ↔ m.comapDomain Sum.inl Sum.inl_injective.injOn = a ∧
        m.comapDomain Sum.inr Sum.inr_injective.injOn = b := by
      constructor
      · rintro rfl
        constructor <;> ext <;> simp
      · rintro ⟨rfl, rfl⟩
        ext (i | i) <;> simp
    rw [w957480, coeff_monomial]
    by_cases h1 : m.comapDomain Sum.inl Sum.inl_injective.injOn = a <;>
      by_cases h2 : m.comapDomain Sum.inr Sum.inr_injective.injOn = b <;>
      simp [key, h1, h2, coeff_monomial]
  | add p q hp hq => simp [hp, hq]

private theorem w809582 (p : MvPolynomial σ ℤ) :
    optionEquivLeft ℤ σ (rename some p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, optionEquivLeft_X_some]

private theorem w842874 (R : MvPolynomial (Option σ) ℤ) {n : ℕ}
    (hn : (optionEquivLeft ℤ σ R).natDegree < n) :
    R = ∑ k ∈ range n, rename some ((optionEquivLeft ℤ σ R).coeff k) * X none ^ k := by
  apply (optionEquivLeft ℤ σ).injective
  simp only [map_sum, map_mul, map_pow, w809582, optionEquivLeft_X_none]
  exact Polynomial.as_sum_range_C_mul_X_pow' _ hn

private theorem w113725 (n : ℕ) : n ≤ 2 ^ n := Nat.lt_two_pow_self.le

variable {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem w814784 (h : g ≤ g') (hP : v992012 g P) : v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem w522420 (m : σ →₀ ℕ) (c : ℤ) (hm : (m.sum fun _ e => e) ≤ g)
    (hc : c.natAbs ≤ 2 ^ g) : v992012 g (monomial m c) :=
  w712935.mpr ⟨(w652168 m c).trans hm, by rwa [w502933]⟩

private theorem w231464 : v992012 g (0 : MvPolynomial σ ℤ) := by
  simpa using w522420 (σ := σ) (g := g) 0 0 (by simp) (by simp)

private theorem w721313 (i : σ) : v992012 1 (X i : MvPolynomial σ ℤ) :=
  w522420 _ _ (by simp) (by simp)

private theorem w191211 (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : v992012 g (C m : MvPolynomial σ ℤ) :=
  w522420 _ _ (by simp) hm

private theorem w480969 (hP : v992012 g P) : v992012 g (-P) := by
  rw [w712935] at *
  exact ⟨by rw [totalDegree_neg]; exact hP.1, by rw [w342055]; exact hP.2⟩

private theorem w996726 (hP : v992012 g P) (hQ : v992012 g Q) : v992012 (g + 1) (P + Q) := by
  rw [w712935] at *
  refine ⟨(totalDegree_add _ _).trans (max_le (hP.1.trans g.le_succ) (hQ.1.trans g.le_succ)),
    (w983077 P Q).trans ?_⟩
  rw [pow_succ]
  omega

private theorem w248387 (hP : v992012 g P) (hQ : v992012 g' Q) : v992012 (g + g') (P * Q) := by
  rw [w712935] at *
  refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hP.1 hQ.1), (w366653 _ _).trans ?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul hP.2 hQ.2

private theorem w266155 (hP : v992012 g P) (k : ℕ) : v992012 (k * g) (P ^ k) := by
  rw [w712935] at *
  refine ⟨(totalDegree_pow P k).trans (Nat.mul_le_mul_left k hP.1),
    (w370471 P k).trans ((Nat.pow_le_pow_left hP.2 k).trans_eq ?_)⟩
  rw [← pow_mul, mul_comm]

private theorem w954167 (hP : v992012 g P) (i : σ) : v992012 (2 * g) (pderiv i P) := by
  rw [w712935] at *
  have hsum : pderiv i P =
      ∑ m ∈ P.support, monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => pderiv_monomial
  rw [hsum]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (w652168 _ _).trans ((w039140 tsub_le_self).trans ?_)
    exact (le_totalDegree hm).trans (hP.1.trans (by omega))
  · refine (w396325 _ _).trans ?_
    calc ∑ m ∈ P.support, w661807 (monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * g := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [w502933, Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.mul_le_mul_left _ ((w027250 m i).trans ((le_totalDegree hm).trans hP.1))
      _ = w661807 P * g := by rw [w661807, Finset.sum_mul]
      _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul hP.2 (w113725 g)
      _ = 2 ^ (2 * g) := by rw [two_mul, pow_add]

private theorem w903527 (f : σ → τ) (hP : v992012 g P) : v992012 g (rename f P) := by
  rw [w712935] at *
  refine ⟨(totalDegree_rename_le f P).trans hP.1, le_trans ?_ hP.2⟩
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (w396325 _ _).trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
  rw [rename_monomial, w502933]

private theorem w611150 (P : MvPolynomial σ ℤ) :
    P.support.card ≤ w661807 P := by
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun m hm => Int.natAbs_pos.mpr (mem_support_iff.mp hm)

private theorem w459499 (hP : v992012 g P) (f : σ → MvPolynomial τ ℤ)
    (hf : ∀ i, v992012 g' (f i)) : v992012 (g + g * g') (aeval f P) := by
  have hsum : aeval f P = ∑ m ∈ P.support, aeval f (monomial m (P.coeff m)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  have hm : ∀ m ∈ P.support, g' * (m.sum fun _ e => e) ≤ g * g' := fun m hm => by
    rw [mul_comm g]
    exact Nat.mul_le_mul_left _ ((le_totalDegree hm).trans hP.1)
  rw [w712935] at *
  rw [hsum]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hmem => ?_)
    exact ((w244490 f hf m _).1.trans (hm m hmem)).trans (Nat.le_add_left _ _)
  · refine (w396325 _ _).trans ?_
    calc ∑ m ∈ P.support, w661807 (aeval f (monomial m (P.coeff m)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * 2 ^ (g * g') :=
          Finset.sum_le_sum fun m hmem => (w244490 f hf m _).2.trans
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (hm m hmem)))
      _ = w661807 P * 2 ^ (g * g') := by rw [w661807, Finset.sum_mul]
      _ ≤ 2 ^ g * 2 ^ (g * g') := Nat.mul_le_mul_right _ hP.2
      _ = 2 ^ (g + g * g') := by rw [pow_add]

private theorem w418337 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, v992012 g (f i)) : v992012 (g + s.card) (∑ i ∈ s, f i) := by
  obtain ⟨h1, h2⟩ := w276424 s f hf
  refine w712935.mpr ⟨h1.trans (Nat.le_add_right _ _), h2.trans ?_⟩
  rw [pow_add, mul_comm (2 ^ g)]
  exact Nat.mul_le_mul_right _ (w113725 _)

private theorem w524220 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, v992012 g (f i)) : v992012 (s.card * g) (∏ i ∈ s, f i) := by
  refine w712935.mpr ⟨(totalDegree_finsetProd _ _).trans ?_, (w705428 _ _).trans ?_⟩
  · rw [← smul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun i hi => (hf i hi).1
  · calc ∏ i ∈ s, w661807 (f i) ≤ ∏ _i ∈ s, 2 ^ g :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i hi => (hf i hi).2
      _ = 2 ^ (s.card * g) := by rw [Finset.prod_const, ← pow_mul, mul_comm]

private theorem w975226 [Fintype τ] [DecidableEq τ] (M : Matrix τ τ (MvPolynomial σ ℤ))
    (hM : ∀ i j, v992012 g (M i j)) : v992012 (Fintype.card τ * (g + Fintype.card τ)) M.det := by
  have w220495 : ∀ p : Equiv.Perm τ,
      v992012 (Fintype.card τ * g) (Equiv.Perm.sign p • ∏ i, M (p i) i) := by
    intro p
    have w728137 := w524220 Finset.univ (fun i => M (p i) i) fun i _ => hM _ _
    rw [Finset.card_univ] at w728137
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> rw [h]
    · simpa using w728137
    · rw [Units.neg_smul, one_smul]
      exact w480969 w728137
  rw [Matrix.det_apply]
  obtain ⟨h1, h2⟩ := w276424 Finset.univ _ fun p _ => w220495 p
  refine w712935.mpr ⟨h1.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)), h2.trans ?_⟩
  rw [Finset.card_univ, Fintype.card_perm]
  set n := Fintype.card τ
  calc n.factorial * 2 ^ (n * g) ≤ 2 ^ (n * n) * 2 ^ (n * g) := by
        refine Nat.mul_le_mul_right _ ((Nat.factorial_le_pow n).trans ?_)
        rw [pow_mul]
        exact Nat.pow_le_pow_left (w113725 n) n
    _ = 2 ^ (n * (g + n)) := by rw [← pow_add, mul_add, add_comm]

private theorem w887712 (R : MvPolynomial (σ ⊕ τ) ℤ) (hR : v992012 g R)
    (a : σ →₀ ℕ) : v992012 g ((sumAlgEquiv ℤ σ τ R).coeff a) := by
  rw [w712935] at *
  refine ⟨Finset.sup_le fun b hb => ?_,
    (w327675 (e := a.sumElim) ?_ (w672789 R a)).trans hR.2⟩
  · have hmem : a.sumElim b ∈ R.support := by
      rw [mem_support_iff, ← w672789]
      exact mem_support_iff.mp hb
    refine le_trans ?_ ((le_totalDegree hmem).trans hR.1)
    rw [Finsupp.sum_sumElim]
    exact Nat.le_add_left _ _
  · intro b b' h
    ext i
    simpa using DFunLike.congr_fun h (Sum.inr i)

private theorem w670129 (R : MvPolynomial (Option σ) ℤ) (hR : v992012 g R) :
    w596923 g (optionEquivLeft ℤ σ R) := by
  rw [w712935] at hR
  refine ⟨?_, fun k => w712935.mpr
    ⟨(totalDegree_coeff_optionEquivLeft_le (p := R) (i := k)).trans hR.1,
      (w327675 (e := fun d => d.optionElim k) ?_
      fun d => optionEquivLeft_coeff_coeff (p := R) (m := k) (d := d)).trans hR.2⟩⟩
  · rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree R none).trans hR.1
  · intro d d' h
    ext i
    simpa using DFunLike.congr_fun h (some i)

private theorem w244046 (R : MvPolynomial (Option σ) ℤ)
    (hq : w596923 g (optionEquivLeft ℤ σ R)) : v992012 (2 * g + 1) R := by
  rw [w842874 R (n := g + 1) (Nat.lt_succ_of_le hq.1), w712935]
  have hX : ∀ k, w661807 (X none ^ k : MvPolynomial (Option σ) ℤ) = 1 := fun k => by
    rw [X_pow_eq_monomial, w502933]
    rfl
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X_pow]
    have := (totalDegree_rename_le some _).trans (hq.2 k).1
    have := Finset.mem_range.mp hk
    omega
  · refine (w396325 _ _).trans ?_
    calc ∑ k ∈ range (g + 1),
          w661807 (rename some ((optionEquivLeft ℤ σ R).coeff k) * X none ^ k)
        ≤ ∑ _k ∈ range (g + 1), 2 ^ g := Finset.sum_le_sum fun k _ => by
          refine (w366653 _ _).trans ?_
          rw [hX, mul_one]
          exact (w712935.mp (w903527 some (hq.2 k))).2
      _ = (g + 1) * 2 ^ g := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ 2 ^ (g + 1) * 2 ^ g := Nat.mul_le_mul_right _ (w113725 _)
      _ = 2 ^ (2 * g + 1) := by rw [← pow_add]; ring_nf

theorem w951798 : w450958 := by
  intro σ τ g g' P Q
  refine ⟨w814784, w231464, w721313, w191211, w480969, w996726, w248387,
    w266155, w954167, fun hP f => w903527 f hP,
    fun hP => (w611150 P).trans (w712935.mp hP).2, w459499,
    fun s f hf => ⟨w418337 s f hf, w524220 s f hf⟩, fun M hM => w975226 M hM,
    w887712, w670129, w244046⟩

end w439130.V.w618655
