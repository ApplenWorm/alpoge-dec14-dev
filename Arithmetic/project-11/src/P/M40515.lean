import P.M34407

namespace w403962.w003258

open MvPolynomial w439130.V.w618655

variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private def w661807 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem w572046 {S : Finset (σ →₀ ℕ)} (h : P.support ⊆ S) :
    w661807 P = ∑ m ∈ S, (P.coeff m).natAbs :=
  Finset.sum_subset h fun m _ hm => by rw [notMem_support_iff.mp hm, Int.natAbs_zero]

private theorem w983077 (P Q : MvPolynomial σ ℤ) :
    w661807 (P + Q) ≤ w661807 P + w661807 Q := by
  classical
  rw [w572046 support_add,
    w572046 (Finset.subset_union_left (s₂ := Q.support)),
    w572046 (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private theorem w342055 (P : MvPolynomial σ ℤ) : w661807 (-P) = w661807 P := by
  simp [w661807]

private theorem w502933 (m : σ →₀ ℕ) (c : ℤ) :
    w661807 (monomial m c) = c.natAbs := by
  classical
  rw [w661807, support_monomial]
  split_ifs with h <;> simp [h]

private theorem w991755 : w661807 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, w502933, Int.natAbs_one]

private theorem w396325 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w661807 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, w661807 (f j) :=
  Finset.le_sum_of_subadditive w661807 (by simp [w661807]) w983077 s f

private theorem w366653 (P Q : MvPolynomial σ ℤ) :
    w661807 (P * Q) ≤ w661807 P * w661807 Q := by
  calc w661807 (P * Q)
      = w661807 (∑ a ∈ P.support, ∑ b ∈ Q.support,
          monomial (a + b) (P.coeff a * Q.coeff b)) := by
        conv_lhs => rw [P.as_sum, Q.as_sum]
        simp_rw [Finset.sum_mul, Finset.mul_sum, monomial_mul_monomial]
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        (w396325 _ _).trans <| Finset.sum_le_sum fun a _ =>
          (w396325 _ _).trans_eq (Finset.sum_congr rfl fun b _ => w502933 _ _)
    _ = w661807 P * w661807 Q := by
        simp only [w661807, Int.natAbs_mul, Finset.sum_mul_sum]

private theorem w705428 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w661807 (∏ j ∈ s, f j) ≤ ∏ j ∈ s, w661807 (f j) :=
  Finset.le_prod_of_submultiplicative w661807 w991755.le w366653 s f

private theorem w370471 (P : MvPolynomial σ ℤ) (k : ℕ) :
    w661807 (P ^ k) ≤ w661807 P ^ k := by
  simpa using w705428 (Finset.range k) fun _ => P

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

private theorem w611150 (P : MvPolynomial σ ℤ) :
    P.support.card ≤ w661807 P := by
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun m hm => Int.natAbs_pos.mpr (mem_support_iff.mp hm)

private theorem w640429 {b : ℕ} (f : σ → MvPolynomial τ ℤ)
    (hf : ∀ i, v992012 b (f i)) (m : σ →₀ ℕ) (c : ℤ) :
    (aeval f (monomial m c)).totalDegree ≤ b * m.sum (fun _ e => e) ∧
      w661807 (aeval f (monomial m c)) ≤ c.natAbs * 2 ^ (b * m.sum fun _ e => e) := by
  have w795580 : (m.sum fun _ e => e) = ∑ i ∈ m.support, m i := rfl
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod, w795580, Finset.mul_sum]
  constructor
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (totalDegree_pow _ _).trans (by rw [mul_comm b]; exact Nat.mul_le_mul_left _ (hf i).1)
  · refine (w366653 _ _).trans ?_
    rw [C_apply, w502933, ← Finset.prod_pow_eq_pow_sum]
    refine Nat.mul_le_mul_left _ ((w705428 _ _).trans ?_)
    refine Finset.prod_le_prod fun i _ => (w370471 _ _).trans ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left (hf i).2 _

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
    R = ∑ k ∈ Finset.range n, rename some ((optionEquivLeft ℤ σ R).coeff k) * X none ^ k := by
  apply (optionEquivLeft ℤ σ).injective
  simp only [map_sum, map_mul, map_pow, w809582, optionEquivLeft_X_none]
  exact Polynomial.as_sum_range_C_mul_X_pow' _ hn

theorem _root_.w439130.V.w618655.v992012.mono (hP : v992012 g P) (h : g ≤ g') : v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem _root_.w439130.V.w618655.v992012.v466343 (m : σ →₀ ℕ) (c : ℤ) (hm : (m.sum fun _ e => e) ≤ g)
    (hc : c.natAbs ≤ 2 ^ g) : v992012 g (MvPolynomial.monomial m c) :=
  ⟨(totalDegree_monomial_le m c).trans hm, (w502933 m c).trans_le hc⟩

theorem _root_.w439130.V.w618655.v992012.v665726 (g : ℕ) : v992012 g (0 : MvPolynomial σ ℤ) := by
  simp [v992012]

theorem _root_.w439130.V.w618655.v992012.v122109 (g : ℕ) : v992012 g (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, w991755.trans_le Nat.one_le_two_pow⟩

theorem _root_.w439130.V.w618655.v992012.X (i : σ) : v992012 1 (MvPolynomial.X i : MvPolynomial σ ℤ) :=
  v992012.v466343 _ _ (by simp) (by simp)

theorem _root_.w439130.V.w618655.v992012.C {m : ℤ} (hm : m.natAbs ≤ 2 ^ g) :
    v992012 g (MvPolynomial.C m : MvPolynomial σ ℤ) :=
  v992012.v466343 _ _ (by simp) hm

theorem _root_.w439130.V.w618655.v992012.v480196 (hP : v992012 g P) : v992012 g (-P) :=
  ⟨(totalDegree_neg P).trans_le hP.1, (w342055 P).trans_le hP.2⟩

theorem _root_.w439130.V.w618655.v992012.add (hP : v992012 g P) (hQ : v992012 g Q) :
    v992012 (g + 1) (P + Q) := by
  refine ⟨(totalDegree_add _ _).trans (max_le (hP.1.trans g.le_succ) (hQ.1.trans g.le_succ)),
    (w983077 P Q).trans ?_⟩
  have := hP.2
  have := hQ.2
  rw [pow_succ]
  unfold w661807
  omega

theorem _root_.w439130.V.w618655.v992012.mul (hP : v992012 g P) (hQ : v992012 g' Q) :
    v992012 (g + g') (P * Q) :=
  ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hP.1 hQ.1),
    (w366653 _ _).trans ((Nat.mul_le_mul hP.2 hQ.2).trans_eq (pow_add _ _ _).symm)⟩

theorem _root_.w439130.V.w618655.v992012.pow (hP : v992012 g P) (k : ℕ) : v992012 (k * g) (P ^ k) := by
  refine ⟨(totalDegree_pow P k).trans (Nat.mul_le_mul_left k hP.1),
    (w370471 P k).trans ((Nat.pow_le_pow_left hP.2 k).trans_eq ?_)⟩
  rw [← pow_mul, mul_comm]

theorem _root_.w439130.V.w618655.v992012.v282541 (hP : v992012 g P) (i : σ) :
    v992012 (2 * g) (MvPolynomial.pderiv i P) := by
  have hsum : MvPolynomial.pderiv i P =
      ∑ m ∈ P.support, MvPolynomial.monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => pderiv_monomial
  rw [hsum]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (totalDegree_monomial_le _ _).trans ((Finsupp.degree_mono tsub_le_self).trans ?_)
    exact (le_totalDegree hm).trans (hP.1.trans (by omega))
  · refine (w396325 _ _).trans ?_
    calc ∑ m ∈ P.support,
          w661807 (MvPolynomial.monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * g := Finset.sum_le_sum fun m hm => by
          rw [w502933, Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.mul_le_mul_left _
            ((monomial_le_degreeOf i hm).trans ((degreeOf_le_totalDegree P i).trans hP.1))
      _ = w661807 P * g := Finset.sum_mul .. |>.symm
      _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul hP.2 Nat.lt_two_pow_self.le
      _ = 2 ^ (2 * g) := by rw [two_mul, pow_add]

theorem _root_.w439130.V.w618655.v992012.rename (f : σ → τ) (hP : v992012 g P) :
    v992012 g (MvPolynomial.rename f P) := by
  refine ⟨(totalDegree_rename_le f P).trans hP.1, le_trans ?_ hP.2⟩
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (w396325 _ _).trans_eq (Finset.sum_congr rfl fun m _ => ?_)
  rw [rename_monomial, w502933]

theorem _root_.w439130.V.w618655.v992012.w797177 (hP : v992012 g P) : P.support.card ≤ 2 ^ g :=
  (w611150 P).trans hP.2

theorem _root_.w439130.V.w618655.v992012.aeval (hP : v992012 g P) (f : σ → MvPolynomial τ ℤ)
    (hf : ∀ i, v992012 g' (f i)) : v992012 (g + g * g') (MvPolynomial.aeval f P) := by
  have hsum : MvPolynomial.aeval f P =
      ∑ m ∈ P.support, MvPolynomial.aeval f (MvPolynomial.monomial m (P.coeff m)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  have hm : ∀ m ∈ P.support, g' * (m.sum fun _ e => e) ≤ g * g' := fun m hm => by
    rw [mul_comm g]
    exact Nat.mul_le_mul_left _ ((le_totalDegree hm).trans hP.1)
  rw [hsum]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hmem => ?_)
    exact ((w640429 f hf m _).1.trans (hm m hmem)).trans (Nat.le_add_left _ _)
  · refine (w396325 _ _).trans ?_
    calc ∑ m ∈ P.support, w661807 (MvPolynomial.aeval f (MvPolynomial.monomial m (P.coeff m)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * 2 ^ (g * g') :=
          Finset.sum_le_sum fun m hmem => (w640429 f hf m _).2.trans
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (hm m hmem)))
      _ = w661807 P * 2 ^ (g * g') := Finset.sum_mul .. |>.symm
      _ ≤ 2 ^ (g + g * g') := (Nat.mul_le_mul_right _ hP.2).trans_eq (pow_add _ _ _).symm

theorem _root_.w439130.V.w618655.v992012.v078602 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, v992012 g (f i)) : v992012 (g + s.card) (∑ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun i hi => (hf i hi).1.trans (Nat.le_add_right _ _)),
    (w396325 _ _).trans ?_⟩
  calc ∑ i ∈ s, w661807 (f i) ≤ s.card * 2 ^ g := Finset.sum_le_card_nsmul _ _ _ fun i hi =>
        (hf i hi).2
    _ ≤ 2 ^ s.card * 2 ^ g := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2 ^ (g + s.card) := by rw [pow_add, mul_comm]

theorem _root_.w439130.V.w618655.v992012.v227210 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, v992012 g (f i)) : v992012 (s.card * g) (∏ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetProd _ _).trans ?_, (w705428 _ _).trans ?_⟩
  · exact Finset.sum_le_card_nsmul _ _ _ fun i hi => (hf i hi).1
  · calc ∏ i ∈ s, w661807 (f i) ≤ ∏ _i ∈ s, 2 ^ g := Finset.prod_le_prod fun i hi => (hf i hi).2
      _ = 2 ^ (s.card * g) := by rw [Finset.prod_const, ← pow_mul, mul_comm]

theorem _root_.w439130.V.w618655.v992012.det [Fintype τ] [DecidableEq τ]
    (M : Matrix τ τ (MvPolynomial σ ℤ)) (hM : ∀ i j, v992012 g (M i j)) :
    v992012 (Fintype.card τ * (g + Fintype.card τ)) M.det := by
  set n := Fintype.card τ
  have w220495 (p : Equiv.Perm τ) : v992012 (n * g) (Equiv.Perm.sign p • ∏ i, M (p i) i) := by
    have w728137 := v992012.v227210 Finset.univ (fun i => M (p i) i) fun i _ => hM _ _
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h
    · simpa [h] using w728137
    · simpa [h] using w728137.v480196
  rw [Matrix.det_apply]
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun p _ =>
    (w220495 p).1.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))),
    (w396325 _ _).trans ?_⟩
  calc ∑ p : Equiv.Perm τ, w661807 (Equiv.Perm.sign p • ∏ i, M (p i) i)
      ≤ n.factorial * 2 ^ (n * g) :=
        (Finset.sum_le_card_nsmul _ _ _ fun p _ => (w220495 p).2).trans_eq
          (by rw [Finset.card_univ, Fintype.card_perm, smul_eq_mul])
    _ ≤ 2 ^ (n * n) * 2 ^ (n * g) := by
        refine Nat.mul_le_mul_right _ ((Nat.factorial_le_pow n).trans ?_)
        rw [pow_mul]
        exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
    _ = 2 ^ (n * (g + n)) := by rw [← pow_add, mul_add, add_comm]

theorem _root_.w439130.V.w618655.v992012.w261556 (R : MvPolynomial (σ ⊕ τ) ℤ)
    (hR : v992012 g R) (a : σ →₀ ℕ) : v992012 g ((sumAlgEquiv ℤ σ τ R).coeff a) := by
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

theorem _root_.w439130.V.w618655.v992012.w012506 (R : MvPolynomial (Option σ) ℤ)
    (hR : v992012 g R) : w596923 g (optionEquivLeft ℤ σ R) := by
  refine ⟨?_, fun k => ⟨(totalDegree_coeff_optionEquivLeft_le (p := R) (i := k)).trans hR.1,
    (w327675 (e := fun d => d.optionElim k) ?_
      fun d => optionEquivLeft_coeff_coeff (p := R) (m := k) (d := d)).trans hR.2⟩⟩
  · rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree R none).trans hR.1
  · intro d d' h
    ext i
    simpa using DFunLike.congr_fun h (some i)

theorem _root_.w439130.V.w618655.v992012.w895343 (R : MvPolynomial (Option σ) ℤ)
    (hR : w596923 g (optionEquivLeft ℤ σ R)) : v992012 (2 * g + 1) R := by
  rw [w842874 R (n := g + 1) (Nat.lt_succ_of_le hR.1)]
  have hX (k : ℕ) : w661807 (MvPolynomial.X none ^ k : MvPolynomial (Option σ) ℤ) = 1 := by
    rw [X_pow_eq_monomial, w502933, Int.natAbs_one]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X_pow]
    have := (totalDegree_rename_le some _).trans (hR.2 k).1
    have := Finset.mem_range.mp hk
    omega
  · refine (w396325 _ _).trans ?_
    calc ∑ k ∈ Finset.range (g + 1), w661807
          (MvPolynomial.rename some ((optionEquivLeft ℤ σ R).coeff k) * MvPolynomial.X none ^ k)
        ≤ ∑ _k ∈ Finset.range (g + 1), 2 ^ g := Finset.sum_le_sum fun k _ =>
          (w366653 _ _).trans (by rw [hX, mul_one]; exact ((hR.2 k).rename some).2)
      _ = (g + 1) * 2 ^ g := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ 2 ^ (g + 1) * 2 ^ g := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = 2 ^ (2 * g + 1) := by rw [← pow_add]; ring_nf

theorem w086888 : w450958 := fun _ _ _ _ _ _ =>
  ⟨fun h hP => hP.mono h, .v665726 _, .X, fun _ => .C, .v480196, .add, .mul, .pow, .v282541,
    fun hP f => hP.rename f, v992012.w797177, v992012.aeval,
    fun s f hf => ⟨.v078602 s f hf, .v227210 s f hf⟩, fun M hM => .det M hM,
    v992012.w261556, v992012.w012506,
    v992012.w895343⟩

theorem _root_.w439130.V.w618655.w596923.mono {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : w596923 g q) (h : g ≤ g') : w596923 g' q :=
  ⟨hq.1.trans h, fun k => (hq.2 k).mono h⟩

theorem _root_.w439130.V.w618655.w536890.mono {F : Type} [CommRing F] {t : σ → F} {e e' : ℕ}
    (ht : w536890 e t) (h : e ≤ e') : w536890 e' t :=
  let ⟨H, hH, hb, hz⟩ := ht; ⟨H, hH, hb.mono h, hz⟩

theorem _root_.w439130.V.w618655.w854558.mono {K : Type} [CommRing K] {y : τ → K} {x : K}
    (hx : w854558 g y x) (h : g ≤ g') : w854558 g' y x :=
  w536890.mono hx h

theorem _root_.w439130.V.w618655.w913216.mono {K : Type} [CommRing K] {w : τ → K} {x : K}
    (hx : w913216 g w x) (h : g ≤ g') : w913216 g' w x :=
  let ⟨a, b, ha, hb, w713276, he⟩ := hx; ⟨a, b, ha.mono h, hb.mono h, w713276, he⟩

theorem _root_.w439130.V.w618655.w198150.w889322.mono (E : w198150) {ι : Type} [Fintype ι] {w : ι → E.K}
    (hw : E.w889322 g w) (h : g ≤ g') : E.w889322 g' w :=
  ⟨hw.1.trans h, hw.2.1.trans h, fun l => (hw.2.2 l).mono h⟩

end w403962.w003258
