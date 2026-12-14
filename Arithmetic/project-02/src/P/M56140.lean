module
public import P.M51105
public import P.M13932

@[expose] public section

noncomputable section
namespace w439130.V.w618655
open MvPolynomial

section Norm
variable {σ : Type}

def w526300 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem w294745 {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)} (h : P.support ⊆ s) :
    w526300 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [notMem_support_iff.mp ha, Int.natAbs_zero]

theorem w187810 (P Q : MvPolynomial σ ℤ) : w526300 (P + Q) ≤ w526300 P + w526300 Q := by
  classical
  rw [w294745 (s := P.support ∪ Q.support) support_add,
    w294745 (P := P) Finset.subset_union_left,
    w294745 (P := Q) Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem w423254 (P : MvPolynomial σ ℤ) : w526300 (-P) = w526300 P := by
  simp [w526300, support_neg, Int.natAbs_neg]

theorem w856059 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w526300 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w526300 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w526300]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (w187810 _ _).trans (Nat.add_le_add_left ih _)

theorem w289370 (d : σ →₀ ℕ) (c : ℤ) : w526300 (monomial d c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [w526300, hc]
  · simp [w526300, support_monomial, hc]

theorem w582063 (a : σ →₀ ℕ) (c : ℤ) (Q : MvPolynomial σ ℤ) :
    w526300 (monomial a c * Q) ≤ c.natAbs * w526300 Q := by
  classical
  have hs : (monomial a c * Q).support ⊆ Q.support.image (a + ·) := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, coeff_monomial_mul'] at hm
    split_ifs at hm with ham
    · refine Finset.mem_image.2 ⟨m - a, ?_, add_tsub_cancel_of_le ham⟩
      rw [MvPolynomial.mem_support_iff]
      exact right_ne_zero_of_mul hm
    · exact absurd rfl hm
  rw [w294745 hs, Finset.sum_image fun x _ y _ h => add_left_cancel h, w526300,
    Finset.mul_sum]
  exact (Finset.sum_congr rfl fun b _ => by rw [coeff_monomial_mul, Int.natAbs_mul]).le

theorem w748342 (P Q : MvPolynomial σ ℤ) : w526300 (P * Q) ≤ w526300 P * w526300 Q := by
  calc w526300 (P * Q) = w526300 (∑ a ∈ P.support, monomial a (P.coeff a) * Q) := by
        rw [← Finset.sum_mul, ← as_sum]
    _ ≤ ∑ a ∈ P.support, w526300 (monomial a (P.coeff a) * Q) := w856059 _ _
    _ ≤ ∑ a ∈ P.support, (P.coeff a).natAbs * w526300 Q :=
        Finset.sum_le_sum fun a _ => w582063 _ _ _
    _ = w526300 P * w526300 Q := by rw [← Finset.sum_mul]; rfl

theorem w097468 {τ : Type} (f : σ → τ) (P : MvPolynomial σ ℤ) :
    w526300 (rename f P) ≤ w526300 P := by
  calc w526300 (rename f P) = w526300 (∑ a ∈ P.support, monomial (a.mapDomain f) (P.coeff a)) := by
        conv_lhs => rw [as_sum P]
        rw [map_sum]
        simp only [rename_monomial]
    _ ≤ ∑ a ∈ P.support, w526300 (monomial (a.mapDomain f) (P.coeff a)) := w856059 _ _
    _ = w526300 P := Finset.sum_congr rfl fun a _ => w289370 _ _

end Norm

section Bounded
variable {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

theorem w712935 : v992012 g P ↔ P.totalDegree ≤ g ∧ w526300 P ≤ 2 ^ g := Iff.rfl

theorem v992012.mono (h : g ≤ g') (hP : v992012 g P) : v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem w231464 (g : ℕ) : v992012 g (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp⟩

theorem w191211 (c : ℤ) (hc : c.natAbs ≤ 2 ^ g) : v992012 g (C c : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_C c).le.trans (Nat.zero_le g), ?_⟩
  change w526300 _ ≤ _
  rw [C_apply, w289370]
  exact hc

theorem w002415 (g : ℕ) : v992012 g (1 : MvPolynomial σ ℤ) := by
  rw [← C_1]
  exact w191211 1 (by simpa using Nat.one_le_two_pow)

theorem w766518 (i : σ) (N : ℕ) : v992012 N (X i ^ N : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X_pow], ?_⟩
  change w526300 _ ≤ _
  rw [X_pow_eq_monomial, w289370]
  exact Nat.one_le_two_pow

theorem w721313 (i : σ) : v992012 1 (X i : MvPolynomial σ ℤ) := by
  simpa using w766518 i 1

theorem v992012.v480196 (hP : v992012 g P) : v992012 g (-P) := by
  rw [w712935] at hP ⊢
  rwa [totalDegree_neg, w423254]

theorem v992012.add (hP : v992012 g P) (hQ : v992012 g Q) : v992012 (g + 1) (P + Q) := by
  rw [w712935] at hP hQ ⊢
  refine ⟨(totalDegree_add P Q).trans
    (max_le (hP.1.trans (Nat.le_succ g)) (hQ.1.trans (Nat.le_succ g))), ?_⟩
  calc w526300 (P + Q) ≤ w526300 P + w526300 Q := w187810 P Q
    _ ≤ 2 ^ g + 2 ^ g := Nat.add_le_add hP.2 hQ.2
    _ = 2 ^ (g + 1) := by rw [pow_succ, mul_two]

theorem v992012.v121055 (hP : v992012 g P) (hQ : v992012 g Q) : v992012 (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact hP.add hQ.v480196

theorem v992012.mul (hP : v992012 g P) (hQ : v992012 g' Q) : v992012 (g + g') (P * Q) := by
  rw [w712935] at hP hQ ⊢
  refine ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1), ?_⟩
  calc w526300 (P * Q) ≤ w526300 P * w526300 Q := w748342 P Q
    _ ≤ 2 ^ g * 2 ^ g' := Nat.mul_le_mul hP.2 hQ.2
    _ = 2 ^ (g + g') := (pow_add 2 g g').symm

theorem v992012.v078602 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, v992012 g (f i)) : v992012 (g + s.card) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w231464 g
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, ← add_assoc]
    exact ((h i (Finset.mem_insert_self i s)).mono (Nat.le_add_right g s.card)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem v992012.v227210 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, v992012 g (f i)) : v992012 (s.card * g) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w002415 0
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul,
      Nat.add_comm (s.card * g) g]
    exact (h i (Finset.mem_insert_self i s)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem v992012.rename {τ : Type} (f : σ → τ) (hP : v992012 g P) :
    v992012 g (MvPolynomial.rename f P) := by
  rw [w712935] at hP ⊢
  exact ⟨(totalDegree_rename_le f P).trans hP.1, (w097468 f P).trans hP.2⟩

theorem v992012.v282541 (i : σ) (hP : v992012 g P) :
    v992012 (2 * g) (MvPolynomial.pderiv i P) := by
  classical
  obtain ⟨w795580, hsum⟩ := hP
  have w788733 : MvPolynomial.pderiv i P =
      ∑ a ∈ P.support, monomial (a - Finsupp.single i 1) (P.coeff a * a i) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    simp only [pderiv_monomial]
  have w691160 : ∀ a ∈ P.support, Finsupp.degree a ≤ g :=
    fun a ha => (le_totalDegree ha).trans w795580
  rw [w788733]
  refine ⟨totalDegree_finsetSum_le fun a ha => ?_, ?_⟩
  · refine (totalDegree_monomial_le _ _).trans ((Finsupp.degree_mono tsub_le_self).trans ?_)
    exact (w691160 a ha).trans (Nat.le_mul_of_pos_left g two_pos)
  · refine (w856059 _ _).trans ?_
    simp only [w289370, Int.natAbs_mul, Int.natAbs_natCast]
    calc ∑ a ∈ P.support, (P.coeff a).natAbs * a i ≤ ∑ a ∈ P.support, (P.coeff a).natAbs * g :=
          Finset.sum_le_sum fun a ha =>
            Nat.mul_le_mul_left _ ((Finsupp.le_degree i a).trans (w691160 a ha))
      _ = w526300 P * g := by rw [w526300, Finset.sum_mul]
      _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul hsum Nat.lt_two_pow_self.le
      _ = 2 ^ (2 * g) := by rw [← pow_add, two_mul]

theorem v992012.det {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n (MvPolynomial σ ℤ))
    (h : ∀ i j, v992012 g (M i j)) : v992012 (Fintype.card n * (g + Fintype.card n)) M.det := by
  classical
  set N := Fintype.card n with hN
  have w728137 : ∀ τ : Equiv.Perm n, v992012 (N * g) (∏ i, M (τ i) i) := fun τ => by
    simpa using v992012.v227210 Finset.univ (fun i => M (τ i) i) fun i _ => h _ _
  have w220495 : ∀ τ : Equiv.Perm n,
      v992012 (N * g) (Equiv.Perm.sign τ • ∏ i, M (τ i) i) := fun τ => by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;> rw [hs]
    · simpa using w728137 τ
    · simpa [Units.neg_smul] using (w728137 τ).v480196
  have hfac : N.factorial ≤ 2 ^ (N * N) :=
    calc N.factorial ≤ N ^ N := Nat.factorial_le_pow _
      _ ≤ (2 ^ N) ^ N := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ (N * N) := by rw [← pow_mul]
  rw [Matrix.det_apply]
  refine ⟨totalDegree_finsetSum_le fun τ _ => ?_, ?_⟩
  · exact (w220495 τ).1.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  · refine (w856059 _ _).trans ?_
    calc _ ≤ ∑ w354584 : Equiv.Perm n, 2 ^ (N * g) := Finset.sum_le_sum fun τ _ => (w220495 τ).2
      _ = N.factorial * 2 ^ (N * g) := by simp [hN, Fintype.card_perm]
      _ ≤ 2 ^ (N * N) * 2 ^ (N * g) := Nat.mul_le_mul_right _ hfac
      _ = 2 ^ (N * (g + N)) := by rw [← pow_add, mul_add, add_comm]

theorem v992012.w668931 {R : MvPolynomial (Option σ) ℤ} (hR : v992012 g R)
    (k : ℕ) : v992012 g ((optionEquivLeft ℤ σ R).coeff k) := by
  classical
  refine ⟨(totalDegree_coeff_optionEquivLeft_le (p := R) (i := k)).trans hR.1, ?_⟩
  set w879198 := (optionEquivLeft ℤ σ R).coeff k
  have hinj : Function.Injective fun d : σ →₀ ℕ => d.optionElim k :=
    Function.LeftInverse.injective (g := Finsupp.some) fun d => Finsupp.some_optionElim k d
  calc ∑ d ∈ w879198.support, (w879198.coeff d).natAbs
        = ∑ d ∈ w879198.support, (R.coeff (d.optionElim k)).natAbs :=
          Finset.sum_congr rfl fun d _ => by rw [optionEquivLeft_coeff_coeff]
    _ = ∑ e ∈ w879198.support.image fun d => d.optionElim k, (R.coeff e).natAbs :=
          (Finset.sum_image (f := fun e => (R.coeff e).natAbs) fun a _ b _ hab => hinj hab).symm
    _ ≤ ∑ e ∈ R.support, (R.coeff e).natAbs := by
          refine Finset.sum_le_sum_of_subset fun e he => ?_
          obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
          rw [MvPolynomial.mem_support_iff, ← optionEquivLeft_coeff_coeff]
          exact MvPolynomial.mem_support_iff.mp hd
    _ ≤ 2 ^ g := hR.2

theorem v992012.w180678 {F : Type} [Field F] [CharZero F] {x : σ → F}
    (hP : v992012 g P) (h0 : P ≠ 0) (hx : aeval x P = 0) (hg : g * (g + 1) ≤ g') :
    ∃ (H : MvPolynomial σ ℤ) (s : σ), v992012 g' H ∧ aeval x H = 0 ∧
      aeval x (MvPolynomial.pderiv s H) ≠ 0 := by
  obtain ⟨H, s, hd, hc, hH, hs⟩ :=
    w387988.w607049.w618655.w291663.w180678 x h0 hP.1 hP.2 hx
  refine ⟨H, s, ⟨hd.trans ((Nat.le_mul_of_pos_right g g.succ_pos).trans hg), hc.trans ?_⟩, hH,
    hs⟩
  calc 2 ^ g * g ^ g ≤ 2 ^ g * 2 ^ (g * g) := by
        rw [pow_mul]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le g)
    _ = 2 ^ (g * (g + 1)) := by rw [← pow_add]; congr 1; ring
    _ ≤ 2 ^ g' := Nat.pow_le_pow_right two_pos hg

end Bounded

section Mono
variable {g g' : ℕ}

theorem w536890.mono {σ F : Type} [CommRing F] {t : σ → F} (h : g ≤ g')
    (ht : w536890 g t) : w536890 g' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, hb.mono h, hz⟩

theorem w854558.mono {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x :=
  w536890.mono h hx

theorem w913216.mono {τ K : Type} [CommRing K] {w : τ → K} {x : K} (h : g ≤ g')
    (hx : w913216 g w x) : w913216 g' w x := by
  obtain ⟨p, q, hp, hq, w713276, heq⟩ := hx
  exact ⟨p, q, hp.mono h, hq.mono h, w713276, heq⟩

end Mono

end w439130.V.w618655
