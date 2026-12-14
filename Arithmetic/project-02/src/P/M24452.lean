import P.M15797

noncomputable section

open MvPolynomial w439130.V.w618655

namespace w439130.w705092.w541206.v228379

private def w191120 {σ : Type} (m : σ →₀ ℕ) : ℕ := m.sum fun _ e => e

private lemma w713966 {σ : Type} (a b : σ →₀ ℕ) : w191120 (a + b) = w191120 a + w191120 b :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private lemma w431515 {σ : Type} (m : Option σ →₀ ℕ) : w191120 m = m none + w191120 m.some :=
  Finsupp.sum_option_index m _ (fun _ => rfl) (fun _ _ _ => rfl)

private def v668546 {σ : Type} (c : ℕ) (P : MvPolynomial σ ℤ) : ℕ :=
  ∑ m ∈ P.support, (P.coeff m).natAbs * c ^ w191120 m

private lemma w476565 {σ : Type} (c : ℕ) (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : v668546 c P = ∑ m ∈ S, (P.coeff m).natAbs * c ^ w191120 m := by
  unfold v668546
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff.mp hm]
  simp

private lemma w505958 {σ : Type} (c : ℕ) (P Q : MvPolynomial σ ℤ) :
    v668546 c (P + Q) ≤ v668546 c P + v668546 c Q := by
  classical
  rw [w476565 c (P + Q) (support_add (p := P) (q := Q)),
    w476565 c P Finset.subset_union_left, w476565 c Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [show (P + Q).coeff m = P.coeff m + Q.coeff m by simp, ← add_mul]
  exact Nat.mul_le_mul_right _ (Int.natAbs_add_le _ _)

private lemma w391246 {σ : Type} (c : ℕ) : v668546 c (0 : MvPolynomial σ ℤ) = 0 := by
  simp [v668546]

private lemma w172763 {σ ι : Type} (c : ℕ) (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    v668546 c (∑ i ∈ s, f i) ≤ ∑ i ∈ s, v668546 c (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w391246]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (w505958 c _ _).trans (Nat.add_le_add_left ih _)

private lemma w715095 {σ : Type} (c : ℕ) (m : σ →₀ ℕ) (a : ℤ) :
    v668546 c (monomial m a) = a.natAbs * c ^ w191120 m := by
  classical
  rw [w476565 c _ support_monomial_subset]
  simp

private lemma w782150 {σ : Type} (c : ℕ) (P : MvPolynomial σ ℤ) : v668546 c (-P) = v668546 c P := by
  simp [v668546]

private lemma w439779 {σ : Type} (c : ℕ) (P Q : MvPolynomial σ ℤ) :
    v668546 c (P * Q) ≤ v668546 c P * v668546 c Q := by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (w172763 c _ _).trans ?_
  rw [v668546, v668546, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (w172763 c _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [monomial_mul_monomial, w715095, w713966, Int.natAbs_mul, pow_add]
  exact le_of_eq (by ring)

section Seminorm

variable {R σ : Type} [CommRing R] (γ : σ → R)

private def w373375 (a : R) : Set ℕ := {n | ∃ P : MvPolynomial σ ℤ, aeval γ P = a ∧ v668546 2 P ≤ n}

private lemma w050952 {a : R} {P : MvPolynomial σ ℤ} (h : aeval γ P = a) :
    sInf (w373375 γ a) ≤ v668546 2 P :=
  Nat.sInf_le ⟨P, h, le_rfl⟩

private lemma w043549 (hγ : Function.Surjective (aeval γ : MvPolynomial σ ℤ → R)) (a : R) :
    ∃ P : MvPolynomial σ ℤ, aeval γ P = a ∧ v668546 2 P ≤ sInf (w373375 γ a) := by
  obtain ⟨P, hP⟩ := hγ a
  exact Nat.sInf_mem (s := w373375 γ a) ⟨_, P, hP, le_rfl⟩

private lemma w719177 (hγ : Function.Surjective (aeval γ : MvPolynomial σ ℤ → R)) (a : R) :
    sInf (w373375 γ (-a)) ≤ sInf (w373375 γ a) := by
  obtain ⟨P, hP, hw⟩ := w043549 γ hγ a
  refine (w050952 γ (P := -P) (by rw [map_neg, hP])).trans ?_
  rwa [w782150]

private def w403265 (hγ : Function.Surjective (aeval γ : MvPolynomial σ ℤ → R)) : RingSeminorm R where
  toFun a := ((sInf (w373375 γ a) : ℕ) : ℝ)
  map_zero' := by
    have h := w050952 γ (P := 0) (map_zero _)
    rw [w391246] at h
    simp [Nat.le_zero.mp h]
  add_le' a b := by
    obtain ⟨P, hP, hwP⟩ := w043549 γ hγ a
    obtain ⟨Q, hQ, w823039⟩ := w043549 γ hγ b
    have h := w050952 γ (P := P + Q) (by rw [map_add, hP, hQ])
    exact_mod_cast h.trans ((w505958 2 P Q).trans (Nat.add_le_add hwP w823039))
  neg' a := by
    have h := w719177 γ hγ (-a)
    rw [neg_neg] at h
    exact_mod_cast le_antisymm (w719177 γ hγ a) h
  mul_le' a b := by
    obtain ⟨P, hP, hwP⟩ := w043549 γ hγ a
    obtain ⟨Q, hQ, w823039⟩ := w043549 γ hγ b
    have h := w050952 γ (P := P * Q) (by rw [map_mul, hP, hQ])
    exact_mod_cast h.trans ((w439779 2 P Q).trans (Nat.mul_le_mul hwP w823039))

private lemma w044528 (hγ : Function.Surjective (aeval γ : MvPolynomial σ ℤ → R)) (a : R) :
    w403265 γ hγ a = ((sInf (w373375 γ a) : ℕ) : ℝ) := rfl

end Seminorm

private lemma w914267 {σ : Type} {P : MvPolynomial σ ℤ} {s : ℕ} (h : v668546 2 P ≤ 2 ^ s) :
    v992012 s P := by
  refine ⟨Finset.sup_le fun m hm => ?_, ?_⟩
  · have hc : 1 ≤ (P.coeff m).natAbs := Int.natAbs_pos.mpr (mem_support_iff.mp hm)
    have hm' : 2 ^ w191120 m ≤ 2 ^ s :=
      calc 2 ^ w191120 m ≤ (P.coeff m).natAbs * 2 ^ w191120 m := Nat.le_mul_of_pos_left _ hc
        _ ≤ v668546 2 P := Finset.single_le_sum (f := fun m => (P.coeff m).natAbs * 2 ^ w191120 m)
            (fun _ _ => Nat.zero_le _) hm
        _ ≤ 2 ^ s := h
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp hm'
  · refine le_trans (Finset.sum_le_sum fun m _ => ?_) h
    exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

private lemma w666372 {R σ : Type} [CommRing R] (x : σ → R) (t : R) (m : Option σ →₀ ℕ) :
    (m.prod fun o e => (fun o => o.elim t x) o ^ e) = t ^ m none * m.some.prod fun i e => x i ^ e :=
  Finsupp.prod_option_index m _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

private lemma w149842 {σ : Type} (N s : ℕ) (P : MvPolynomial (Option σ) ℤ) (hP : v992012 s P) :
    ∃ P₀ : MvPolynomial σ ℤ, v992012 (s * (N + 1)) P₀ ∧
      ∀ (R : Type) [CommRing R] (x : σ → R) (t : R), N * t = 1 →
        aeval x P₀ = N ^ s * aeval (fun o => o.elim t x) P := by
  have w795580 : ∀ m ∈ P.support, w191120 m ≤ s := fun m hm => (le_totalDegree hm).trans hP.1
  refine ⟨∑ m ∈ P.support, monomial m.some (P.coeff m * (N : ℤ) ^ (s - m none)), ⟨?_, ?_⟩, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (totalDegree_monomial_le _ _).trans ?_
    have h := w795580 m hm
    rw [w431515] at h
    exact (show w191120 m.some ≤ s by omega).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · have hN : (N + 1) ^ s ≤ 2 ^ (N * s) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_two_pow_self) _
    have hw : v668546 1 (∑ m ∈ P.support, monomial m.some (P.coeff m * (N : ℤ) ^ (s - m none))) ≤
        (N + 1) ^ s * 2 ^ s := by
      refine (w172763 1 _ _).trans ?_
      calc ∑ m ∈ P.support, v668546 1 (monomial m.some (P.coeff m * (N : ℤ) ^ (s - m none)))
          ≤ ∑ m ∈ P.support, (N + 1) ^ s * (P.coeff m).natAbs := by
            refine Finset.sum_le_sum fun m _ => ?_
            rw [w715095, one_pow, mul_one, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
              mul_comm]
            exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (Nat.le_succ N) _).trans
              (Nat.pow_le_pow_right (Nat.succ_pos N) (Nat.sub_le _ _)))
        _ = (N + 1) ^ s * ∑ m ∈ P.support, (P.coeff m).natAbs := by rw [Finset.mul_sum]
        _ ≤ (N + 1) ^ s * 2 ^ s := Nat.mul_le_mul_left _ hP.2
    have h1 : ∀ Q : MvPolynomial σ ℤ, ∑ a ∈ Q.support, (Q.coeff a).natAbs = v668546 1 Q := by
      intro Q; simp [v668546]
    rw [h1]
    refine hw.trans ((Nat.mul_le_mul_right _ hN).trans (le_of_eq ?_))
    rw [← pow_add]
    ring_nf
  · intro R _ x t h
    conv_rhs => rw [P.as_sum]
    simp only [map_sum, aeval_monomial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hk : m none ≤ s := by
      have := w795580 m hm
      rw [w431515] at this
      omega
    have key : (N : R) ^ s * t ^ m none = (N : R) ^ (s - m none) := by
      have hs : (N : R) ^ s = (N : R) ^ (s - m none) * (N : R) ^ m none := by
        rw [← pow_add, Nat.sub_add_cancel hk]
      rw [hs, mul_assoc, ← mul_pow, h, one_pow, mul_one]
    rw [w666372]
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    linear_combination (-((P.coeff m : R) * m.some.prod fun i e => x i ^ e)) * key

theorem w419338 : w876302 := by
  refine ⟨fun R σ _ γ hγ => ⟨w403265 γ hγ, ?_, fun i => ?_, fun a s ha => ?_⟩,
    fun σ N s P hP => w149842 N s P hP⟩
  · rw [w044528]
    have h := w050952 γ (P := 1) (map_one _)
    have h1 : v668546 2 (1 : MvPolynomial σ ℤ) = 1 := by
      rw [← C_1, C_apply, w715095]
      simp [w191120]
    rw [h1] at h
    exact_mod_cast h
  · rw [w044528]
    have h := w050952 γ (P := X i) (aeval_X γ i)
    have h2 : v668546 2 (X i : MvPolynomial σ ℤ) = 2 := by
      rw [X, w715095]
      simp [w191120]
    rw [h2] at h
    exact_mod_cast h
  · rw [w044528] at ha
    obtain ⟨P, hP, hw⟩ := w043549 γ hγ a
    have ha' : sInf (w373375 γ a) ≤ 2 ^ s := by exact_mod_cast ha
    refine ⟨P, ?_, hP⟩
    have hb := w914267 (hw.trans ha')
    exact ⟨hb.1.trans (Nat.le_succ s), hb.2.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ s))⟩

end w439130.w705092.w541206.v228379
