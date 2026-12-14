module
public import P.M76318
public import P.M60578

@[expose] public section

noncomputable section

namespace w387988.w703637

open Polynomial

private theorem w549794 {σ : Type*} {e e' H H' : ℕ} {P : MvPolynomial σ ℤ}
    (he : e ≤ e') (hH : H ≤ H') (h : w841495 e H P) : w841495 e' H' P :=
  ⟨h.1.trans he, fun s => (h.2 s).trans (by exact_mod_cast hH)⟩

private theorem w989369 {σ : Type*} (e H : ℕ) : w841495 e H (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, fun s => by simp⟩

private theorem w208550 {σ : Type*} : w841495 0 1 (1 : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by simp, fun s => ?_⟩
  rw [MvPolynomial.coeff_one]
  split_ifs <;> simp

private theorem w982624 {σ : Type*} {e H : ℕ} {P : MvPolynomial σ ℤ} (hP : P ≠ 0)
    (h : w841495 e H P) : 1 ≤ H := by
  obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.mp hP
  have : (1 : ℤ) ≤ H := (Int.one_le_abs hs).trans (h.2 s)
  exact_mod_cast this

private theorem w261779 {σ : Type*} {e H : ℕ} {P : MvPolynomial σ ℤ} (u : ℤˣ)
    (h : w841495 e H P) : w841495 e H (u • P) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using h
  · simp only [Units.neg_smul, one_smul]
    exact ⟨by rw [MvPolynomial.totalDegree_neg]; exact h.1,
      fun s => by rw [MvPolynomial.coeff_neg, abs_neg]; exact h.2 s⟩

private theorem w490431 {σ ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {e H : ℕ}
    (h : ∀ i ∈ s, w841495 e H (f i)) : w841495 e (s.card * H) (∑ i ∈ s, f i) := by
  refine ⟨(MvPolynomial.totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun i hi => (h i hi).1), fun m => ?_⟩
  rw [MvPolynomial.coeff_sum]
  calc |∑ i ∈ s, (f i).coeff m| ≤ ∑ i ∈ s, |(f i).coeff m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ s, (H : ℤ) := Finset.sum_le_sum fun i hi => (h i hi).2 m
    _ = ((s.card * H : ℕ) : ℤ) := by simp

private theorem w197565 (w728137 : w063681) {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) ℤ) {e H : ℕ} (h : ∀ i ∈ s, w841495 e H (f i)) :
    w841495 (s.card * e) (((e + 1) ^ n * H) ^ s.card) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (w208550 : w841495 0 1 (1 : MvPolynomial (Fin n) ℤ))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hs := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have := w728137 n (f a) _ e (s.card * e) H _ (h a (Finset.mem_insert_self a s)) hs
    exact w549794 (le_of_eq (by ring)) (le_of_eq (by ring)) this

private theorem w279324 {n e H : ℕ} {A : MvPolynomial (Fin (n + 1)) ℤ}
    (h : w841495 e H A) (k : ℕ) :
    w841495 e H ((MvPolynomial.finSuccEquiv ℤ n A).coeff k) := by
  refine ⟨?_, fun m => ?_⟩
  · by_cases hk : (MvPolynomial.finSuccEquiv ℤ n A).coeff k = 0
    · simp [hk]
    · exact (Nat.le_add_right _ _).trans
        ((MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le A k hk).trans h.1)
  · rw [MvPolynomial.finSuccEquiv_coeff_coeff]
    exact h.2 _

private theorem w112239 {n e H : ℕ} {f g : (MvPolynomial (Fin n) ℤ)[X]}
    (hf : ∀ k, w841495 e H (f.coeff k)) (hg : ∀ k, w841495 e H (g.coeff k)) (a b : ℕ)
    (i j : Fin (a + b)) : w841495 e H (Polynomial.sylvester f g a b i j) := by
  refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j
  · simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact hg _
    · exact w989369 e H
  · simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact hf _
    · exact w989369 e H

private theorem w929067 (w728137 : w063681) {n e H : ℕ}
    {f g : (MvPolynomial (Fin n) ℤ)[X]} (hf : ∀ k, w841495 e H (f.coeff k))
    (hg : ∀ k, w841495 e H (g.coeff k)) (a b : ℕ) :
    w841495 ((a + b) * e) ((a + b).factorial * ((e + 1) ^ n * H) ^ (a + b))
      (Polynomial.resultant f g a b) := by
  rw [Polynomial.resultant, Matrix.det_apply]
  have key := w490431 (Finset.univ : Finset (Equiv.Perm (Fin (a + b))))
    (fun σ => Equiv.Perm.sign σ • ∏ i, Polynomial.sylvester f g a b (σ i) i)
    (e := (a + b) * e) (H := ((e + 1) ^ n * H) ^ (a + b)) fun σ _ => by
      have := w197565 w728137 Finset.univ (fun i => Polynomial.sylvester f g a b (σ i) i)
        fun i _ => w112239 hf hg a b (σ i) i
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact w261779 _ this
  rwa [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at key

private theorem w091836 {n e H : ℕ} : H ≤ w760634 n e H := by
  unfold w760634
  have h1 : 0 < (2 * e + 1) * (2 * e * e + 1) ^ n * (e + 1) := by positivity
  calc H ≤ (2 * e + 1) * (2 * e * e + 1) ^ n * (e + 1) * H := Nat.le_mul_of_pos_left H h1
    _ ≤ _ := Nat.le_self_pow (by omega) _

private theorem w786431 {n e H N : ℕ} (hN : N ≤ 2 * e) (hH : 1 ≤ H) :
    N.factorial * ((e + 1) ^ n * H) ^ N ≤ w760634 n e H := by
  unfold w760634
  have h1 : (e + 1) ^ n ≤ (2 * e * e + 1) ^ n * (e + 1) :=
    (Nat.pow_le_pow_left (by nlinarith [Nat.le_mul_self e]) n).trans
      (Nat.le_mul_of_pos_right _ (by omega))
  have hX : 1 ≤ (2 * e + 1) * (2 * e * e + 1) ^ n * (e + 1) * H :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (pow_pos (by omega) n)) (by omega)) hH
  calc N.factorial * ((e + 1) ^ n * H) ^ N
      ≤ (2 * e + 1) ^ N * ((e + 1) ^ n * H) ^ N := by
        gcongr
        exact (Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left (by omega) N)
    _ = ((2 * e + 1) * ((e + 1) ^ n * H)) ^ N := (mul_pow _ _ _).symm
    _ ≤ ((2 * e + 1) * (2 * e * e + 1) ^ n * (e + 1) * H) ^ N := by
        apply Nat.pow_le_pow_left
        calc (2 * e + 1) * ((e + 1) ^ n * H)
            ≤ (2 * e + 1) * (((2 * e * e + 1) ^ n * (e + 1)) * H) := by gcongr
          _ = _ := by ring
    _ ≤ _ := Nat.pow_le_pow_right hX (by omega)

private theorem w301382 {n : ℕ} (r : MvPolynomial (Fin n) ℤ) :
    MvPolynomial.finSuccEquiv ℤ n (MvPolynomial.rename Fin.succ r) = Polynomial.C r := by
  induction r using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp, MvPolynomial.finSuccEquiv_X_succ]

theorem w608624 : w542336 := by
  intro w728137 n A B e H hG hA hB
  classical
  set φ := MvPolynomial.finSuccEquiv ℤ n with hφ
  have hAB : A ≠ 0 ∨ B ≠ 0 := by
    by_contra h
    rw [not_or, not_not, not_not] at h
    exact not_isUnit_zero (hG 0 fun i => by fin_cases i <;> simp [h.1, h.2])
  have hH : 1 ≤ H := by
    rcases hAB with h | h
    · exact w982624 h hA
    · exact w982624 h hB
  have w559697 : ∀ P : MvPolynomial (Fin (n + 1)) ℤ, (φ P).natDegree = 0 →
      P = MvPolynomial.rename Fin.succ ((φ P).coeff 0) := fun P hP => by
    apply φ.injective
    rw [hφ, w301382, ← hφ]
    exact Polynomial.eq_C_of_natDegree_eq_zero hP
  have w653547 : ∀ P : MvPolynomial (Fin (n + 1)) ℤ, w841495 e H P →
      w841495 (w133703 e) (w760634 n e H) ((φ P).coeff 0) := fun P hP =>
    w549794 (by unfold w133703; omega) w091836
      (w279324 hP 0)
  have w183632 : ∀ P : MvPolynomial (Fin (n + 1)) ℤ, (φ P).natDegree = 0 → P ≠ 0 →
      (φ P).coeff 0 ≠ 0 := fun P hP hP0 h0 => hP0 (by rw [w559697 P hP, h0, map_zero])
  by_cases w671926 : (φ A).natDegree = 0 ∧ A ≠ 0
  · refine ⟨1, 0, (φ A).coeff 0, w183632 A w671926.1 w671926.2, ?_, w653547 A hA⟩
    rw [one_mul, zero_mul, add_zero, ← w559697 A w671926.1]
  by_cases hB0 : (φ B).natDegree = 0 ∧ B ≠ 0
  · refine ⟨0, 1, (φ B).coeff 0, w183632 B hB0.1 hB0.2, ?_, w653547 B hB⟩
    rw [one_mul, zero_mul, zero_add, ← w559697 B hB0.1]
  have hmn : (φ A).natDegree ≠ 0 ∨ (φ B).natDegree ≠ 0 := by
    by_contra h
    rw [not_or, not_not, not_not] at h
    rcases hAB with h' | h'
    · exact w671926 ⟨h.1, h'⟩
    · exact hB0 ⟨h.2, h'⟩
  obtain ⟨p, q, -, -, hpq⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant (φ A) (φ B) le_rfl le_rfl hmn
  refine ⟨φ.symm p, φ.symm q, Polynomial.resultant (φ A) (φ B), ?_, ?_, ?_⟩
  · obtain ⟨u, R₀, hR₀, hsum⟩ := w796143 n 2 ![A, B] hG
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
    have hsum' : φ (u 0) * φ A + φ (u 1) * φ B = Polynomial.C R₀ := by
      rw [← map_mul, ← map_mul, ← map_add, hsum, hφ, w301382]
    set K := FractionRing (MvPolynomial (Fin n) ℤ)
    have hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) ℤ) K) :=
      IsFractionRing.injective _ _
    have hr : algebraMap _ K R₀ ≠ 0 := (map_ne_zero_iff _ hinj).mpr hR₀
    have hcop : IsCoprime ((φ A).map (algebraMap _ K)) ((φ B).map (algebraMap _ K)) := by
      refine ⟨Polynomial.C (algebraMap _ K R₀)⁻¹ * (φ (u 0)).map (algebraMap _ K),
        Polynomial.C (algebraMap _ K R₀)⁻¹ * (φ (u 1)).map (algebraMap _ K), ?_⟩
      have := congrArg (Polynomial.map (algebraMap (MvPolynomial (Fin n) ℤ) K)) hsum'
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] at this
      rw [mul_assoc, mul_assoc, ← mul_add, this, ← Polynomial.C_mul, inv_mul_cancel₀ hr,
        Polynomial.C_1]
    have hres := mt Polynomial.resultant_eq_zero_iff.mp (fun h => h.2 hcop)
    rw [Polynomial.natDegree_map_eq_of_injective hinj,
      Polynomial.natDegree_map_eq_of_injective hinj, Polynomial.resultant_map_map] at hres
    intro h0
    exact hres (by rw [h0, map_zero])
  · apply φ.injective
    rw [map_add, map_mul, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, hφ,
      w301382, ← hφ, ← hpq]
    ring
  · have w795580 : ∀ P : MvPolynomial (Fin (n + 1)) ℤ, w841495 e H P → (φ P).natDegree ≤ e :=
      fun P hP => by
        rw [hφ, MvPolynomial.natDegree_finSuccEquiv]
        exact (MvPolynomial.degreeOf_le_totalDegree P 0).trans hP.1
    have ha := w795580 A hA
    have hb := w795580 B hB
    refine w549794 ?_ (w786431 (by omega) hH)
      (w929067 w728137 (w279324 hA) (w279324 hB)
        (φ A).natDegree (φ B).natDegree)
    unfold w133703
    have : ((φ A).natDegree + (φ B).natDegree) * e ≤ (e + e) * e :=
      Nat.mul_le_mul_right e (by omega)
    nlinarith

end w387988.w703637
