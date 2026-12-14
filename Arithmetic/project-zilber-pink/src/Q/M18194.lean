module
public import Q.M32042

@[expose] public section

noncomputable section
namespace w548559
open MvPolynomial
open scoped Polynomial ENNReal

variable {σ R : Type*} [CommRing R] {w : σ → ℕ}

namespace w204929
theorem w043993 {M : Type*} [AddCommMonoid M] (u : σ → M) (v : σ) :
    Finsupp.weight u (Finsupp.single v 1) = u v := by
  simp [Finsupp.weight_single]
theorem w431434 {c : R} {a : σ →₀ ℕ} (ha : a ∈ (C c : MvPolynomial σ R).support) :
    a = 0 := by
  rw [C_apply] at ha; exact Finset.mem_singleton.mp (support_monomial_subset ha)
theorem w817471 {v : σ} {a : σ →₀ ℕ} (ha : a ∈ (X v : MvPolynomial σ R).support) :
    a = Finsupp.single v 1 := by
  exact Finset.mem_singleton.mp (support_monomial_subset ha)
end w204929

open w204929

theorem w821299.mono {N N' : ℕ} {P : MvPolynomial σ R} (h : w821299 w N P) (hN : N ≤ N') : w821299 w N' P :=
  fun a ha => (h a ha).trans hN
theorem w423888.mono {s s' : ℕ} {P : MvPolynomial σ R} (h : w423888 w s P) (hs : s' ≤ s) : w423888 w s' P :=
  fun a ha => hs.trans (h a ha)
theorem w821299.v665726 (N : ℕ) : w821299 w N (0 : MvPolynomial σ R) := by
  simp [w821299]
theorem w423888.v665726 (s : ℕ) : w423888 w s (0 : MvPolynomial σ R) := by
  simp [w423888]
theorem w423888.v906890 (P : MvPolynomial σ R) : w423888 w 0 P := fun _ _ => Nat.zero_le _
theorem w821299.C (N : ℕ) (c : R) : w821299 w N (C c : MvPolynomial σ R) :=
  fun a ha => by simp [w431434 ha]
theorem w821299.add {N : ℕ} {P Q : MvPolynomial σ R} (h : w821299 w N P) (h' : w821299 w N Q) :
    w821299 w N (P + Q) := by
  classical
  exact fun a ha => (Finset.mem_union.mp (support_add ha)).elim (h a) (h' a)
theorem w423888.add {s : ℕ} {P Q : MvPolynomial σ R} (h : w423888 w s P) (h' : w423888 w s Q) :
    w423888 w s (P + Q) := by
  classical
  exact fun a ha => (Finset.mem_union.mp (support_add ha)).elim (h a) (h' a)
theorem w821299.v480196 {N : ℕ} {P : MvPolynomial σ R} (h : w821299 w N P) : w821299 w N (-P) :=
  fun a ha => h a (by simpa using ha)
theorem w423888.v480196 {s : ℕ} {P : MvPolynomial σ R} (h : w423888 w s P) : w423888 w s (-P) :=
  fun a ha => h a (by simpa using ha)
theorem w821299.smul {N : ℕ} {P : MvPolynomial σ R} (c : R) (h : w821299 w N P) : w821299 w N (c • P) :=
  fun a ha => h a (support_smul ha)
theorem w423888.smul {s : ℕ} {P : MvPolynomial σ R} (c : R) (h : w423888 w s P) : w423888 w s (c • P) :=
  fun a ha => h a (support_smul ha)
theorem w821299.v078602 {ι : Type*} {t : Finset ι} {N : ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, w821299 w N (P i)) : w821299 w N (∑ i ∈ t, P i) :=
  Finset.sum_induction _ _ (fun _ _ => w821299.add) (w821299.v665726 N) h
theorem w423888.v078602 {ι : Type*} {t : Finset ι} {s : ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, w423888 w s (P i)) : w423888 w s (∑ i ∈ t, P i) :=
  Finset.sum_induction _ _ (fun _ _ => w423888.add) (w423888.v665726 s) h
theorem w821299.mul {N N' : ℕ} {P Q : MvPolynomial σ R} (h : w821299 w N P) (h' : w821299 w N' Q) :
    w821299 w (N + N') (P * Q) := by
  classical
  intro c hc
  obtain ⟨d, hd, e, he, rfl⟩ := Finset.mem_add.mp (support_mul P Q hc)
  rw [map_add]; exact add_le_add (h d hd) (h' e he)
theorem w423888.mul {s s' : ℕ} {P Q : MvPolynomial σ R} (h : w423888 w s P) (h' : w423888 w s' Q) :
    w423888 w (s + s') (P * Q) := by
  classical
  intro c hc
  obtain ⟨d, hd, e, he, rfl⟩ := Finset.mem_add.mp (support_mul P Q hc)
  rw [map_add]; exact add_le_add (h d hd) (h' e he)
theorem w821299.v227210 {ι : Type*} {t : Finset ι} {N : ι → ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, w821299 w (N i) (P i)) : w821299 w (∑ i ∈ t, N i) (∏ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using w821299.C (w := w) 0 (1 : R)
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))
theorem w423888.v227210 {ι : Type*} {t : Finset ι} {s : ι → ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, w423888 w (s i) (P i)) : w423888 w (∑ i ∈ t, s i) (∏ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact w423888.v906890 _
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))
theorem w738450 (N : ℕ) (P : MvPolynomial σ R) : w821299 w N P ↔ weightedTotalDegree w P ≤ N :=
  Finset.sup_le_iff.symm
namespace w204929
variable (w) in
def v246913 : MvPolynomial σ R →ₐ[R] (MvPolynomial σ R)[X] :=
  aeval fun v => Polynomial.C (X v) * Polynomial.X ^ (w v)

theorem w495939 (a : σ →₀ ℕ) (c : R) :
    v246913 w (monomial a c) = Polynomial.C (monomial a c) * Polynomial.X ^ Finsupp.weight w a := by
  rw [v246913, aeval_monomial, monomial_eq, Finsupp.weight_apply, Finsupp.sum,
    ← Finset.prod_pow_eq_pow_sum]
  simp only [Finsupp.prod, map_mul, map_prod, map_pow, mul_pow, ← pow_mul', Finset.prod_mul_distrib,
    smul_eq_mul, Polynomial.algebraMap_apply, algebraMap_eq, mul_assoc]
theorem w273238 (P : MvPolynomial σ R) (j : ℕ) :
    (v246913 w P).coeff j = weightedHomogeneousComponent w j P := by
  induction P using MvPolynomial.induction_on' with
  | monomial a c =>
    rw [w495939, Polynomial.coeff_C_mul_X_pow]
    have hm := isWeightedHomogeneous_monomial w a c rfl
    split_ifs with e
    · subst e; exact hm.weightedHomogeneousComponent_same.symm
    · exact (hm.weightedHomogeneousComponent_ne _ e).symm
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]
theorem w869569 {P : MvPolynomial σ R} (h : v246913 w P = 0) : P = 0 := by
  ext d
  simpa [coeff_weightedHomogeneousComponent, h] using
    (congr_arg (·.coeff d) (w273238 (w := w) P (Finsupp.weight w d))).symm
theorem w721540 {P : MvPolynomial σ R} (hP : P ≠ 0) :
    (v246913 w P).natDegree = weightedTotalDegree w P := by
  refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_)
    (Finset.sup_le fun d hd => Polynomial.le_natDegree_of_ne_zero ?_) <;> rw [w273238]
  · exact weightedHomogeneousComponent_eq_zero (h := hj)
  · exact fun e => mem_support_iff.1 hd
      (by simpa [coeff_weightedHomogeneousComponent] using congr_arg (·.coeff d) e)
theorem w290946 (s : ℕ) (P : MvPolynomial σ R) :
    w423888 w s P ↔ Polynomial.X ^ s ∣ v246913 w P := by
  rw [Polynomial.X_pow_dvd_iff]
  refine ⟨fun h d hd => ?_, fun h a ha => not_lt.1 fun hl => mem_support_iff.1 ha ?_⟩
  · rw [w273238]
    exact weightedHomogeneousComponent_eq_zero' (h := fun a ha e => Nat.not_lt.2 (h a ha) (e ▸ hd))
  · simpa [coeff_weightedHomogeneousComponent] using
      congr_arg (·.coeff a) ((w273238 P _).symm.trans (h _ hl))
open Classical in
theorem w889348 (t : Set σ) (P : MvPolynomial σ R) :
    P ∈ supported R t ↔ w821299 (fun v => if v ∈ t then 0 else 1) 0 P := by
  simp [mem_supported, w821299, Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_zero_iff,
    Set.subset_def, mem_vars_iff_mem_support]
  grind
end w204929

theorem w139975 [IsDomain R] {P Q : MvPolynomial σ R} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    weightedTotalDegree w (P * Q) = weightedTotalDegree w P + weightedTotalDegree w Q := by
  have h0 : ∀ {Q : MvPolynomial σ R}, Q ≠ 0 → v246913 w Q ≠ 0 := fun h e => h (w869569 e)
  rw [← w721540 hP, ← w721540 hQ, ← w721540 (mul_ne_zero hP hQ), map_mul,
    Polynomial.natDegree_mul (h0 hP) (h0 hQ)]
theorem w821299.v873494 [IsDomain R] {N : ℕ} {P Q : MvPolynomial σ R} (h : w821299 w N P) (hP : P ≠ 0)
    (hd : Q ∣ P) : w821299 w N Q := by
  obtain ⟨U, rfl⟩ := hd
  rw [w738450] at h ⊢
  rw [w139975 (left_ne_zero_of_mul hP) (right_ne_zero_of_mul hP)] at h
  omega
theorem w423888.v058612 [IsDomain R] {s : ℕ} {P U : MvPolynomial σ R} (h : w423888 w s (U * P))
    (hU : constantCoeff U ≠ 0) : w423888 w s P := by
  rw [w290946, map_mul] at h
  rw [w290946]
  refine Polynomial.prime_X.pow_dvd_of_dvd_mul_left s ?_ h
  rw [Polynomial.X_dvd_iff, w273238]
  exact fun e => hU (by
    simpa [coeff_weightedHomogeneousComponent, constantCoeff_eq] using congr_arg (·.coeff 0) e)
theorem w023605 [IsDomain R] {t : Set σ} {P Q : MvPolynomial σ R} (h : P ∈ supported R t)
    (hP : P ≠ 0) (hd : Q ∣ P) : Q ∈ supported R t := by
  rw [w889348] at h ⊢; exact h.v873494 hP hd
def w178168 (R : Type*) [CommRing R] (u : σ → ℤ) : w560912 (MvPolynomial σ R) where
  F x := { carrier := {P | ∀ a ∈ P.support, Finsupp.weight u a ≤ x}
           zero_mem' := fun a ha => by simp at ha
           add_mem' := fun {P Q} hP hQ a ha => by
             classical
             rcases Finset.mem_union.mp (support_add ha) with h | h
             exacts [hP a h, hQ a h]
           neg_mem' := fun {P} hP a ha => hP a (by simpa using ha) }
  one := by
    show ∀ a ∈ (1 : MvPolynomial σ R).support, Finsupp.weight u a ≤ 0
    intro a ha
    rw [← C_1] at ha
    rw [w431434 ha]; simp
  mul := by
    intro x y a b ha hb
    show ∀ c ∈ (a * b).support, Finsupp.weight u c ≤ x + y
    classical
    intro c hc
    obtain ⟨d, hd, e, he, rfl⟩ := Finset.mem_add.mp (support_mul a b hc)
    rw [map_add]; exact add_le_add (ha d hd) (hb e he)
theorem w731466 {u : σ → ℤ} {x : ℤ} {P : MvPolynomial σ R} :
    P ∈ (w178168 R u).F x ↔ ∀ a ∈ P.support, Finsupp.weight u a ≤ x := Iff.rfl
theorem w957124 (u : σ → ℤ) : Monotone (w178168 R u).F :=
  fun _ _ hxy _ hP => w731466.2 fun a ha => (w731466.1 hP a ha).trans hxy
theorem w789809 (u : σ → ℤ) (c : R) : C c ∈ (w178168 R u).F 0 :=
  w731466.2 fun a ha => by simp [w431434 ha]
theorem w901833 (u : σ → ℤ) (v : σ) : X v ∈ (w178168 R u).F (u v) :=
  w731466.2 fun a ha => by rw [w817471 ha, w043993]
theorem w891024 (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => (w v : ℤ)) a = (Finsupp.weight w a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum]
theorem w335715 {N : ℕ} {P : MvPolynomial σ R} :
    P ∈ (w178168 R fun v => (w v : ℤ)).F N ↔ w821299 w N P := by
  simp [w731466, w821299, w891024]
theorem w978790 {s : ℕ} {P : MvPolynomial σ R} :
    P ∈ (w178168 R fun v => -(w v : ℤ)).F (-s) ↔ w423888 w s P := by
  have e (a : σ →₀ ℕ) :
      Finsupp.weight (fun v => -(w v : ℤ)) a = -Finsupp.weight (fun v => (w v : ℤ)) a := by
    simp [Finsupp.weight_apply, Finsupp.sum]
  simp [w731466, w423888, e, w891024]
theorem w560912.pow {S : Type*} [CommRing S] (Φ : w560912 S) {x : ℤ} {a : S} (h : a ∈ Φ.F x) (r : ℕ) :
    a ^ r ∈ Φ.F (r * x) := by
  induction r with
  | zero => simpa using Φ.one
  | succ r ih => rw [pow_succ, Nat.cast_succ, add_one_mul]; exact Φ.mul ih h
theorem w560912.v227210 {S ι : Type*} [CommRing S] (Φ : w560912 S) {t : Finset ι} {x : ι → ℤ} {a : ι → S}
    (h : ∀ i ∈ t, a i ∈ Φ.F (x i)) : ∏ i ∈ t, a i ∈ Φ.F (∑ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Φ.mul (h i (by simp)) (ih fun j hj => h j (by simp [hj]))
theorem w560912.v456241 {S : Type*} [CommRing S] (Φ : w560912 S) (c : ℤ) : (c : S) ∈ Φ.F 0 := by
  simpa using zsmul_mem Φ.one c
namespace w204929
theorem w560912.term {S : Type*} [CommRing S] [Algebra R S] (Φ : w560912 S)
    (hR : ∀ c : R, algebraMap R S c ∈ Φ.F 0) (u : σ → ℤ) (g : σ → S) (P : MvPolynomial σ R)
    (hg : ∀ v ∈ P.vars, g v ∈ Φ.F (u v)) (a : σ →₀ ℕ) (ha : a ∈ P.support) :
    algebraMap R S (AddMonoidAlgebra.coeff P a) * ∏ i ∈ a.support, g i ^ a i ∈
      Φ.F (Finsupp.weight u a) := by
  have := Φ.mul (hR (AddMonoidAlgebra.coeff P a)) (Φ.v227210 fun i hi =>
    Φ.pow (hg i ((mem_vars_iff_mem_support i).2 ⟨a, ha, hi⟩)) (a i))
  simpa [Finsupp.weight_apply, Finsupp.sum] using this
end w204929

theorem w560912.v912193 {S : Type*} [CommRing S] [Algebra R S] (Φ : w560912 S)
    (hR : ∀ c : R, algebraMap R S c ∈ Φ.F 0) (u : σ → ℤ) (g : σ → S) (x : ℤ)
    (P : MvPolynomial σ R) (hg : ∀ v ∈ P.vars, g v ∈ Φ.F (u v))
    (hP : ∀ a ∈ P.support, Finsupp.weight u a = x) :
    aeval g P ∈ Φ.F x := by
  rw [aeval_def, eval₂_eq]
  exact sum_mem fun a ha => by rw [← hP a ha]; exact w560912.term Φ hR u g P hg a ha
theorem w560912.w380315 {S : Type*} [CommRing S] [Algebra R S] (Φ : w560912 S) (hm : Monotone Φ.F)
    (hR : ∀ c : R, algebraMap R S c ∈ Φ.F 0) (u : σ → ℤ) (g : σ → S) (x : ℤ) (P : MvPolynomial σ R)
    (hg : ∀ v ∈ P.vars, g v ∈ Φ.F (u v)) (hP : ∀ a ∈ P.support, Finsupp.weight u a ≤ x) :
    aeval g P ∈ Φ.F x := by
  rw [aeval_def, eval₂_eq]
  exact sum_mem fun a ha => hm (hP a ha) (w560912.term Φ hR u g P hg a ha)
end w548559
