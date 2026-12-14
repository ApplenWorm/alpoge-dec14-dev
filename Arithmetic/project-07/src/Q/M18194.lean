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
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

theorem w431434 {c : R} {a : σ →₀ ℕ} (ha : a ∈ (C c : MvPolynomial σ R).support) : a = 0 := by
  classical
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h0
  · exact h0.symm
  · exact absurd rfl ha

theorem w817471 {v : σ} {a : σ →₀ ℕ} (ha : a ∈ (X v : MvPolynomial σ R).support) :
    a = Finsupp.single v 1 := by
  classical
  rw [mem_support_iff, coeff_X'] at ha
  split_ifs at ha with h0
  · exact h0.symm
  · exact absurd rfl ha
end w204929

open w204929

theorem w821299.mono {N N' : ℕ} {P : MvPolynomial σ R} (h : w821299 w N P) (hN : N ≤ N') : w821299 w N' P :=
  fun a ha => (h a ha).trans hN
theorem w423888.mono {s s' : ℕ} {P : MvPolynomial σ R} (h : w423888 w s P) (hs : s' ≤ s) : w423888 w s' P :=
  fun a ha => hs.trans (h a ha)
theorem w821299.v665726 (N : ℕ) : w821299 w N (0 : MvPolynomial σ R) := fun a ha => by simp at ha
theorem w423888.v665726 (s : ℕ) : w423888 w s (0 : MvPolynomial σ R) := fun a ha => by simp at ha
theorem w423888.v906890 (P : MvPolynomial σ R) : w423888 w 0 P := fun _ _ => Nat.zero_le _
theorem w821299.C (N : ℕ) (c : R) : w821299 w N (C c : MvPolynomial σ R) := fun a ha => by
  rw [w431434 ha]; simp
theorem w821299.add {N : ℕ} {P Q : MvPolynomial σ R} (h : w821299 w N P) (h' : w821299 w N Q) : w821299 w N (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.mp (support_add ha) with h1 | h1
  exacts [h a h1, h' a h1]
theorem w423888.add {s : ℕ} {P Q : MvPolynomial σ R} (h : w423888 w s P) (h' : w423888 w s Q) : w423888 w s (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.mp (support_add ha) with h1 | h1
  exacts [h a h1, h' a h1]
theorem w821299.v480196 {N : ℕ} {P : MvPolynomial σ R} (h : w821299 w N P) : w821299 w N (-P) :=
  fun a ha => h a (by simpa using ha)
theorem w423888.v480196 {s : ℕ} {P : MvPolynomial σ R} (h : w423888 w s P) : w423888 w s (-P) :=
  fun a ha => h a (by simpa using ha)
theorem w821299.smul {N : ℕ} {P : MvPolynomial σ R} (c : R) (h : w821299 w N P) : w821299 w N (c • P) := by
  intro a ha; apply h; rw [mem_support_iff] at ha ⊢; intro h0; apply ha; simp [coeff_smul, h0]
theorem w423888.smul {s : ℕ} {P : MvPolynomial σ R} (c : R) (h : w423888 w s P) : w423888 w s (c • P) := by
  intro a ha; apply h; rw [mem_support_iff] at ha ⊢; intro h0; apply ha; simp [coeff_smul, h0]
theorem w821299.v078602 {ι : Type*} {t : Finset ι} {N : ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, w821299 w N (P i)) : w821299 w N (∑ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using w821299.v665726 N
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))
theorem w423888.v078602 {ι : Type*} {t : Finset ι} {s : ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, w423888 w s (P i)) : w423888 w s (∑ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using w423888.v665726 s
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))
theorem w821299.mul {N N' : ℕ} {P Q : MvPolynomial σ R} (h : w821299 w N P) (h' : w821299 w N' Q) :
    w821299 w (N + N') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul P Q ha)
  rw [map_add]; exact add_le_add (h b hb) (h' c hc)
theorem w423888.mul {s s' : ℕ} {P Q : MvPolynomial σ R} (h : w423888 w s P) (h' : w423888 w s' Q) :
    w423888 w (s + s') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul P Q ha)
  rw [map_add]; exact add_le_add (h b hb) (h' c hc)
theorem w821299.v227210 {ι : Type*} {t : Finset ι} {N : ι → ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, w821299 w (N i) (P i)) : w821299 w (∑ i ∈ t, N i) (∏ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (w821299.C (w := w) 0 (1 : R))
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))
theorem w423888.v227210 {ι : Type*} {t : Finset ι} {s : ι → ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, w423888 w (s i) (P i)) : w423888 w (∑ i ∈ t, s i) (∏ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (w423888.v906890 (w := w) (1 : MvPolynomial σ R))
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))
theorem w738450 (N : ℕ) (P : MvPolynomial σ R) : w821299 w N P ↔ weightedTotalDegree w P ≤ N := by
  simp [w821299, weightedTotalDegree, Finset.sup_le_iff]

namespace w204929
variable (w) in
def v246913 : MvPolynomial σ R →ₐ[R] (MvPolynomial σ R)[X] :=
  aeval fun v => Polynomial.C (X v) * Polynomial.X ^ (w v)

theorem w495939 (a : σ →₀ ℕ) (c : R) :
    v246913 w (monomial a c) = Polynomial.C (monomial a c) * Polynomial.X ^ Finsupp.weight w a := by
  classical
  rw [v246913, aeval_monomial, monomial_eq, Finsupp.weight_apply]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
    map_mul, map_prod, map_pow, Polynomial.algebraMap_apply, algebraMap_eq, smul_eq_mul]
  rw [mul_assoc]; congr 3
  exact Finset.sum_congr rfl fun v _ => mul_comm _ _

theorem w273238 (P : MvPolynomial σ R) (j : ℕ) :
    (v246913 w P).coeff j = weightedHomogeneousComponent w j P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum, Polynomial.finset_sum_coeff, weightedHomogeneousComponent_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [w495939, Polynomial.coeff_C_mul_X_pow]
  by_cases h : Finsupp.weight w a = j
  · simp [h]
  · simp [h, Ne.symm h]

theorem w869569 {P : MvPolynomial σ R} (h : v246913 w P = 0) : P = 0 := by
  classical
  ext a
  have h1 := congrArg (fun q => q.coeff (Finsupp.weight w a)) h
  simp only [w273238, Polynomial.coeff_zero] at h1
  have := w670675 a h1
  simpa [coeff_weightedHomogeneousComponent] using this

theorem w721540 {P : MvPolynomial σ R} (hP : P ≠ 0) :
    (v246913 w P).natDegree = weightedTotalDegree w P := by
  classical
  have w713276 : P.support.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image P.support (Finsupp.weight w) w713276
  have htop : weightedTotalDegree w P = Finsupp.weight w a :=
    le_antisymm (Finset.sup_le hmax) (le_weightedTotalDegree w ha)
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [w273238]
    exact weightedHomogeneousComponent_eq_zero _ _ hj
  · rw [w273238, htop]
    intro h0
    have := w670675 a h0
    simp [coeff_weightedHomogeneousComponent] at this
    exact (mem_support_iff.1 ha) this

theorem w290946 (s : ℕ) (P : MvPolynomial σ R) :
    w423888 w s P ↔ Polynomial.X ^ s ∣ v246913 w P := by
  classical
  rw [Polynomial.X_pow_dvd_iff]
  constructor
  · intro h d hd
    rw [w273238]
    apply weightedHomogeneousComponent_eq_zero'
    intro a ha hw
    have := h a ha
    omega
  · intro h a ha
    by_contra hlt
    push_neg at hlt
    have h2 := h _ hlt
    rw [w273238] at h2
    have := w670675 a h2
    simp [coeff_weightedHomogeneousComponent] at this
    exact (mem_support_iff.1 ha) this

open Classical in
theorem w889348 (t : Set σ) (P : MvPolynomial σ R) :
    P ∈ supported R t ↔ w821299 (fun v => if v ∈ t then 0 else 1) 0 P := by
  rw [mem_supported]
  constructor
  · intro h a ha
    rw [Nat.le_zero, Finsupp.weight_apply, Finsupp.sum]
    apply Finset.sum_eq_zero
    intro v w573381
    have : v ∈ t := h (Finset.mem_coe.2 ((mem_vars v).2 ⟨a, ha, w573381⟩))
    simp [this]
  · intro h v w573381
    obtain ⟨a, ha, hva⟩ := (mem_vars v).1 (Finset.mem_coe.1 w573381)
    by_contra hvt
    have h1 := h a ha
    rw [Nat.le_zero, Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_zero_iff] at h1
    have h2 := h1 v hva
    simp [hvt] at h2
    exact (Finsupp.mem_support_iff.1 hva) h2
end w204929

theorem w139975 [IsDomain R] {P Q : MvPolynomial σ R} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    weightedTotalDegree w (P * Q) = weightedTotalDegree w P + weightedTotalDegree w Q := by
  rw [← w721540 (mul_ne_zero hP hQ), ← w721540 hP, ← w721540 hQ, map_mul]
  exact Polynomial.natDegree_mul (fun h => hP (w869569 h)) (fun h => hQ (w869569 h))
theorem w821299.v873494 [IsDomain R] {N : ℕ} {P Q : MvPolynomial σ R} (h : w821299 w N P) (hP : P ≠ 0)
    (hd : Q ∣ P) : w821299 w N Q := by
  obtain ⟨S, rfl⟩ := hd
  have hQ : Q ≠ 0 := left_ne_zero_of_mul hP
  have hS : S ≠ 0 := right_ne_zero_of_mul hP
  rw [w738450] at h ⊢
  rw [w139975 hQ hS] at h
  omega
theorem w423888.v058612 [IsDomain R] {s : ℕ} {P U : MvPolynomial σ R} (h : w423888 w s (U * P))
    (hU : constantCoeff U ≠ 0) : w423888 w s P := by
  rw [w290946] at h ⊢
  rw [map_mul] at h
  refine Prime.pow_dvd_of_dvd_mul_left Polynomial.prime_X s ?_ h
  rw [Polynomial.X_dvd_iff, w273238]
  intro h0
  have := w670675 0 h0
  apply hU
  simpa [constantCoeff_eq, coeff_weightedHomogeneousComponent] using this
theorem w023605 [IsDomain R] {t : Set σ} {P Q : MvPolynomial σ R} (h : P ∈ supported R t)
    (hP : P ≠ 0) (hd : Q ∣ P) : Q ∈ supported R t := by
  rw [w889348] at h ⊢
  exact h.v873494 hP hd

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
theorem w957124 (u : σ → ℤ) : Monotone (w178168 R u).F := fun x y hxy P hP =>
  w731466.2 fun a ha => (w731466.1 hP a ha).trans hxy
theorem w789809 (u : σ → ℤ) (c : R) : C c ∈ (w178168 R u).F 0 :=
  w731466.2 fun a ha => by rw [w431434 ha]; simp
theorem w901833 (u : σ → ℤ) (v : σ) : X v ∈ (w178168 R u).F (u v) :=
  w731466.2 fun a ha => by rw [w817471 ha, w043993]
theorem w891024 (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => (w v : ℤ)) a = (Finsupp.weight w a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, nsmul_eq_mul]
theorem w335715 {N : ℕ} {P : MvPolynomial σ R} :
    P ∈ (w178168 R fun v => (w v : ℤ)).F N ↔ w821299 w N P := by
  rw [w731466]
  refine forall₂_congr fun a _ => ?_
  rw [w891024, Nat.cast_le]
theorem w978790 {s : ℕ} {P : MvPolynomial σ R} :
    P ∈ (w178168 R fun v => -(w v : ℤ)).F (-s) ↔ w423888 w s P := by
  rw [w731466]
  refine forall₂_congr fun a _ => ?_
  have : Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
    rw [← w891024]
    simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]
  rw [this, neg_le_neg_iff, Nat.cast_le]

theorem w560912.pow {S : Type*} [CommRing S] (Φ : w560912 S) {x : ℤ} {a : S} (h : a ∈ Φ.F x) (r : ℕ) :
    a ^ r ∈ Φ.F (r * x) := by
  induction r with
  | zero => simpa using Φ.one
  | succ r ih =>
    have := Φ.mul ih h
    rw [pow_succ]
    convert this using 2
    push_cast; ring
theorem w560912.v227210 {S ι : Type*} [CommRing S] (Φ : w560912 S) {t : Finset ι} {x : ι → ℤ} {a : ι → S}
    (h : ∀ i ∈ t, a i ∈ Φ.F (x i)) : ∏ i ∈ t, a i ∈ Φ.F (∑ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Φ.mul (h i (by simp)) (ih fun j hj => h j (by simp [hj]))
theorem w560912.v456241 {S : Type*} [CommRing S] (Φ : w560912 S) (c : ℤ) : (c : S) ∈ Φ.F 0 := by
  rw [← zsmul_one]
  exact AddSubgroup.zsmul_mem _ Φ.one c

namespace w204929
theorem w560912.term {S : Type*} [CommRing S] [Algebra R S] (Φ : w560912 S)
    (hR : ∀ c : R, algebraMap R S c ∈ Φ.F 0) (u : σ → ℤ) (g : σ → S) (P : MvPolynomial σ R)
    (hg : ∀ v ∈ P.vars, g v ∈ Φ.F (u v)) (a : σ →₀ ℕ) (ha : a ∈ P.support) :
    algebraMap R S (AddMonoidAlgebra.coeff P a) * ∏ i ∈ a.support, g i ^ a i ∈ Φ.F (Finsupp.weight u a) := by
  have h2 : ∏ i ∈ a.support, g i ^ a i ∈ Φ.F (∑ i ∈ a.support, (a i : ℤ) * u i) :=
    w548559.w560912.v227210 Φ fun i hi => w548559.w560912.pow Φ (hg i ((mem_vars i).2 ⟨a, ha, hi⟩)) (a i)
  have := Φ.mul (hR (AddMonoidAlgebra.coeff P a)) h2
  rw [zero_add] at this
  convert this using 2
  simp [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
end w204929

theorem w560912.v912193 {S : Type*} [CommRing S] [Algebra R S] (Φ : w560912 S)
    (hR : ∀ c : R, algebraMap R S c ∈ Φ.F 0) (u : σ → ℤ) (g : σ → S) (x : ℤ) (P : MvPolynomial σ R)
    (hg : ∀ v ∈ P.vars, g v ∈ Φ.F (u v)) (hP : ∀ a ∈ P.support, Finsupp.weight u a = x) :
    aeval g P ∈ Φ.F x := by
  rw [aeval_def, eval₂_eq]
  refine sum_mem fun a ha => ?_
  rw [← hP a ha]
  exact w204929.w560912.term Φ hR u g P hg a ha
theorem w560912.w380315 {S : Type*} [CommRing S] [Algebra R S] (Φ : w560912 S) (hm : Monotone Φ.F)
    (hR : ∀ c : R, algebraMap R S c ∈ Φ.F 0) (u : σ → ℤ) (g : σ → S) (x : ℤ) (P : MvPolynomial σ R)
    (hg : ∀ v ∈ P.vars, g v ∈ Φ.F (u v)) (hP : ∀ a ∈ P.support, Finsupp.weight u a ≤ x) :
    aeval g P ∈ Φ.F x := by
  rw [aeval_def, eval₂_eq]
  refine sum_mem fun a ha => ?_
  exact hm (hP a ha) (w204929.w560912.term Φ hR u g P hg a ha)

end w548559
