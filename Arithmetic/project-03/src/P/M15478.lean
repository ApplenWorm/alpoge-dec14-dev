module
public import P.M46863

@[expose] public section

noncomputable section

namespace w439130.w611278

open Polynomial

section w470491

variable {σ : Type*}

def w073961 (P : (MvPolynomial σ ℤ)[X]) : ℕ := ∑ n ∈ P.support, w258201 (P.coeff n)

def w973273 (D B : ℕ) (P : (MvPolynomial σ ℤ)[X]) : Prop :=
  P.natDegree ≤ D ∧ (∀ n, (P.coeff n).totalDegree ≤ D) ∧ w073961 P ≤ B

private theorem w882809 {P : (MvPolynomial σ ℤ)[X]} {s : Finset ℕ}
    (h : P.support ⊆ s) : w073961 P = ∑ n ∈ s, w258201 (P.coeff n) := by
  unfold w073961
  refine Finset.sum_subset h fun n _ hn => ?_
  rw [notMem_support_iff.mp hn, w280111]

theorem w471532 (P : (MvPolynomial σ ℤ)[X]) (n : ℕ) :
    w258201 (P.coeff n) ≤ w073961 P := by
  by_cases hn : n ∈ P.support
  · exact Finset.single_le_sum (f := fun n => w258201 (P.coeff n)) (fun _ _ => Nat.zero_le _) hn
  · rw [notMem_support_iff.mp hn, w280111]
    exact Nat.zero_le _

theorem w265819 (P Q : (MvPolynomial σ ℤ)[X]) :
    w073961 (P + Q) ≤ w073961 P + w073961 Q := by
  classical
  rw [w882809 (s := P.support ∪ Q.support) support_add,
    w882809 (s := P.support ∪ Q.support) Finset.subset_union_left,
    w882809 (s := P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun n _ => by rw [coeff_add]; exact w785813 _ _

@[simp] theorem w552580 (P : (MvPolynomial σ ℤ)[X]) : w073961 (-P) = w073961 P := by
  simp [w073961, support_neg]

theorem w921717 {ι : Type*} (s : Finset ι) (f : ι → (MvPolynomial σ ℤ)[X]) :
    w073961 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w073961 (f i) := by
  classical
  refine Finset.induction_on s (by simp [w073961]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (w265819 _ _).trans (Nat.add_le_add_left ih _)

theorem w900078 (p : MvPolynomial σ ℤ) (n : ℕ) :
    w073961 (C p * X ^ n) = w258201 p := by
  rw [w882809 (support_C_mul_X_pow_subset n p), Finset.sum_singleton,
    coeff_C_mul_X_pow]
  simp

theorem w855996 (P Q : (MvPolynomial σ ℤ)[X]) :
    w073961 (P * Q) ≤ w073961 P * w073961 Q := by
  classical
  have hP := P.as_sum_support_C_mul_X_pow
  have hQ := Q.as_sum_support_C_mul_X_pow
  calc w073961 (P * Q)
      = w073961 ((∑ i ∈ P.support, C (P.coeff i) * X ^ i) *
          ∑ j ∈ Q.support, C (Q.coeff j) * X ^ j) := by rw [← hP, ← hQ]
    _ ≤ ∑ i ∈ P.support, ∑ j ∈ Q.support,
          w073961 (C (P.coeff i) * X ^ i * (C (Q.coeff j) * X ^ j)) := by
        rw [Finset.sum_mul_sum]
        exact (w921717 _ _).trans (Finset.sum_le_sum fun i _ => w921717 _ _)
    _ = ∑ i ∈ P.support, ∑ j ∈ Q.support, w258201 (P.coeff i * Q.coeff j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [show C (P.coeff i) * X ^ i * (C (Q.coeff j) * X ^ j) =
          C (P.coeff i * Q.coeff j) * X ^ (i + j) by rw [C_mul, pow_add]; ring,
          w900078]
    _ ≤ ∑ i ∈ P.support, ∑ j ∈ Q.support, w258201 (P.coeff i) * w258201 (Q.coeff j) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => w307042 _ _
    _ = w073961 P * w073961 Q := by rw [w073961, w073961, Finset.sum_mul_sum]

end w470491

namespace w973273

variable {σ : Type*} {D D' B B' : ℕ} {P Q : (MvPolynomial σ ℤ)[X]}

theorem mono (h : w973273 D B P) (hD : D ≤ D') (hB : B ≤ B') : w973273 D' B' P :=
  ⟨h.1.trans hD, fun n => (h.2.1 n).trans hD, h.2.2.trans hB⟩

theorem coeff (h : w973273 D B P) (n : ℕ) : w999295 D B (P.coeff n) := by
  exact ⟨h.2.1 n, (w471532 P n).trans h.2.2⟩

private theorem w400019 {p : MvPolynomial σ ℤ} (h : w999295 D B p) (n : ℕ) :
    w973273 (max D n) B (Polynomial.C p * Polynomial.X ^ n) := by
  refine ⟨(natDegree_C_mul_X_pow_le p n).trans (le_max_right _ _), fun m => ?_, ?_⟩
  · rw [coeff_C_mul_X_pow]
    split_ifs
    · exact h.1.trans (le_max_left _ _)
    · simp
  · rw [w900078]
    exact h.2

theorem v665726 (D B : ℕ) : w973273 D B (0 : (MvPolynomial σ ℤ)[X]) := by
  exact ⟨by simp, fun n => by simp, by simp [w073961]⟩

theorem v122109 (D : ℕ) : w973273 D 1 (1 : (MvPolynomial σ ℤ)[X]) := by
  simpa using w400019 (w999295.v122109 (σ := σ) D) 0

theorem C {p : MvPolynomial σ ℤ} (h : w999295 D B p) : w973273 D B (Polynomial.C p) := by
  simpa using w400019 h 0

theorem v456241 (D : ℕ) (c : ℤ) : w973273 D c.natAbs (c : (MvPolynomial σ ℤ)[X]) := by
  rw [← map_intCast (Polynomial.C (R := MvPolynomial σ ℤ)) c]
  simpa using w400019 (w999295.v456241 (σ := σ) D c) 0

theorem X : w973273 1 1 (Polynomial.X : (MvPolynomial σ ℤ)[X]) := by
  simpa using w400019 (w999295.v122109 (σ := σ) 1) 1

theorem w895101 {p : MvPolynomial σ ℤ} (h : w999295 D B p) (n : ℕ) :
    w973273 (max D n) B (Polynomial.C p * Polynomial.X ^ n) := by
  exact w400019 h n

theorem add (hP : w973273 D B P) (hQ : w973273 D' B' Q) :
    w973273 (max D D') (B + B') (P + Q) := by
  refine ⟨(natDegree_add_le _ _).trans (max_le_max hP.1 hQ.1), fun n => ?_,
    (w265819 _ _).trans (Nat.add_le_add hP.2.2 hQ.2.2)⟩
  rw [coeff_add]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max (hP.2.1 n) (hQ.2.1 n))

theorem v480196 (hP : w973273 D B P) : w973273 D B (-P) := by
  refine ⟨by rw [natDegree_neg]; exact hP.1, fun n => ?_, by rw [w552580]; exact hP.2.2⟩
  rw [coeff_neg, MvPolynomial.totalDegree_neg]
  exact hP.2.1 n

theorem v121055 (hP : w973273 D B P) (hQ : w973273 D' B' Q) :
    w973273 (max D D') (B + B') (P - Q) := by
  rw [sub_eq_add_neg]
  exact hP.add hQ.v480196

theorem mul (hP : w973273 D B P) (hQ : w973273 D' B' Q) :
    w973273 (D + D') (B * B') (P * Q) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add hP.1 hQ.1), fun n => ?_,
    (w855996 _ _).trans (Nat.mul_le_mul hP.2.2 hQ.2.2)⟩
  rw [coeff_mul]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hP.2.1 _) (hQ.2.1 _))

theorem pow (hP : w973273 D B P) (n : ℕ) : w973273 (n * D) (B ^ n) (P ^ n) := by
  induction n with
  | zero => simpa using v122109 (σ := σ) 0
  | succ n ih =>
    rw [pow_succ, pow_succ, add_mul, one_mul]
    exact ih.mul hP

theorem v078602 {ι : Type*} (s : Finset ι) (f : ι → (MvPolynomial σ ℤ)[X])
    (h : ∀ i ∈ s, w973273 D B (f i)) : w973273 D (s.card * B) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using v665726 (σ := σ) D 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h' := (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact h'.mono (by simp) (by rw [add_mul, one_mul, add_comm])

theorem v227210 {ι : Type*} (s : Finset ι) (f : ι → (MvPolynomial σ ℤ)[X])
    (h : ∀ i ∈ s, w973273 D B (f i)) :
    w973273 (s.card * D) (B ^ s.card) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using v122109 (σ := σ) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have h' := (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact h'.mono (by rw [add_mul, one_mul, add_comm]) (by rw [pow_succ, mul_comm])

private theorem w412235 {ι : Type*} (s : Finset ι) (f : ι → (MvPolynomial σ ℤ)[X]) (b : ι → ℕ)
    (h : ∀ i ∈ s, w973273 D (b i) (f i)) : w973273 D (∑ i ∈ s, b i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using v665726 (σ := σ) D 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).mono (by simp) le_rfl

private theorem w878607 {ι : Type*} (s : Finset ι) (f : ι → (MvPolynomial σ ℤ)[X])
    (d b : ι → ℕ) (h : ∀ i ∈ s, w973273 (d i) (b i) (f i)) :
    w973273 (∑ i ∈ s, d i) (∏ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using v122109 (σ := σ) 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem w597264 (hP : w973273 D B P) (n : ℕ) :
    w999295 D (w258201 (P.coeff n)) (P.coeff n) :=
  ⟨hP.2.1 n, le_rfl⟩

theorem v367928 (hP : w973273 D B P) : w973273 D (D * B) (Polynomial.derivative P) := by
  have w220495 : ∀ n ∈ P.support, w973273 D (D * w258201 (P.coeff n))
      (Polynomial.C (P.coeff n * (n : MvPolynomial σ ℤ)) * Polynomial.X ^ (n - 1)) := by
    intro n hn
    have w446003 : n ≤ D := (le_natDegree_of_mem_supp n hn).trans hP.1
    have hcast : w999295 0 n ((n : ℤ) : MvPolynomial σ ℤ) := by
      simpa using w999295.v456241 (σ := σ) 0 (n : ℤ)
    have hm : w999295 D (w258201 (P.coeff n) * n) (P.coeff n * (n : MvPolynomial σ ℤ)) := by
      have := (w597264 hP n).mul hcast
      simpa using this
    refine (w895101 hm (n - 1)).mono (by omega) ?_
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ w446003
  have hs := w412235 _ _ _ w220495
  rw [Polynomial.derivative_apply, Polynomial.sum_def]
  refine hs.mono le_rfl ?_
  rw [← Finset.mul_sum]
  exact Nat.mul_le_mul_left _ hP.2.2

theorem comp (hP : w973273 D B P) (hQ : w973273 D' B' Q) :
    w973273 (D + D * D') (B * (B' + 1) ^ D) (P.comp Q) := by
  have w220495 : ∀ e ∈ P.support, w973273 (D + D * D') (w258201 (P.coeff e) * (B' + 1) ^ D)
      (Polynomial.C (P.coeff e) * Q ^ e) := by
    intro e he
    have w378356 : e ≤ D := (le_natDegree_of_mem_supp e he).trans hP.1
    refine ((C (w597264 hP e)).mul (hQ.pow e)).mono ?_ ?_
    · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ w378356) _
    · exact Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_left (Nat.le_succ B') e).trans
          (Nat.pow_le_pow_right (Nat.succ_pos B') w378356))
  have hs := w412235 _ _ _ w220495
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def]
  refine hs.mono le_rfl ?_
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ hP.2.2

private theorem w048658 {c q : (MvPolynomial σ ℤ)[X]} (hc : c.Monic)
    (hq : q.natDegree ≤ c.natDegree) :
    q %ₘ c = q - Polynomial.C (q.coeff c.natDegree) * c := by
  refine (Polynomial.div_modByMonic_unique (Polynomial.C (q.coeff c.natDegree)) _ hc
    ⟨by ring, ?_⟩).2
  rw [Polynomial.degree_eq_natDegree hc.ne_zero, Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  rcases hm.eq_or_lt with h | h
  · subst h; rw [hc.coeff_natDegree, mul_one, sub_self]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt h),
      Polynomial.coeff_eq_zero_of_natDegree_lt h, mul_zero, sub_zero]

private theorem w894997 {c : (MvPolynomial σ ℤ)[X]} (hc : c.Monic) (hc1 : c ≠ 1)
    (hcs : w973273 D' B' c) (n : ℕ) :
    (Polynomial.X ^ n %ₘ c).natDegree ≤ D' ∧
      (∀ k, ((Polynomial.X ^ n %ₘ c).coeff k).totalDegree ≤ n * D') ∧
      w073961 (Polynomial.X ^ n %ₘ c) ≤ (B' + 1) ^ n := by
  have w795580 : ∀ p : (MvPolynomial σ ℤ)[X], (p %ₘ c).natDegree ≤ D' :=
    fun p => (Polynomial.natDegree_modByMonic_le p hc).trans hcs.1
  induction n with
  | zero =>
    have hpos : 0 < c.natDegree := by
      rcases Nat.eq_zero_or_pos c.natDegree with h | h
      · exact absurd (Polynomial.eq_one_of_monic_natDegree_zero hc h) hc1
      · exact h
    have h1 : (1 : (MvPolynomial σ ℤ)[X]) %ₘ c = 1 := by
      rw [Polynomial.modByMonic_eq_self_iff hc, Polynomial.degree_one,
        Polynomial.degree_eq_natDegree hc.ne_zero]
      exact_mod_cast hpos
    rw [pow_zero, h1]
    refine ⟨by simp, fun k => ?_, by simpa using (v122109 (σ := σ) 0).2.2⟩
    rw [Polynomial.coeff_one]
    split_ifs <;> simp
  | succ n ih =>
    obtain ⟨_, w595052, w560398⟩ := ih
    set r := Polynomial.X ^ n %ₘ c with hr
    have hlt : r.natDegree < c.natDegree := Polynomial.natDegree_modByMonic_lt _ hc hc1
    have hxr : (Polynomial.X * r).natDegree ≤ c.natDegree := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      have : (Polynomial.X : (MvPolynomial σ ℤ)[X]).natDegree ≤ 1 := Polynomial.natDegree_X_le
      omega
    have w424931 : Polynomial.X ^ (n + 1) %ₘ c = (Polynomial.X * r) %ₘ c := by
      have w157548 := Polynomial.modByMonic_add_div (Polynomial.X ^ n) c
      rw [← hr] at w157548
      have hx : Polynomial.X ^ (n + 1) =
          Polynomial.X * r + c * (Polynomial.X * (Polynomial.X ^ n /ₘ c)) := by
        linear_combination (-Polynomial.X : (MvPolynomial σ ℤ)[X]) * w157548
      rw [hx, Polynomial.add_modByMonic,
        (Polynomial.modByMonic_eq_zero_iff_dvd hc).2 (dvd_mul_right _ _), add_zero]
    have hxc : ∀ k, ((Polynomial.X * r).coeff k).totalDegree ≤ n * D' := by
      intro k
      rcases k with _ | k
      · simp
      · rw [Polynomial.coeff_X_mul]; exact w595052 k
    have hxs : w073961 (Polynomial.X * r) ≤ (B' + 1) ^ n := by
      refine (w855996 _ _).trans ?_
      have := (X (σ := σ)).2.2
      calc w073961 Polynomial.X * w073961 r ≤ 1 * w073961 r := Nat.mul_le_mul_right _ this
        _ ≤ (B' + 1) ^ n := by rw [one_mul]; exact w560398
    have hq := w048658 hc hxr
    set q := Polynomial.X * r
    set a := q.coeff c.natDegree
    have ha : w258201 a ≤ (B' + 1) ^ n := (w471532 q _).trans hxs
    refine ⟨w795580 _, fun k => ?_, ?_⟩
    · rw [w424931, hq, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact (hxc k).trans (Nat.mul_le_mul_right _ (Nat.le_succ n))
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h1 := hcs.2.1 k
        have h2 : a.totalDegree ≤ n * D' := hxc _
        rw [Nat.succ_mul]; omega
    · rw [w424931, hq]
      refine (w265819 _ _).trans ?_
      rw [sub_eq_add_neg] at *
      rw [w552580]
      have w775492 : w073961 (Polynomial.C a) ≤ w258201 a :=
        (C (σ := σ) (D := a.totalDegree) ⟨le_rfl, le_rfl⟩).2.2
      have hmul := (w855996 (Polynomial.C a) c).trans
        (Nat.mul_le_mul (w775492.trans ha) hcs.2.2)
      calc w073961 q + w073961 (Polynomial.C a * c)
          ≤ (B' + 1) ^ n + (B' + 1) ^ n * B' := Nat.add_le_add hxs hmul
        _ = (B' + 1) ^ (n + 1) := by ring

theorem v439107 {c : (MvPolynomial σ ℤ)[X]} (hc : c.Monic) (hcs : w973273 D' B' c)
    (hP : w973273 D B P) :
    w973273 ((D + 1) * (D' + 1)) (B * (B' + 1) ^ D) (P %ₘ c) := by
  by_cases hc1 : c = 1
  · subst hc1; rw [Polynomial.modByMonic_one]; exact v665726 _ _
  have w220495 : ∀ n ∈ P.support, w973273 ((D + 1) * (D' + 1))
      (w258201 (P.coeff n) * (B' + 1) ^ D)
      (Polynomial.C (P.coeff n) * (Polynomial.X ^ n %ₘ c)) := by
    intro n hn
    have w446003 : n ≤ D := (le_natDegree_of_mem_supp n hn).trans hP.1
    obtain ⟨h1, h2, h3⟩ := w894997 hc hc1 hcs n
    have hr : w973273 (max D' (n * D')) ((B' + 1) ^ n) (Polynomial.X ^ n %ₘ c) :=
      ⟨h1.trans (le_max_left _ _), fun k => (h2 k).trans (le_max_right _ _), h3⟩
    refine ((C (w597264 hP n)).mul hr).mono ?_ ?_
    · have : n * D' ≤ D * D' := Nat.mul_le_mul_right _ w446003
      have : max D' (n * D') ≤ D * D' + D' := max_le (by omega) (by omega)
      nlinarith
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos B') w446003)
  have hs := w412235 _ _ _ w220495
  have hsum : P %ₘ c = ∑ n ∈ P.support, Polynomial.C (P.coeff n) * (Polynomial.X ^ n %ₘ c) := by
    conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow P]
    induction P.support using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.add_modByMonic, ih,
        Polynomial.C_mul', Polynomial.C_mul', Polynomial.smul_modByMonic]
  rw [hsum]
  refine hs.mono le_rfl ?_
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ hP.2.2

theorem aeval {τ : Type*} [Finite τ] (G : MvPolynomial τ ℤ) (x : τ → (MvPolynomial σ ℤ)[X])
    (hx : ∀ v, w973273 D B (x v)) :
    w973273 (G.totalDegree * D) (w258201 G * (B + 1) ^ G.totalDegree)
      (MvPolynomial.aeval x G) := by
  classical
  have := Fintype.ofFinite τ
  have w220495 : ∀ m ∈ G.support, w973273 (G.totalDegree * D)
      ((G.coeff m).natAbs * (B + 1) ^ G.totalDegree)
      (algebraMap ℤ (MvPolynomial σ ℤ)[X] (G.coeff m) * ∏ v, x v ^ m v) := by
    intro m hm
    have w795580 : (∑ v, m v) ≤ G.totalDegree := by
      have := MvPolynomial.le_totalDegree hm
      rwa [Finsupp.sum_fintype _ _ (by simp)] at this
    have w728137 := w878607 Finset.univ (fun v => x v ^ m v) (fun v => m v * D)
      (fun v => B ^ m v) (fun v _ => (hx v).pow (m v))
    rw [← Finset.sum_mul, Finset.prod_pow_eq_pow_sum] at w728137
    have hc : w973273 0 (G.coeff m).natAbs
        (algebraMap ℤ (MvPolynomial σ ℤ)[X] (G.coeff m)) := by
      rw [eq_intCast]; exact v456241 0 _
    refine (hc.mul w728137).mono ?_ ?_
    · simpa using Nat.mul_le_mul_right D w795580
    · exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.le_succ B) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos B) w795580))
  have hs := w412235 _ _ _ w220495
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine hs.mono le_rfl ?_
  rw [← Finset.sum_mul]
  exact le_rfl

end w973273

end w439130.w611278
