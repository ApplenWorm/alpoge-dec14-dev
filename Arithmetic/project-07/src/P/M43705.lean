module
public import P.M88359
import P.M99787

@[expose] public section

noncomputable section
namespace w387988.w897473.w446784
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061 w387988.w233111

section w597018
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

def w479945 (n : ℕ) (h : ℝ) (p : F[X]) : Prop := p.natDegree ≤ n ∧ ∀ j, ht (p.coeff j) ≤ h

def w986320 (F : Type) [Field F] [NumberField F] [Algebra F K] (x : K) {M : ℕ}
    (b : Fin M → K) (n : ℕ) (h : ℝ) {ι : Type} [Fintype ι] (v : ι → K) (f : K) : Prop :=
  ∃ c : Fin M → ι → F[X], (∀ l i, (c l i).natDegree ≤ n ∧ ∀ j, ht ((c l i).coeff j) ≤ h) ∧
    f = ∑ l, ∑ i, aeval x (c l i) * b l * v i

theorem w479945.mono {n n' : ℕ} {h h' : ℝ} {p : F[X]} (hp : w479945 n h p)
    (hn : n ≤ n') (hh : h ≤ h') : w479945 n' h' p :=
  ⟨hp.1.trans hn, fun j => (hp.2 j).trans hh⟩

theorem w228691 {n : ℕ} {h : ℝ} (hh : 0 ≤ h) : w479945 n h (0 : F[X]) :=
  ⟨by simp, fun j => by simpa using hh⟩

theorem w118970 {n : ℕ} {h : ℝ} {a : F} (ha : ht a ≤ h) (hh : 0 ≤ h) :
    w479945 n h (C a) := by
  refine ⟨by simp, fun j => ?_⟩
  rw [coeff_C]
  split_ifs
  · exact ha
  · simpa using hh

theorem w547466 {n : ℕ} {h : ℝ} {p : F[X]} (hp : w479945 n h p) :
    w479945 n h (-p) :=
  ⟨by rw [natDegree_neg]; exact hp.1, fun j => by rw [coeff_neg, w120988]; exact hp.2 j⟩

theorem w097210 {ι : Type} (s : Finset ι) (y : ι → F) :
    ht (∑ i ∈ s, y i) ≤ ∑ i ∈ s, (ht (y i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [w080101 (y a) (∑ i ∈ s, y i)]

theorem w998906 {ι : Type} (s : Finset ι) (y : ι → F) {c : ℕ} {A : ℝ}
    (hA : 1 ≤ A) (hy : ∀ i ∈ s, ht (y i) ≤ c * A) :
    ht (∑ i ∈ s, y i) ≤ ((s.card * (c + 1) : ℕ) : ℝ) * A := by
  have w463900 : Real.log 2 ≤ A := (Real.log_two_lt_d9.le.trans (by norm_num)).trans hA
  refine (w097210 s y).trans ?_
  calc ∑ i ∈ s, (ht (y i) + Real.log 2) ≤ ∑ _i ∈ s, ((c : ℝ) * A + A) :=
        Finset.sum_le_sum fun i hi => by linarith [hy i hi]
    _ = ((s.card * (c + 1) : ℕ) : ℝ) * A := by
        rw [Finset.sum_const, nsmul_eq_mul]; push_cast; ring

theorem w488532 {ι : Type} (s : Finset ι) (p : ι → F[X]) {n c : ℕ} {A : ℝ}
    (hA : 1 ≤ A) (hp : ∀ i ∈ s, w479945 n (c * A) (p i)) :
    w479945 n (((s.card * (c + 1) : ℕ) : ℝ) * A) (∑ i ∈ s, p i) := by
  refine ⟨natDegree_sum_le_of_forall_le s p fun i hi => (hp i hi).1, fun j => ?_⟩
  rw [finsetSum_coeff]
  exact w998906 s _ hA fun i hi => (hp i hi).2 j

theorem w063542 {p p' : F[X]} {n c : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (hp : w479945 n (c * A) p) (hp' : w479945 n (c * A) p') :
    w479945 n (((2 * (c + 1) : ℕ) : ℝ) * A) (p - p') := by
  have w463900 : Real.log 2 ≤ A := (Real.log_two_lt_d9.le.trans (by norm_num)).trans hA
  refine ⟨(natDegree_sub_le p p').trans (max_le hp.1 hp'.1), fun j => ?_⟩
  rw [coeff_sub]
  have := w727055 (p.coeff j) (p'.coeff j)
  have h1 := hp.2 j
  have h2 := hp'.2 j
  push_cast
  nlinarith

theorem w320166 {p p' : F[X]} {n n' c c' : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (hp : w479945 n (c * A) p) (hp' : w479945 n' (c' * A) p') :
    w479945 (n + n') ((((n + n' + 1) * (c + c' + 1) : ℕ) : ℝ) * A) (p * p') := by
  have w671926 : (0 : ℝ) ≤ A := by linarith
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add hp.1 hp'.1), fun j => ?_⟩
  by_cases hj : n + n' < j
  · rw [coeff_eq_zero_of_natDegree_lt
      (natDegree_mul_le.trans (Nat.add_le_add hp.1 hp'.1) |>.trans_lt hj), w158926]
    positivity
  rw [not_lt] at hj
  rw [coeff_mul]
  refine (w998906 _ _ (c := c + c') hA fun x _ => ?_).trans ?_
  · refine (w748277 _ _).trans ?_
    have := hp.2 x.1
    have := hp'.2 x.2
    push_cast
    linarith
  · rw [Finset.Nat.card_antidiagonal]
    gcongr

theorem w928501 {p : F[X]} {n c : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (hp : w479945 n (c * A) p) : w479945 n (((n * (c + 1) : ℕ) : ℝ) * A) (derivative p) := by
  have w671926 : (0 : ℝ) ≤ A := by linarith
  refine ⟨natDegree_derivative_le p |>.trans (Nat.sub_le _ _ |>.trans hp.1), fun j => ?_⟩
  rw [coeff_derivative]
  by_cases hj : n < j + 1
  · rw [coeff_eq_zero_of_natDegree_lt (hp.1.trans_lt hj), zero_mul, w158926]
    positivity
  rw [not_lt] at hj
  have hsum : p.coeff (j + 1) * ((j : F) + 1) = ∑ _i ∈ Finset.range (j + 1), p.coeff (j + 1) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  rw [hsum]
  refine (w998906 _ _ hA fun _ _ => hp.2 (j + 1)).trans ?_
  rw [Finset.card_range]
  gcongr



omit [NumberField F] in
theorem w847821 (x : K) {M : ℕ} (b : Fin M → K)
    (hb : ∀ p : Fin M → F[X], ∑ a, aeval x (p a) * b a = 0 → ∀ a, p a = 0) (hM : 0 < M)
    {Q : F[X]} (hQ : Q ≠ 0) : aeval x Q ≠ 0 := by
  classical
  intro h
  have := hb (fun a => if a = ⟨0, hM⟩ then Q else 0) (by simp [apply_ite (aeval x), h])
    ⟨0, hM⟩
  simp only [↓reduceIte] at this
  exact hQ this

omit [NumberField F] in
theorem w504781 (x : K) {M : ℕ} (b : Fin M → K) {ι : Type} [Fintype ι]
    (v : ι → K) (Q : F[X]) (E : ι → Fin M → Fin M → F[X])
    (w214820 : ∀ i l, aeval x Q * (b l * v i) = ∑ a, aeval x (E i l a) * b a)
    (C' : Fin M → ι → F[X]) :
    aeval x Q * ∑ l, ∑ i, aeval x (C' l i) * b l * v i =
      ∑ a, aeval x (∑ l, ∑ i, C' l i * E i l a) * b a := by
  have h1 : ∀ l i, aeval x Q * (aeval x (C' l i) * b l * v i) =
      ∑ a, aeval x (C' l i * E i l a) * b a := by
    intro l i
    rw [show aeval x Q * (aeval x (C' l i) * b l * v i) =
      aeval x (C' l i) * (aeval x Q * (b l * v i)) by ring, w214820, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul]
    ring
  simp_rw [Finset.mul_sum, h1, map_sum, Finset.sum_mul]
  calc ∑ l, ∑ i, ∑ a, aeval x (C' l i * E i l a) * b a
      = ∑ l, ∑ a, ∑ i, aeval x (C' l i * E i l a) * b a :=
        Finset.sum_congr rfl fun l _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

omit [NumberField F] in
theorem w485950 (x : K) {M : ℕ} (b : Fin M → K)
    (hb : ∀ p : Fin M → F[X], ∑ a, aeval x (p a) * b a = 0 → ∀ a, p a = 0)
    {ι : Type} [Fintype ι] (v : ι → K) (f : K) (Q : F[X]) (hQx : aeval x Q ≠ 0)
    (E : ι → Fin M → Fin M → F[X]) (R : Fin M → F[X])
    (w214820 : ∀ i l, aeval x Q * (b l * v i) = ∑ a, aeval x (E i l a) * b a)
    (w574969 : aeval x Q * f = ∑ a, aeval x (R a) * b a) (C' : Fin M → ι → F[X]) :
    f = ∑ l, ∑ i, aeval x (C' l i) * b l * v i ↔ ∀ a, ∑ l, ∑ i, C' l i * E i l a = R a := by
  rw [← mul_right_inj' hQx, w574969, w504781 x b v Q E w214820 C']
  constructor
  · intro h a
    have h0 : ∑ a, aeval x (R a - ∑ l, ∑ i, C' l i * E i l a) * b a = 0 := by
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib, h, sub_self]
    exact (sub_eq_zero.mp (hb _ h0 a)).symm
  · intro h
    simp only [h]

omit [NumberField F] in
theorem w251974 (x : K) {M : ℕ} (b : Fin M → K)
    (hb : ∀ p : Fin M → F[X], ∑ a, aeval x (p a) * b a = 0 → ∀ a, p a = 0) (hM : 0 < M)
    {ι : Type} [Fintype ι] (v : ι → K) (i₀ : ι) (w573381 : v i₀ = 1) (f : K)
    (Q : F[X]) (w307765 : Q ≠ 0) (E : ι → Fin M → Fin M → F[X]) (R : Fin M → F[X]) (n : ℕ)
    (hQ : Q.natDegree ≤ n) (hE : ∀ i l a, (E i l a).natDegree ≤ n)
    (hR : ∀ a, (R a).natDegree ≤ n)
    (w214820 : ∀ i l, aeval x Q * (b l * v i) = ∑ a, aeval x (E i l a) * b a)
    (w574969 : aeval x Q * f = ∑ a, aeval x (R a) * b a)
    (hf : ∃ C' : Fin M → ι → F[X], f = ∑ l, ∑ i, aeval x (C' l i) * b l * v i) :
    ∃ C' : Fin M → ι → F[X], (∀ l i, (C' l i).natDegree ≤ 2 * n) ∧
      f = ∑ l, ∑ i, aeval x (C' l i) * b l * v i := by
  classical
  classical
  obtain ⟨C0, w819175⟩ := hf
  have hQx := w847821 x b hb hM w307765
  set U : Fin M → ι → F[X] := fun l i => C0 l i / Q with hU
  set w392597 : Fin M → ι → F[X] := fun l i => C0 l i % Q with w907243
  set W : Fin M → F[X] := fun a => ∑ l, ∑ i, U l i * E i l a with hW
  set C' : Fin M → ι → F[X] := fun l i => w392597 l i + if i = i₀ then W l else 0 with hC'
  have h1 : ∑ l, ∑ i, aeval x (C0 l i) * b l * v i = ∑ l, ∑ i, aeval x (w392597 l i) * b l * v i +
      aeval x Q * ∑ l, ∑ i, aeval x (U l i) * b l * v i := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← EuclideanDomain.div_add_mod (C0 l i) Q]
    simp only [hU, w907243, map_add, map_mul]
    ring
  rw [w504781 x b v Q E w214820 U] at h1
  have h2 : ∑ l, ∑ i, aeval x (C' l i) * b l * v i =
      ∑ l, ∑ i, aeval x (w392597 l i) * b l * v i + ∑ a, aeval x (W a) * b a := by
    simp only [hC', map_add, add_mul, Finset.sum_add_distrib, apply_ite (aeval x), map_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, w573381, mul_one]
  have w735188 : f = ∑ l, ∑ i, aeval x (C' l i) * b l * v i := by
    rw [h2, w819175, h1]
  refine ⟨C', fun l i => ?_, w735188⟩
  have w087754 : ∀ l i, (w392597 l i).natDegree ≤ n := by
    intro l i
    by_cases w308868 : Q.natDegree = 0
    · have hunit : IsUnit Q := by
        rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree w307765, w308868]
        rfl
      simp only [w907243, EuclideanDomain.mod_eq_zero.mpr (hunit.dvd), natDegree_zero, zero_le]
    · exact (Polynomial.natDegree_mod_lt _ w308868).le.trans hQ
  by_cases hi : i = i₀
  swap
  · simp only [hC', hi, ite_false, add_zero]
    exact (w087754 l i).trans (by omega)
  subst hi
  have w724196 := (w485950 x b hb v f Q hQx E R w214820 w574969 C').1 w735188 l
  have w076856 : ∀ l' a, E i l' a = if a = l' then Q else 0 := by
    intro l' a
    have h0 : ∑ a, aeval x (E i l' a - if a = l' then Q else 0) * b a = 0 := by
      have := w214820 i l'
      rw [w573381, mul_one] at this
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib, ← this, apply_ite (aeval x), ite_mul,
        zero_mul, map_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self]
    exact sub_eq_zero.mp (hb _ h0 a)
  have hsplit : ∀ l', ∑ i', C' l' i' * E i' l' l =
      C' l' i * E i l' l + ∑ i' ∈ Finset.univ.erase i, C' l' i' * E i' l' l := by
    intro l'
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [hsplit, Finset.sum_add_distrib, w076856, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] at w724196
  have w103354 := eq_sub_of_add_eq w724196
  have hdvd : C' l i ∣ R l - ∑ l', ∑ i' ∈ Finset.univ.erase i, C' l' i' * E i' l' l :=
    ⟨Q, w103354.symm⟩
  by_cases hz : R l - ∑ l', ∑ i' ∈ Finset.univ.erase i, C' l' i' * E i' l' l = 0
  · rw [hz] at w103354
    rcases mul_eq_zero.mp w103354 with h | h
    · rw [h, natDegree_zero]; exact Nat.zero_le _
    · exact absurd h w307765
  refine (Polynomial.natDegree_le_of_dvd hdvd hz).trans ?_
  refine (natDegree_sub_le _ _).trans (max_le ((hR l).trans (by omega)) ?_)
  refine natDegree_sum_le_of_forall_le _ _ fun l' _ => natDegree_sum_le_of_forall_le _ _
    fun i' hi' => ?_
  have hi'' : i' ≠ i := Finset.ne_of_mem_erase hi'
  refine (natDegree_mul_le).trans ?_
  simp only [hC', hi'', ite_false, add_zero]
  have := w087754 l' i'
  have := hE i' l' l
  omega

omit [NumberField F] in
theorem w107057 {M N : ℕ} {ι : Type} [Fintype ι]
    (E : ι → Fin M → Fin M → F[X]) (z : Fin M × ι × Fin N → F) (a : Fin M) (e : ℕ) :
    (∑ l, ∑ i, (∑ j : Fin N, C (z (l, i, j)) * X ^ (j : ℕ)) * E i l a).coeff e =
      ∑ s : Fin M × ι × Fin N, (X ^ (s.2.2 : ℕ) * E s.2.1 s.1 a).coeff e * z s := by
  simp only [Finset.sum_mul, finsetSum_coeff, Fintype.sum_prod_type, mul_assoc, coeff_C_mul]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => mul_comm _ _

omit [NumberField F] in
theorem w023459 {N : ℕ} (p : F[X]) (hp : p.natDegree < N) :
    p = ∑ j : Fin N, C (p.coeff j) * X ^ (j : ℕ) := by
  conv_lhs => rw [p.as_sum_range' N hp]
  rw [Fin.sum_univ_eq_sum_range (fun j => C (p.coeff j) * X ^ j) N]
  simp only [C_mul_X_pow_eq_monomial]

omit [NumberField F] in
theorem w629655 {N : ℕ} (w : Fin N → F) :
    (∑ j : Fin N, C (w j) * X ^ (j : ℕ)).natDegree ≤ N - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (by have := j.2; omega)

theorem w206073 {N : ℕ} (w : Fin N → F) {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ j, ht (w j) ≤ B) (k : ℕ) :
    ht ((∑ j : Fin N, C (w j) * X ^ (j : ℕ)).coeff k) ≤ B := by
  classical
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases hk : k < N
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simpa using hw _
    · intro j _ hj
      rw [ite_eq_right_iff]
      intro h
      exact absurd (Fin.ext h.symm) hj
    · simp
  · rw [Finset.sum_eq_zero]
    · simpa using hB
    · intro j _
      rw [ite_eq_right_iff]
      intro h
      have := j.2
      omega

theorem w254049 (hS : w545693) (x : K) {M : ℕ} (b : Fin M → K)
    (hb : ∀ p : Fin M → F[X], ∑ a, aeval x (p a) * b a = 0 → ∀ a, p a = 0) (hM : 0 < M)
    {ι : Type} [Fintype ι] (v : ι → K) (i₀ : ι) (w573381 : v i₀ = 1) (f : K)
    (Q : F[X]) (w307765 : Q ≠ 0) (E : ι → Fin M → Fin M → F[X]) (R : Fin M → F[X]) (n c : ℕ) (A : ℝ)
    (hA : 1 ≤ A) (hQ : w479945 n (c * A) Q) (hE : ∀ i l a, w479945 n (c * A) (E i l a))
    (hR : ∀ a, w479945 n (c * A) (R a))
    (w214820 : ∀ i l, aeval x Q * (b l * v i) = ∑ a, aeval x (E i l a) * b a)
    (w574969 : aeval x Q * f = ∑ a, aeval x (R a) * b a)
    (hf : ∃ C' : Fin M → ι → F[X], f = ∑ l, ∑ i, aeval x (C' l i) * b l * v i) :
    w986320 F x b (2 * n)
      ((((M * (3 * n + 1) + M * Fintype.card ι * (2 * n + 1) + 2) ^
        (M * (3 * n + 1) + M * Fintype.card ι * (2 * n + 1) + 2) : ℕ) : ℝ) * (1 + c * A)) v f := by
  classical
  have hQx := w847821 x b hb hM w307765
  obtain ⟨C', w795580, hC'⟩ := w251974 x b hb hM v i₀ w573381 f Q w307765 E R n hQ.1
    (fun i l a => (hE i l a).1) (fun a => (hR a).1) w214820 w574969 hf
  have w724196 := (w485950 x b hb v f Q hQx E R w214820 w574969 C').1 hC'
  have w906234 : Fintype.card (Fin M × Fin (3 * n + 1)) = M * (3 * n + 1) := by simp
  have w277847 : Fintype.card (Fin M × ι × Fin (2 * n + 1)) = M * Fintype.card ι * (2 * n + 1) := by
    simp [mul_assoc]
  set w790517 := Fintype.equivFinOfCardEq w906234
  set w683407 := Fintype.equivFinOfCardEq w277847
  let w333906 : Matrix (Fin (M * (3 * n + 1))) (Fin (M * Fintype.card ι * (2 * n + 1))) F :=
    Matrix.of fun r s => (X ^ ((w683407.symm s).2.2 : ℕ) *
      E (w683407.symm s).2.1 (w683407.symm s).1 (w790517.symm r).1).coeff (w790517.symm r).2
  let w733748 : Fin (M * (3 * n + 1)) → F := fun r => (R (w790517.symm r).1).coeff (w790517.symm r).2
  have hmul : ∀ (w : Fin M × ι × Fin (2 * n + 1) → F) r,
      w333906.mulVec (fun s => w (w683407.symm s)) r = (∑ l, ∑ i, (∑ j : Fin (2 * n + 1),
        C (w (l, i, j)) * X ^ (j : ℕ)) * E i l (w790517.symm r).1).coeff (w790517.symm r).2 := by
    intro w r
    rw [w107057]
    simp only [Matrix.mulVec, dotProduct, w333906, Matrix.of_apply]
    exact Equiv.sum_comp w683407.symm
      (fun s => (X ^ (s.2.2 : ℕ) * E s.2.1 s.1 (w790517.symm r).1).coeff (w790517.symm r).2 * w s)
  have w096944 : ∀ l i, ∑ j : Fin (2 * n + 1), C ((C' l i).coeff j) * X ^ (j : ℕ) = C' l i :=
    fun l i => (w023459 _ (by have := w795580 l i; omega)).symm
  have w751396 : ∃ w, w333906.mulVec w = w733748 := by
    refine ⟨fun s => (C' (w683407.symm s).1 (w683407.symm s).2.1).coeff (w683407.symm s).2.2, funext fun r => ?_⟩
    have := hmul (fun s => (C' s.1 s.2.1).coeff s.2.2) r
    simp only [w096944, w724196] at this
    exact this
  have w023342 : ∀ r s, ht (w333906 r s) ≤ c * A := by
    intro r s
    simp only [w333906, Matrix.of_apply, coeff_X_pow_mul']
    split_ifs
    · exact (hE _ _ _).2 _
    · rw [w158926]; positivity
  have w731222 : ∀ r, ht (w733748 r) ≤ c * A := fun r => (hR _).2 _
  obtain ⟨w, hw, w291673⟩ := hS F _ _ w333906 w733748 (c * A) (by positivity) w023342 w731222 w751396
  set z : Fin M × ι × Fin (2 * n + 1) → F := fun s => w (w683407 s) with hz
  have hzw : (fun s => z (w683407.symm s)) = w := funext fun s => by simp [z]
  have hPdeg : ∀ l i, (∑ j : Fin (2 * n + 1), C (z (l, i, j)) * X ^ (j : ℕ)).natDegree ≤ 2 * n :=
    fun l i => (w629655 _).trans (by omega)
  refine ⟨fun l i => ∑ j : Fin (2 * n + 1), C (z (l, i, j)) * X ^ (j : ℕ),
    fun l i => ⟨hPdeg l i, fun k => ?_⟩, ?_⟩
  · refine w206073 _ (by positivity) (fun j => ?_) k
    refine (w291673 _).trans (le_of_eq ?_)
    push_cast
    ring
  · rw [w485950 x b hb v f Q hQx E R w214820 w574969]
    intro a
    ext k
    by_cases hk : k < 3 * n + 1
    · have := congrFun hw (w790517 (a, ⟨k, hk⟩))
      rw [← hzw, hmul] at this
      simpa [w733748] using this
    · rw [coeff_eq_zero_of_natDegree_lt, coeff_eq_zero_of_natDegree_lt]
      · have := (hR a).1
        omega
      · refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ fun l _ =>
          natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans
            (add_le_add (hPdeg l i) (hE i l a).1)) ?_
        omega

end w597018

end w387988.w897473.w446784
