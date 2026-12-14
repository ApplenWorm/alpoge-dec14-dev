import P.M81933

noncomputable section

namespace w439130.w078010

open MvPolynomial
open scoped Pointwise

variable {A ι : Type} [CommRing A]

private def w322452 (n : ℕ) : Ideal (MvPolynomial ι A) where
  carrier := {p | ∀ a ∈ p.support, n ≤ a.degree}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq a ha
    classical
    rcases Finset.mem_union.1 (support_add ha) with h | h
    exacts [hp a h, hq a h]
  smul_mem' := by
    intro r p hp a ha
    classical
    obtain ⟨b, -, d, hd, rfl⟩ := Finset.mem_add.1 (support_mul r p ha)
    rw [map_add]
    exact (hp d hd).trans (Nat.le_add_left _ _)

private theorem w363640 (p : MvPolynomial ι A) : p ∈ w322452 0 :=
  fun _ _ => Nat.zero_le _

private theorem w544958 {m n : ℕ} (h : m ≤ n) :
    (w322452 n : Ideal (MvPolynomial ι A)) ≤ w322452 m :=
  fun _ hp a ha => h.trans (hp a ha)

private theorem w773695 {m n : ℕ} {p q : MvPolynomial ι A} (hp : p ∈ w322452 m)
    (hq : q ∈ w322452 n) : p * q ∈ w322452 (m + n) := by
  intro a ha
  classical
  obtain ⟨b, hb, d, hd, rfl⟩ := Finset.mem_add.1 (support_mul p q ha)
  rw [map_add]
  exact Nat.add_le_add (hp b hb) (hq d hd)

private theorem w137498 (j : ι) : (X j : MvPolynomial ι A) ∈ w322452 1 := by
  intro a ha
  classical
  rw [mem_support_iff, coeff_X] at ha
  split_ifs at ha with h
  · rw [← h, Finsupp.degree_single]
  · exact absurd rfl ha

private theorem w828943 {n : ℕ} {p : MvPolynomial ι A}
    (hp : p ∈ w322452 n) {a : ι →₀ ℕ} (ha : a.degree < n) : p.coeff a = 0 :=
  notMem_support_iff.1 fun h => absurd (hp a h) (by omega)

private theorem v999178 {n α β : ℕ} {x x' y y' : MvPolynomial ι A}
    (hy : y ∈ w322452 β) (hx' : x' ∈ w322452 α) (hx : x - x' ∈ w322452 (n + α - 1))
    (hy' : y - y' ∈ w322452 (n + β - 1)) : x * y - x' * y' ∈ w322452 (n + (α + β) - 1) := by
  have e : x * y - x' * y' = (x - x') * y + x' * (y - y') := by ring
  rw [e]
  refine add_mem (w544958 ?_ (w773695 hx hy))
    (w544958 ?_ (w773695 hx' hy')) <;> omega

private theorem w715612 {x : MvPolynomial ι A} (hx : x ∈ w322452 1) (e : ℕ) :
    x ^ e ∈ w322452 e := by
  induction e with
  | zero => exact w363640 _
  | succ e ih => rw [pow_succ]; exact w773695 ih hx

private theorem w615887 {n : ℕ} {x y : MvPolynomial ι A} (hx : x ∈ w322452 1)
    (hy : y ∈ w322452 1) (hxy : x - y ∈ w322452 n) (e : ℕ) :
    x ^ e - y ^ e ∈ w322452 (n + e - 1) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact v999178 (α := e) (β := 1) hx (w715612 hy e) ih (by simpa using hxy)

private theorem w036790 {n : ℕ} {u v : ι → MvPolynomial ι A} (hu : ∀ i, u i ∈ w322452 1)
    (w573381 : ∀ i, v i ∈ w322452 1) (huv : ∀ i, u i - v i ∈ w322452 n) (e : ι → ℕ)
    (s : Finset ι) : (∏ i ∈ s, u i ^ e i) ∈ w322452 (∑ i ∈ s, e i) ∧
      (∏ i ∈ s, u i ^ e i) - ∏ i ∈ s, v i ^ e i ∈ w322452 (n + ∑ i ∈ s, e i - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using w363640 1, by simp⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    exact ⟨w773695 (w715612 (hu i) _) ih.1,
      v999178 ih.1 (w715612 (w573381 i) _) (w615887 (hu i) (w573381 i) (huv i) _)
        ih.2⟩

private theorem w472372 (u : ι → MvPolynomial ι A) (p : MvPolynomial ι A) :
    aeval u p = ∑ a ∈ p.support, C (p.coeff a) * ∏ i ∈ a.support, u i ^ a i := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]

private theorem w290234 {k : ℕ} {u : ι → MvPolynomial ι A} (hu : ∀ i, u i ∈ w322452 1)
    {p : MvPolynomial ι A} (hp : p ∈ w322452 k) : aeval u p ∈ w322452 k := by
  rw [w472372]
  refine Ideal.sum_mem _ fun a ha => Ideal.mul_mem_left _ _ ?_
  have := (w036790 (n := 0) hu hu (fun i => by simp) a a.support).1
  rw [← Finsupp.degree_apply] at this
  exact w544958 (hp a ha) this

private theorem w755583 {n k : ℕ} {u v : ι → MvPolynomial ι A}
    (hu : ∀ i, u i ∈ w322452 1) (w573381 : ∀ i, v i ∈ w322452 1) (huv : ∀ i, u i - v i ∈ w322452 n)
    {p : MvPolynomial ι A} (hp : p ∈ w322452 k) :
    aeval u p - aeval v p ∈ w322452 (n + k - 1) := by
  rw [w472372, w472372, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun a ha => ?_
  rw [← mul_sub]
  refine Ideal.mul_mem_left _ _ (w544958 ?_ (w036790 hu w573381 huv a a.support).2)
  have := hp a ha
  rw [Finsupp.degree_apply] at this
  omega

private theorem w922060 (u v : ι → MvPolynomial ι A) (p : MvPolynomial ι A) :
    aeval u (aeval v p) = aeval (fun j => aeval u (v j)) p := by
  rw [← AlgHom.comp_apply, comp_aeval]

section Matrix

variable [Fintype ι]

private def w640790 (M : Matrix ι ι A) (y : ι → MvPolynomial ι A) (i : ι) :
    MvPolynomial ι A :=
  ∑ j, C (M i j) * y j

private theorem w156069 (M N : Matrix ι ι A) (y : ι → MvPolynomial ι A) (i : ι) :
    w640790 M (w640790 N y) i = w640790 (M * N) y i := by
  simp only [w640790, Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul,
    mul_assoc]
  exact Finset.sum_comm

private theorem w960484 [DecidableEq ι] (y : ι → MvPolynomial ι A) (i : ι) :
    w640790 1 y i = y i := by
  simp [w640790, Matrix.one_apply]

private theorem w848622 (M : Matrix ι ι A) (y z : ι → MvPolynomial ι A) (i : ι) :
    w640790 M y i - w640790 M z i = w640790 M (fun j => y j - z j) i := by
  simp [w640790, mul_sub, Finset.sum_sub_distrib]

private theorem w179979 {I : Ideal (MvPolynomial ι A)} (M : Matrix ι ι A)
    {y : ι → MvPolynomial ι A} (hy : ∀ j, y j ∈ I) (i : ι) : w640790 M y i ∈ I :=
  Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hy j)

private theorem w047524 (M : Matrix ι ι A) (g : ι → MvPolynomial ι A) (i : ι) :
    aeval g (w640790 M X i) = w640790 M g i := by
  simp [w640790, algebraMap_eq]

private theorem w871490 (M : Matrix ι ι A) (i j : ι) :
    (w640790 M X i).coeff (Finsupp.single j 1) = M i j := by
  classical
  simp [w640790, coeff_C_mul, coeff_X, Finsupp.single_left_inj one_ne_zero]

private theorem w566787 (M : Matrix ι ι A) (i : ι) {a : ι →₀ ℕ}
    (ha : a.degree ≠ 1) : (w640790 M X i).coeff a = 0 := by
  classical
  simp only [w640790, coeff_sum, coeff_C_mul, coeff_X]
  refine Finset.sum_eq_zero fun l _ => ?_
  have hl : Finsupp.single l 1 ≠ a := fun e => ha (by rw [← e, Finsupp.degree_single])
  simp [hl]

private def w074044 (h : ι → MvPolynomial ι A) : Matrix ι ι A :=
  Matrix.of fun i j => (h i).coeff (Finsupp.single j 1)

private def w766577 (h : ι → MvPolynomial ι A) (i : ι) : MvPolynomial ι A :=
  h i - w640790 (w074044 h) X i

private theorem w832150 (h : ι → MvPolynomial ι A) (i : ι) :
    h i = w640790 (w074044 h) X i + w766577 h i := by
  simp [w766577]

private theorem w647475 {h : ι → MvPolynomial ι A} (h0 : ∀ i, (h i).coeff 0 = 0) (i : ι) :
    w766577 h i ∈ w322452 2 := by
  intro a ha
  by_contra hlt
  rw [mem_support_iff] at ha
  apply ha
  rcases (by omega : a.degree = 0 ∨ a.degree = 1) with hd | hd
  · rw [Finsupp.degree_eq_zero_iff] at hd
    subst hd
    rw [w766577, coeff_sub, h0, w566787 _ _ (by simp), sub_zero]
  · have hmem : a ∈ {d : ι →₀ ℕ | d.degree = 1} := hd
    rw [← Finsupp.range_single_one] at hmem
    obtain ⟨l, rfl⟩ := hmem
    rw [w766577, coeff_sub, w871490, w074044, Matrix.of_apply, sub_self]

end Matrix

private def w579491 (Φ : ℕ → AddSubgroup A) (c k : ℕ) (f : MvPolynomial ι A) : Prop :=
  f ∈ w322452 k ∧ ∀ a, f.coeff a ∈ Φ (3 * c * a.degree - 2 * c * k)

private theorem w308609 {c k l d e : ℕ} (hk : k ≤ d) (hl : l ≤ e) :
    3 * c * (d + e) - 2 * c * (k + l) = (3 * c * d - 2 * c * k) + (3 * c * e - 2 * c * l) := by
  have h1 : c * k ≤ c * d := Nat.mul_le_mul_left c hk
  have h2 : c * l ≤ c * e := Nat.mul_le_mul_left c hl
  have e1 : 3 * c * (d + e) = 3 * (c * d) + 3 * (c * e) := by ring
  have e2 : 2 * c * (k + l) = 2 * (c * k) + 2 * (c * l) := by ring
  have w694113 : 3 * c * d = 3 * (c * d) := by ring
  have w033666 : 2 * c * k = 2 * (c * k) := by ring
  have w574061 : 3 * c * e = 3 * (c * e) := by ring
  have w727708 : 2 * c * l = 2 * (c * l) := by ring
  rw [e1, e2, w694113, w033666, w574061, w727708]
  omega

private theorem w317206 {c d e : ℕ} (he : 2 ≤ e) (hed : e ≤ d) :
    c + (3 * c * d - 2 * c * e) ≤ 3 * c * d - 3 * c := by
  have h1 : c * 2 ≤ c * e := Nat.mul_le_mul_left c he
  have h2 : c * e ≤ c * d := Nat.mul_le_mul_left c hed
  have e1 : 3 * c * d = 3 * (c * d) := by ring
  have e2 : 2 * c * e = 2 * (c * e) := by ring
  rw [e1, e2]
  omega

private theorem w800161 {c d : ℕ} (hd : 1 ≤ d) :
    c + (3 * c * d - 3 * c) ≤ 3 * c * d - 2 * c * 1 := by
  have h1 : c * 1 ≤ c * d := Nat.mul_le_mul_left c hd
  have e1 : 3 * c * d = 3 * (c * d) := by ring
  rw [e1]
  omega

section Bounds

variable {Φ : ℕ → AddSubgroup A} {c : ℕ} (hmono : Monotone Φ) (h1 : (1 : A) ∈ Φ 0)
  (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
include hmul

private theorem w579491.mul {k l : ℕ} {f g : MvPolynomial ι A} (hf : w579491 Φ c k f)
    (hg : w579491 Φ c l g) : w579491 Φ c (k + l) (f * g) := by
  refine ⟨w773695 hf.1 hg.1, fun a => ?_⟩
  classical
  rw [coeff_mul]
  refine AddSubgroup.sum_mem _ fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases hx1 : x.1 ∈ f.support
  swap
  · rw [notMem_support_iff.1 hx1, zero_mul]; exact zero_mem _
  by_cases hx2 : x.2 ∈ g.support
  swap
  · rw [notMem_support_iff.1 hx2, mul_zero]; exact zero_mem _
  have hd : x.1.degree + x.2.degree = a.degree := by rw [← hx, map_add]
  have := hmul _ _ _ _ (hf.2 x.1) (hg.2 x.2)
  rwa [← w308609 (hf.1 _ hx1) (hg.1 _ hx2), hd] at this

include h1 in
private theorem w579491.v629363 {u : ι → MvPolynomial ι A}
    (hu : ∀ i, w579491 Φ c 1 (u i)) (e : ι → ℕ) (s : Finset ι) :
    w579491 Φ c (∑ i ∈ s, e i) (∏ i ∈ s, u i ^ e i) := by
  classical
  have w313712 : w579491 Φ c 0 (1 : MvPolynomial ι A) := by
    refine ⟨w363640 1, fun a => ?_⟩
    rw [coeff_one]
    split_ifs with ha
    · subst ha; simpa using h1
    · exact zero_mem _
  have w462571 : ∀ i n, w579491 Φ c n (u i ^ n) := by
    intro i n
    induction n with
    | zero => simpa using w313712
    | succ n ih => rw [pow_succ]; exact w579491.mul hmul ih (hu i)
  induction s using Finset.induction_on with
  | empty => simpa using w313712
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact w579491.mul hmul (w462571 i _) ih

variable [Fintype ι] {h : ι → MvPolynomial ι A} (h0 : ∀ i, (h i).coeff 0 = 0)
  (hc : ∀ i a, (h i).coeff a ∈ Φ c)

omit hmul in
include h0 hc in
private theorem w083901 (j : ι) (b : ι →₀ ℕ) : (w766577 h j).coeff b ∈ Φ c := by
  by_cases hb : b ∈ (w766577 h j).support
  · have := w647475 h0 j b hb
    rw [w766577, coeff_sub, w566787 _ _ (by omega), sub_zero]
    exact hc j b
  · rw [notMem_support_iff.1 hb]; exact zero_mem _

include hmono h1 h0 hc in
private theorem w477477 {g : ι → MvPolynomial ι A}
    (hg : ∀ i, w579491 Φ c 1 (g i)) (j : ι) (a : ι →₀ ℕ) :
    (X j - aeval g (w766577 h j)).coeff a ∈ Φ (3 * c * a.degree - 3 * c) := by
  classical
  rw [coeff_sub]
  refine sub_mem ?_ ?_
  · rw [coeff_X]
    split_ifs with ha
    · subst ha; simpa using h1
    · exact zero_mem _
  · rw [w472372, coeff_sum]
    refine AddSubgroup.sum_mem _ fun b hb => ?_
    rw [coeff_C_mul]
    have hb2 := w647475 h0 j b hb
    have hP := w579491.v629363 h1 hmul hg b b.support
    rw [← Finsupp.degree_apply] at hP
    by_cases ha : a ∈ (∏ i ∈ b.support, g i ^ b i).support
    · exact hmono (w317206 hb2 (hP.1 a ha))
        (hmul _ _ _ _ (w083901 h0 hc j b) (hP.2 a))
    · rw [notMem_support_iff.1 ha, mul_zero]; exact zero_mem _

private def w935716 (h : ι → MvPolynomial ι A) (B : Matrix ι ι A) (g : ι → MvPolynomial ι A)
    (i : ι) : MvPolynomial ι A :=
  w640790 B (fun j => X j - aeval g (w766577 h j)) i

include hmono h1 h0 hc in
private theorem w426607 {B : Matrix ι ι A} (hB : ∀ i j, B i j ∈ Φ c)
    {g : ι → MvPolynomial ι A} (hg : ∀ i, w579491 Φ c 1 (g i)) (i : ι) :
    w579491 Φ c 1 (w935716 h B g i) := by
  have w472461 : w935716 h B g i ∈ w322452 1 :=
    w179979 B (fun j => sub_mem (w137498 j) (w544958 (by norm_num)
      (w290234 (fun l => (hg l).1) (w647475 h0 j)))) i
  refine ⟨w472461, fun a => ?_⟩
  by_cases ha : a ∈ (w935716 h B g i).support
  · have hd := w472461 a ha
    rw [w935716, w640790, coeff_sum]
    refine AddSubgroup.sum_mem _ fun j _ => ?_
    rw [coeff_C_mul]
    exact hmono (w800161 hd)
      (hmul _ _ _ _ (hB i j) (w477477 hmono h1 hmul h0 hc hg j a))
  · rw [notMem_support_iff.1 ha]; exact zero_mem _

include hmono h1 h0 hc in
private theorem w548047 {B : Matrix ι ι A} (hB : ∀ i j, B i j ∈ Φ c) (n : ℕ) :
    (∀ i, w579491 Φ c 1 ((w935716 h B)^[n] 0 i)) ∧
      ∀ i, (w935716 h B)^[n + 1] 0 i - (w935716 h B)^[n] 0 i ∈ w322452 (n + 1) := by
  induction n with
  | zero =>
    have hz : ∀ i, w579491 Φ c 1 ((0 : ι → MvPolynomial ι A) i) :=
      fun i => ⟨zero_mem _, fun a => by simp⟩
    refine ⟨hz, fun i => ?_⟩
    simpa using (w426607 hmono h1 hmul h0 hc hB hz i).1
  | succ n ih =>
    obtain ⟨ihb, hdiff⟩ := ih
    have hs : (w935716 h B)^[n + 1] 0 = w935716 h B ((w935716 h B)^[n] 0) :=
      Function.iterate_succ_apply' _ _ _
    rw [Function.iterate_succ_apply' _ (n + 1), hs]
    rw [hs] at hdiff
    generalize (w935716 h B)^[n] 0 = s at ihb hdiff ⊢
    have hb := w426607 hmono h1 hmul h0 hc hB ihb
    refine ⟨hb, fun i => ?_⟩
    rw [w935716, w935716, w848622]
    refine w179979 B (fun j => ?_) i
    have := w755583 (fun l => (hb l).1) (fun l => (ihb l).1) hdiff
      (w647475 h0 j)
    have e : X j - aeval (w935716 h B s) (w766577 h j) - (X j - aeval s (w766577 h j)) =
        -(aeval (w935716 h B s) (w766577 h j) - aeval s (w766577 h j)) := by ring
    rw [e]
    exact neg_mem (w544958 (by omega) this)

end Bounds

private theorem w924827 [Fintype ι] [DecidableEq ι] (Φ : ℕ → AddSubgroup A) (c t : ℕ)
    (h : ι → MvPolynomial ι A) (B : Matrix ι ι A) (hmono : Monotone Φ) (h1 : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b)) (h0 : ∀ i, (h i).coeff 0 = 0)
    (hc : ∀ i a, (h i).coeff a ∈ Φ c) (hB : ∀ i j, B i j ∈ Φ c) (w482950 : B * w074044 h = 1) :
    ∃ g : ι → MvPolynomial ι A, (∀ i, w579491 Φ c 1 (g i)) ∧
      (∀ i, aeval g (h i) - X i ∈ w322452 (t + 1)) ∧
      ∀ i, g i - w640790 B X i ∈ w322452 2 := by
  have w493937 : w074044 h * B = 1 := mul_eq_one_comm.1 w482950
  obtain ⟨hbs, hdiff⟩ := w548047 hmono h1 hmul h0 hc hB t
  refine ⟨(w935716 h B)^[t + 1] 0, (w548047 hmono h1 hmul h0 hc hB (t + 1)).1, ?_⟩
  rw [Function.iterate_succ_apply'] at hdiff ⊢
  generalize (w935716 h B)^[t] 0 = s at hbs hdiff ⊢
  have hbg := w426607 hmono h1 hmul h0 hc hB hbs
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have w745081 : w640790 (w074044 h) (w935716 h B s) i = X i - aeval s (w766577 h i) := by
      rw [show w935716 h B s = w640790 B (fun j => X j - aeval s (w766577 h j)) from rfl,
        w156069, w493937, w960484]
    rw [w832150 h i, map_add, w047524, w745081]
    have := w755583 (fun l => (hbg l).1) (fun l => (hbs l).1) hdiff
      (w647475 h0 i)
    have e : X i - aeval s (w766577 h i) + aeval (w935716 h B s) (w766577 h i) - X i =
        aeval (w935716 h B s) (w766577 h i) - aeval s (w766577 h i) := by ring
    rw [e]
    exact w544958 (by omega) this
  · rw [w935716, w848622]
    refine w179979 B (fun j => ?_) i
    rw [sub_sub_cancel_left]
    exact neg_mem (w290234 (fun l => (hbs l).1) (w647475 h0 j))

theorem w812372 : w693050 := by
  intro A ι _ _ _ Φ c t h B hmono h1 hmul hh hB w482950
  have h0 : ∀ i, (h i).coeff 0 = 0 := fun i => (hh i).1
  have hc : ∀ i a, (h i).coeff a ∈ Φ c := fun i => (hh i).2
  have w110086 : B * w074044 h = 1 := w482950
  obtain ⟨g, hgb, w922449, w072431⟩ := w924827 Φ c t h B hmono h1 hmul h0 hc hB w110086
  have w211368 : w074044 g = B := by
    ext i j
    have := w828943 (w072431 i) (a := Finsupp.single j 1) (by simp)
    rw [coeff_sub, w871490, sub_eq_zero] at this
    exact this
  have hg0 : ∀ i, (g i).coeff 0 = 0 := fun i => w828943 (hgb i).1 (by simp)
  obtain ⟨k, w777486, hgk, -⟩ := w924827 (fun _ => (⊤ : AddSubgroup A)) 0 t g (w074044 h)
    (fun _ _ _ => le_rfl) (AddSubgroup.mem_top 1) (fun _ _ _ _ _ _ => AddSubgroup.mem_top _) hg0
    (fun _ _ => AddSubgroup.mem_top _) (fun _ _ => AddSubgroup.mem_top _)
    (by rw [w211368]; exact mul_eq_one_comm.1 w110086)
  have hg1 : ∀ i, g i ∈ w322452 1 := fun i => (hgb i).1
  have w578897 : ∀ i, k i ∈ w322452 1 := fun i => (w777486 i).1
  have w420040 : ∀ i, h i ∈ w322452 1 := by
    intro i a ha
    by_contra hlt
    have ha0 : a = 0 := (Finsupp.degree_eq_zero_iff a).1 (by omega)
    subst ha0
    exact (mem_support_iff.1 ha) (h0 i)
  have hhk : ∀ i, h i - k i ∈ w322452 (t + 1) := by
    intro i
    have w532039 : ∀ j, aeval k (g j) ∈ w322452 1 := fun j => w290234 w578897 (hg1 j)
    have e1 := w755583 w532039 w137498 hgk (w420040 i)
    rw [aeval_X_left_apply, ← w922060] at e1
    have e2 := w290234 w578897 (w922449 i)
    rw [map_sub, aeval_X] at e2
    have := sub_mem e2 e1
    rw [sub_sub_sub_cancel_left] at this
    simpa using this
  refine ⟨g, fun i => ⟨hg0 i, fun a => hmono (Nat.sub_le _ _) ((hgb i).2 a),
    fun a ha => w922449 i a ha, fun a ha => ?_⟩⟩
  have w694113 := w755583 w420040 w578897 hhk (hg1 i)
  have := add_mem w694113 (hgk i)
  rw [sub_add_sub_cancel] at this
  exact (by simpa using this : _ ∈ w322452 (t + 1)) a ha

end w439130.w078010
