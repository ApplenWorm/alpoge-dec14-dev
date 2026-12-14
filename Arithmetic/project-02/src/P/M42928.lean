import P.M80082

open scoped BigOperators
namespace w439130.Flat.v033979
open MvPolynomial

namespace w698235

section w021458
variable {σ : Type}

def w681076 (f : MvPolynomial σ ℤ) : ℤ := ∑ a ∈ f.support, |f.coeff a|

theorem w270201 (f : MvPolynomial σ ℤ) : 0 ≤ w681076 f :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem w957814 (f : MvPolynomial σ ℤ) {s : Finset (σ →₀ ℕ)} (hs : f.support ⊆ s) :
    w681076 f = ∑ a ∈ s, |f.coeff a| :=
  Finset.sum_subset hs fun a _ ha => by rw [notMem_support_iff.mp ha, abs_zero]

theorem w507271 (f : MvPolynomial σ ℤ) (a : σ →₀ ℕ) : |f.coeff a| ≤ w681076 f := by
  by_cases h : a ∈ f.support
  · exact Finset.single_le_sum (f := fun a => |f.coeff a|) (fun _ _ => abs_nonneg _) h
  · rw [notMem_support_iff.mp h, abs_zero]
    exact w270201 f

theorem w768602 : w681076 (0 : MvPolynomial σ ℤ) = 0 := by
  simp [w681076]

theorem w379076 (f g : MvPolynomial σ ℤ) : w681076 (f + g) ≤ w681076 f + w681076 g := by
  classical
  rw [w957814 (f + g) support_add, w957814 f Finset.subset_union_left,
    w957814 g Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by rw [MvPolynomial.coeff_add]; exact abs_add_le _ _

theorem w981166 (f : MvPolynomial σ ℤ) : w681076 (-f) = w681076 f := by
  simp [w681076, support_neg]

theorem w923966 (f g : MvPolynomial σ ℤ) : w681076 (f - g) ≤ w681076 f + w681076 g := by
  rw [sub_eq_add_neg, ← w981166 g]
  exact w379076 f (-g)

theorem w668258 (s : σ →₀ ℕ) (c : ℤ) : w681076 (monomial s c) ≤ |c| := by
  classical
  rw [w957814 _ support_monomial_subset, Finset.sum_singleton, coeff_monomial, if_pos rfl]

theorem w118399 : w681076 (1 : MvPolynomial σ ℤ) ≤ 1 := by
  have h := w668258 (0 : σ →₀ ℕ) (1 : ℤ)
  rwa [← C_apply, map_one, abs_one] at h

theorem w117407 {ι : Type} (s : Finset ι) (g : ι → MvPolynomial σ ℤ) :
    w681076 (∑ i ∈ s, g i) ≤ ∑ i ∈ s, w681076 (g i) :=
  Finset.le_sum_of_subadditive w681076 w768602.le w379076 s g

theorem w806114 (f g : MvPolynomial σ ℤ) : w681076 (f * g) ≤ w681076 f * w681076 g := by
  have h : f * g = ∑ x ∈ f.support, ∑ y ∈ g.support, monomial (x + y) (f.coeff x * g.coeff y) := by
    conv_lhs => rw [f.as_sum, g.as_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => monomial_mul
  rw [h, w681076, w681076, Finset.sum_mul]
  refine (w117407 _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [show w681076 g = ∑ y ∈ g.support, |g.coeff y| from rfl, Finset.mul_sum]
  refine (w117407 _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  exact (w668258 _ _).trans (abs_mul _ _).le

theorem w079280 {f g : MvPolynomial σ ℤ} {a b : ℤ} (hf : w681076 f ≤ a) (hg : w681076 g ≤ b) :
    w681076 (f * g) ≤ a * b :=
  (w806114 f g).trans (mul_le_mul hf hg (w270201 g) ((w270201 f).trans hf))

theorem w369676 (f : MvPolynomial σ ℤ) (n : ℕ) : w681076 (f ^ n) ≤ w681076 f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact w118399
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (w806114 _ _).trans (mul_le_mul_of_nonneg_right ih (w270201 f))

theorem w322194 {f : MvPolynomial σ ℤ} {a : ℤ} (hf : w681076 f ≤ a) (n : ℕ) :
    w681076 (f ^ n) ≤ a ^ n :=
  (w369676 f n).trans (pow_le_pow_left₀ (w270201 f) hf n)

theorem w259063 {ι : Type} (s : Finset ι) (g : ι → MvPolynomial σ ℤ) :
    w681076 (∏ i ∈ s, g i) ≤ ∏ i ∈ s, w681076 (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact w118399
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact w079280 le_rfl ih

theorem w576732 {f g : MvPolynomial σ ℤ} {a b : ℕ} (hf : f.totalDegree ≤ a) (hg : g.totalDegree ≤ b) :
    (f * g).totalDegree ≤ a + b :=
  (totalDegree_mul f g).trans (add_le_add hf hg)

theorem w817740 {f : MvPolynomial σ ℤ} {a : ℕ} (hf : f.totalDegree ≤ a) (n : ℕ) :
    (f ^ n).totalDegree ≤ n * a :=
  (totalDegree_pow f n).trans (Nat.mul_le_mul_left n hf)

theorem w643438 {n k : ℕ} (h : 2 * n ≤ k) : (3 : ℤ) ^ n ≤ 2 ^ k := by
  have h1 : (3 : ℤ) ^ n ≤ 4 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h2 : (4 : ℤ) ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
  have h3 : (2 : ℤ) ^ (2 * n) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) h
  linarith

theorem w607322 {n k : ℕ} (h : 2 * n + 2 ≤ k) : (3 : ℤ) ^ n + 1 ≤ 2 ^ k := by
  have h1 := w643438 (n := n + 1) (k := k) (by omega)
  have h2 : (3 : ℤ) ^ (n + 1) = 3 ^ n * 3 := pow_succ 3 n
  have h3 : (1 : ℤ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
  linarith

end w021458

section w673210
variable {r : ℕ}

theorem w051019 (l : w667447 r) : (X l : MvPolynomial (w667447 r) ℤ).totalDegree ≤ 1 ∧
    w681076 (X l : MvPolynomial (w667447 r) ℤ) ≤ 1 ∧
    (X l : MvPolynomial (w667447 r) ℤ).IsWeightedHomogeneous (v668546 r) (v668546 r l) := by
  refine ⟨(totalDegree_X l).le, ?_, isWeightedHomogeneous_X (R := ℤ) (v668546 r) l⟩
  have h := w668258 (Finsupp.single l 1) (1 : ℤ)
  rw [abs_one] at h
  exact h

private theorem w882208 {α : Type} (Q : α → Prop) {a b c : α} (ha : Q a) (hb : Q b) (hc : Q c) (j : Fin 3) :
    Q (![a, b, c] j) := by
  fin_cases j
  exacts [ha, hb, hc]

theorem w950268 (f : v943885 r) : f.v206528.totalDegree ≤ 1 ∧ w681076 f.v206528 ≤ 2 ∧
    f.v206528.IsWeightedHomogeneous (v668546 r) 1 := by
  obtain ⟨a1, a2, a3⟩ := w051019 (r := r) (.inl 0)
  obtain ⟨w747348, w583709, w462446⟩ := w051019 (r := r) (.inl 1)
  have w603827 : (X (.inl 0) : MvPolynomial (w667447 r) ℤ).IsWeightedHomogeneous (v668546 r) 1 := a3
  have w658652 : (X (.inl 1) : MvPolynomial (w667447 r) ℤ).IsWeightedHomogeneous (v668546 r) 1 := w462446
  exact w882208 (fun g => g.totalDegree ≤ 1 ∧ w681076 g ≤ 2 ∧ g.IsWeightedHomogeneous (v668546 r) 1)
    ⟨a1, by linarith, w603827⟩ ⟨w747348, by linarith, w658652⟩
    ⟨(totalDegree_add _ _).trans (max_le a1 w747348), (w379076 _ _).trans (by linarith), w603827.add w658652⟩ f.v761929

theorem w849338 (f : v943885 r) : f.snd.totalDegree ≤ 1 ∧ w681076 f.snd ≤ 1 ∧
    f.snd.IsWeightedHomogeneous (v668546 r) 1 := by
  obtain ⟨a1, a2, a3⟩ := w051019 (r := r) (.inl 0)
  obtain ⟨w747348, w583709, w462446⟩ := w051019 (r := r) (.inl 1)
  have w603827 : (X (.inl 0) : MvPolynomial (w667447 r) ℤ).IsWeightedHomogeneous (v668546 r) 1 := a3
  have w658652 : (X (.inl 1) : MvPolynomial (w667447 r) ℤ).IsWeightedHomogeneous (v668546 r) 1 := w462446
  exact w882208 (fun g => g.totalDegree ≤ 1 ∧ w681076 g ≤ 1 ∧ g.IsWeightedHomogeneous (v668546 r) 1)
    ⟨w747348, w583709, w658652⟩ ⟨a1, a2, w603827⟩ ⟨a1, a2, w603827⟩ f.v761929

theorem w581105 (f : v943885 r) (i : Fin 5) : (f.w185648 i).totalDegree ≤ 1 ∧ w681076 (f.w185648 i) ≤ 1 ∧
    (f.w185648 i).IsWeightedHomogeneous (v668546 r) (f.v668546 i) :=
  w051019 (.inr (f, i))

theorem w084798 (f : v943885 r) : f.v668546 3 = 7 := by
  cases f <;> rfl

theorem w332122 (f : v943885 r) : f.v668546 4 = 7 := by
  cases f <;> rfl

theorem w350289 (f : v943885 r) : f.v791575.totalDegree ≤ 1 ∧ w681076 f.v791575 ≤ 1 ∧
    f.v791575.IsWeightedHomogeneous (v668546 r) (if f.shift then 7 else 0) := by
  unfold v943885.v791575
  split_ifs
  · have h := w581105 f 3
    rw [w084798] at h
    exact h
  · exact ⟨by simp, w118399, isWeightedHomogeneous_one ℤ _⟩

theorem w203481 (f : v943885 r) : f.top.totalDegree ≤ 2 ∧ w681076 f.top ≤ 3 ∧
    f.top.IsWeightedHomogeneous (v668546 r) (if f.shift then 8 else 1) := by
  obtain ⟨a1, a2, a3⟩ := w950268 f
  obtain ⟨w747348, w583709, w462446⟩ := w849338 f
  unfold v943885.top
  split_ifs
  · obtain ⟨c1, c2, w915672⟩ := w581105 f 3
    obtain ⟨d1, d2, d3⟩ := w581105 f 4
    rw [w084798] at w915672
    rw [w332122] at d3
    refine ⟨(totalDegree_sub _ _).trans (max_le ?_ ?_), ?_, (w915672.mul a3).sub (d3.mul w462446)⟩
    · exact w576732 c1 a1
    · exact w576732 d1 w747348
    · have h1 := w079280 c2 a2
      have h2 := w079280 d2 w583709
      exact (w923966 _ _).trans (by linarith)
  · exact ⟨a1.trans (by norm_num), a2.trans (by norm_num), a3⟩

theorem w840988 (f : v943885 r) (s : Fin 6) : (f.v489398 s).totalDegree ≤ 2 ∧ w681076 (f.v489398 s) ≤ 3 ∧
    (f.v489398 s).IsWeightedHomogeneous (v668546 r) (f.w393435 s) := by
  have w788783 : ∀ {g : MvPolynomial (w667447 r) ℤ} {m a : ℕ} {b : ℤ}, a ≤ 2 → b ≤ 3 →
      g.totalDegree ≤ a ∧ w681076 g ≤ b ∧ g.IsWeightedHomogeneous (v668546 r) m →
      g.totalDegree ≤ 2 ∧ w681076 g ≤ 3 ∧ g.IsWeightedHomogeneous (v668546 r) m :=
    fun ha hb h => ⟨h.1.trans ha, h.2.1.trans hb, h.2.2⟩
  fin_cases s
  exacts [w788783 (by norm_num) (by norm_num) (w950268 f), w788783 (by norm_num) (by norm_num) (w849338 f),
    w788783 (by norm_num) (by norm_num) (w203481 f), w788783 (by norm_num) (by norm_num) (w581105 f 0),
    w788783 (by norm_num) (by norm_num) (w581105 f 1), w788783 (by norm_num) (by norm_num) (w581105 f 2)]

theorem w523865 (f : v943885 r) : 1 ≤ f.e ∧ f.e ≤ (r + 1) ^ 3 := by
  have hM : (r + 1) ^ 3 = r ^ 3 + 3 * r ^ 2 + 3 * r + 1 := by ring
  rcases f with ⟨_, _, e', _⟩ | _
  · have := e'.isLt
    show 1 ≤ (e' : ℕ) + 1 ∧ (e' : ℕ) + 1 ≤ (r + 1) ^ 3
    rw [hM]
    omega
  · show 1 ≤ 1 ∧ 1 ≤ (r + 1) ^ 3
    rw [hM]
    omega

theorem w063956 (f : v943885 r) : f.k ≤ (r + 1) ^ 3 := by
  have hM : (r + 1) ^ 3 = r ^ 3 + 3 * r ^ 2 + 3 * r + 1 := by ring
  rcases f with ⟨_, _, _, k'⟩ | _
  · have := k'.isLt
    show (k' : ℕ) ≤ (r + 1) ^ 3
    rw [hM]
    omega
  · show r ≤ (r + 1) ^ 3
    rw [hM]
    omega

theorem w492913 (f : v943885 r) (i : Fin 5) : 0 < f.v668546 i ∧ f.v668546 i ≤ 41 * (r + 1) ^ 3 := by
  have he := w523865 f
  have hk := w063956 f
  have hM : (r + 1) ^ 3 = r ^ 3 + 3 * r ^ 2 + 3 * r + 1 := by ring
  rcases f with x | x <;> fin_cases i <;> simp [v943885.v668546] at he hk ⊢ <;> omega

theorem w488636 (f : v943885 r) (s : Fin 6) : f.w393435 s ≤ 41 * (r + 1) ^ 3 := by
  have h0 := w492913 f 0
  have h1 := w492913 f 1
  have h2 := w492913 f 2
  have hM : 1 ≤ (r + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos r)
  fin_cases s <;> simp [v943885.w393435] <;> (try split_ifs) <;> omega

theorem w371038 (f : v943885 r) :
    f.k * f.v668546 0 + f.e * (f.v668546 1 + ((if f.shift then 7 else 0) + 1)) =
      f.e * (f.v668546 2 + if f.shift then 8 else 1) := by
  rcases f with ⟨_, sh, _, _⟩ | _
  · cases sh <;> simp [v943885.v668546, v943885.e, v943885.k, v943885.shift] <;> ring
  · simp [v943885.v668546, v943885.e, v943885.k, v943885.shift]

theorem w817702 (f : v943885 r) : f.lead.IsWeightedHomogeneous (v668546 r) f.w014387 := by
  obtain ⟨_, _, w991243⟩ := w350289 f
  obtain ⟨_, _, w074350⟩ := w581105 f 2
  obtain ⟨_, _, w823203⟩ := w203481 f
  have h := ((w991243.pow 2).mul (w074350.pow f.e)).mul (w823203.pow (f.e - 1))
  have hfw : f.w393435 2 = if f.shift then 8 else 1 := rfl
  have hw : 2 • (if f.shift then 7 else 0) + f.e • f.v668546 2 + (f.e - 1) • (if f.shift then 8 else 1) =
      f.w014387 := by
    unfold v943885.w014387
    rw [hfw]
    simp only [smul_eq_mul]
    split_ifs <;> ring
  rw [hw] at h
  exact h

end w673210

end w698235

end w439130.Flat.v033979
