import P.M39105

noncomputable section
namespace w403962.w578840
open w439130 w439130.w845435
open NumberField Polynomial IntermediateField Module WithZero w439130.D

variable {K : Type} [Field K] [NumberField K]

def w154556 (P : (𝓞 K)[X][X]) : ℝ :=
  ∑ i ∈ P.support, ∑ j ∈ (P.coeff i).support, house (((P.coeff i).coeff j : 𝓞 K) : K)

section w021458
variable {R : Type*} [Semiring R] (f : R → ℝ)

private def w681076 (p : R[X]) : ℝ := ∑ j ∈ p.support, f (p.coeff j)

variable {f}

private theorem w957814 (h0 : f 0 = 0) {p : R[X]} {s : Finset ℕ}
    (hs : p.support ⊆ s) :
    w681076 f p = ∑ j ∈ s, f (p.coeff j) :=
  Finset.sum_subset hs fun _ _ hj => by rw [notMem_support_iff.mp hj, h0]

private theorem w270201 (hnn : ∀ a, 0 ≤ f a) (p : R[X]) : 0 ≤ w681076 f p :=
  Finset.sum_nonneg fun _ _ => hnn _

private theorem w041648 (h0 : f 0 = 0) (hnn : ∀ a, 0 ≤ f a) (p : R[X]) (j : ℕ) :
    f (p.coeff j) ≤ w681076 f p := by
  by_cases hj : j ∈ p.support
  · exact Finset.single_le_sum (f := fun i => f (p.coeff i)) (fun i _ => hnn _) hj
  · rw [notMem_support_iff.mp hj, h0]
    exact w270201 hnn p

private theorem w768602 : w681076 f (0 : R[X]) = 0 := by
  simp [w681076]

private theorem w608056 (h0 : f 0 = 0) (n : ℕ) (c : R) : w681076 f (monomial n c) =
    f c := by
  rw [w957814 h0 (support_monomial_subset n c), Finset.sum_singleton,
      coeff_monomial_same]

private theorem w379076 (h0 : f 0 = 0) (w081924 : ∀ a b, f (a + b) ≤ f a + f b) (p q : R[X]) :
    w681076 f (p + q) ≤ w681076 f p + w681076 f q := by
  rw [w957814 h0 (support_add (p := p) (q := q)),
    w957814 h0 (Finset.subset_union_left (s₂ := q.support)),
    w957814 h0 (Finset.subset_union_right (s₁ := p.support)),
        ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => by rw [coeff_add]; exact w081924 _ _

private theorem w117407 (h0 : f 0 = 0) (w081924 : ∀ a b, f (a + b) ≤ f a + f b) {ι : Type*}
    (s : Finset ι) (g : ι → R[X]) : w681076 f (∑ i ∈ s, g i) ≤ ∑ i ∈ s, w681076 f (g i) :=
  Finset.le_sum_of_subadditive (w681076 f) w768602.le (w379076 h0 w081924) s g

private theorem w806114 (h0 : f 0 = 0) (w081924 : ∀ a b, f (a + b) ≤ f a + f b)
    (hmul : ∀ a b, f (a * b) ≤ f a * f b) (p q : R[X]) :
    w681076 f (p * q) ≤ w681076 f p * w681076 f q := by
  calc w681076 f (p * q)
      = w681076 f (∑ i ∈ p.support, ∑ j ∈ q.support,
          monomial (i + j) (p.coeff i * q.coeff j)) := by
        rw [mul_eq_sum_sum]; rfl
    _ ≤ ∑ i ∈ p.support, w681076 f (∑ j ∈ q.support, monomial (i + j) (p.coeff i * q.coeff j)) :=
        w117407 h0 w081924 _ _
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, w681076 f (monomial (i + j) (p.coeff i * q.coeff j)) :=
        Finset.sum_le_sum fun i _ => w117407 h0 w081924 _ _
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, f (p.coeff i) * f (q.coeff j) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          rw [w608056 h0]; exact hmul _ _
    _ = w681076 f p * w681076 f q := by rw [w681076, w681076, Finset.sum_mul_sum]

private theorem w336809 (h0 : f 0 = 0) (w081924 : ∀ a b, f (a + b) ≤ f a + f b) (m : ℕ) (a : R) :
    f (m • a) ≤ m * f a := by
  induction m with
  | zero => simp [h0]
  | succ m ih =>
    rw [succ_nsmul]
    push_cast
    linarith [w081924 (m • a) a]

private theorem w870379 (h0 : f 0 = 0) (w081924 : ∀ a b, f (a + b) ≤ f a + f b)
    (hnn : ∀ a, 0 ≤ f a) (p : R[X]) : w681076 f (derivative p) ≤ p.natDegree * w681076 f p := by
  calc w681076 f (derivative p)
      = w681076 f (∑ n ∈ p.support, C (p.coeff n * n) * X ^ (n - 1)) := by
        rw [derivative_apply]; rfl
    _ ≤ ∑ n ∈ p.support, w681076 f (C (p.coeff n * n) * X ^ (n - 1)) := w117407 h0 w081924 _ _
    _ ≤ ∑ n ∈ p.support, (p.natDegree : ℝ) * f (p.coeff n) := Finset.sum_le_sum fun n hn => by
        rw [C_mul_X_pow_eq_monomial, w608056 h0, ← nsmul_eq_mul']
        exact (w336809 h0 w081924 n _).trans <| mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (le_natDegree_of_mem_supp n hn)) (hnn _)
    _ = p.natDegree * w681076 f p := by rw [w681076, Finset.mul_sum]

end w021458

private def w528307 (a : 𝓞 K) : ℝ := house (a : K)

private theorem w737886 : w528307 (0 : 𝓞 K) = 0 := by
  simp [w528307, house]

private theorem w679389 (a : 𝓞 K) : 0 ≤ w528307 a := house_nonneg _

private theorem w421124 (a b : 𝓞 K) : w528307 (a + b) ≤ w528307 a + w528307 b := by
  simpa [w528307] using house_add_le (a : K) b

private theorem w205912 (a b : 𝓞 K) : w528307 (a * b) ≤ w528307 a * w528307 b := by
  simpa [w528307] using house_mul_le (a : K) b

private def w798049 (p : (𝓞 K)[X]) : ℝ := w681076 w528307 p

private theorem w539395 : w798049 (0 : (𝓞 K)[X]) = 0 := w768602

private theorem w261613 (p : (𝓞 K)[X]) : 0 ≤ w798049 p :=
  w270201 w679389 p

private theorem w894231 (p q : (𝓞 K)[X]) :
    w798049 (p + q) ≤ w798049 p + w798049 q :=
  w379076 w737886 w421124 p q

private theorem w410127 (p q : (𝓞 K)[X]) :
    w798049 (p * q) ≤ w798049 p * w798049 q :=
  w806114 w737886 w421124 w205912 p q

private theorem w352845 (P : (𝓞 K)[X][X]) : w154556 P = w681076 w798049 P := rfl

theorem w179942 (P : (𝓞 K)[X][X]) : 0 ≤ w154556 P :=
  w270201 w261613 P

theorem w312155 (P : (𝓞 K)[X][X]) (i j : ℕ) :
    house (((P.coeff i).coeff j : 𝓞 K) : K) ≤ w154556 P :=
  (w041648 w737886 w679389 (P.coeff i) j).trans
    ((w041648 w539395 w261613 P i).trans_eq (w352845 P).symm)

theorem w030258 (p : (𝓞 K)[X]) :
    w154556 (C p) = ∑ j ∈ p.support, house ((p.coeff j : 𝓞 K) : K) := by
  rw [w352845, ← monomial_zero_left, w608056 w539395]
  rfl

theorem w230402 (P Q : (𝓞 K)[X][X]) : w154556 (P + Q) ≤ w154556 P + w154556 Q :=
  w379076 w539395 w894231 P Q

theorem w477822 (P Q : (𝓞 K)[X][X]) : w154556 (P * Q) ≤ w154556 P * w154556 Q :=
  w806114 w539395 w894231 w410127 P Q

theorem w351759 (P : (𝓞 K)[X][X]) (n : ℕ) : w154556 (P ^ n) ≤ max 1 (w154556 P) ^ n := by
  induction n with
  | zero =>
    have h1 : house (1 : K) = 1 := by simpa using house_pow (1 : K) 0
    rw [pow_zero, pow_zero, w352845, ← C_1, ← monomial_zero_left,
      w608056 w539395, w798049, ← C_1, ← monomial_zero_left,
      w608056 w737886, w528307]
    simp [h1]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (w477822 _ _).trans <| mul_le_mul ih (le_max_right _ _) (w179942 P)
      (pow_nonneg (zero_le_one.trans (le_max_left _ _)) n)

theorem w812224 (P : (𝓞 K)[X][X]) :
    w154556 (derivative P) ≤ P.natDegree * w154556 P :=
  w870379 w539395 w894231 w261613 P

theorem w939470 (P : (𝓞 K)[X][X]) (n : ℕ) (hn : ∀ i, (P.coeff i).natDegree ≤ n) :
    w154556 (P.sum fun i p => monomial i (derivative p)) ≤ n * w154556 P := by
  rw [w352845, w352845, Polynomial.sum_def]
  calc w681076 w798049 (∑ i ∈ P.support, monomial i (derivative (P.coeff i)))
      ≤ ∑ i ∈ P.support, w681076 w798049 (monomial i (derivative (P.coeff i))) :=
        w117407 w539395 w894231 _ _
    _ ≤ ∑ i ∈ P.support, (n : ℝ) * w798049 (P.coeff i) := Finset.sum_le_sum fun i _ => by
        rw [w608056 w539395]
        exact (w870379 w737886 w421124 w679389 _).trans <|
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hn i)) (w261613 _)
    _ = n * w681076 w798049 P := by rw [w681076, Finset.mul_sum]

private theorem w765607 {P : (𝓞 K)[X][X]} {n : ℕ} {Λ : ℝ} (h : v686540 P n Λ)
    (i j : ℕ) :
    house (((P.coeff i).coeff j : 𝓞 K) : K) ≤ Real.exp Λ := by
  have hl := (h.2 i).2 j
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))] at hl
  exact (le_max_right _ _).trans hl

theorem w427196 {P : (𝓞 K)[X][X]} {n : ℕ} {Λ : ℝ} (h : v686540 P n Λ) :
    w154556 P ≤ (n + 1) ^ 2 * Real.exp Λ := by
  rw [w352845, w957814 w539395
      (supp_subset_range (Nat.lt_succ_of_le h.1))]
  calc ∑ i ∈ Finset.range (n + 1), w798049 (P.coeff i)
      ≤ ∑ i ∈ Finset.range (n + 1), ((n + 1) * Real.exp Λ : ℝ) := Finset.sum_le_sum fun i _ => by
        rw [w798049, w957814 w737886
          (supp_subset_range (Nat.lt_succ_of_le (h.2 i).1))]
        calc ∑ j ∈ Finset.range (n + 1), w528307 ((P.coeff i).coeff j)
            ≤ ∑ j ∈ Finset.range (n + 1), Real.exp Λ :=
              Finset.sum_le_sum fun j _ => w765607 h i j
          _ = (n + 1) * Real.exp Λ := by simp
    _ = (n + 1) ^ 2 * Real.exp Λ := by simp; ring

theorem w739372 {P : (𝓞 K)[X][X]} {n : ℕ} {Λ : ℝ} (hΛ : 0 ≤ Λ) (w795580 : P.natDegree ≤ n)
    (w237745 : ∀ i, (P.coeff i).natDegree ≤ n) (h : w154556 P ≤ Real.exp Λ) : v686540 P n Λ := by
  refine ⟨w795580, fun i => ⟨w237745 i, fun j => ?_⟩⟩
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  exact max_le (Real.one_le_exp hΛ) ((w312155 P i j).trans h)

end w403962.w578840
