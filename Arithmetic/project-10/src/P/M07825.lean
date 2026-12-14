module
public import P.M20894

@[expose] public section

noncomputable section
namespace w439130.w966260.Loc
open MvPolynomial w439130.w966260.Core

variable {γ ι : Type}

def w453375 (m : γ ⊕ ι →₀ ℕ) : ι →₀ ℕ :=
  Finsupp.comapDomain Sum.inr m (Set.injOn_of_injective Sum.inr_injective)

def w288834 [Fintype γ] (c : γ → ℤ) (m : γ ⊕ ι →₀ ℕ) : ℤ := ∏ g, c g ^ m (Sum.inl g)

def w661807 {σ : Type} (F : MvPolynomial σ ℤ) : ℕ := ∑ m ∈ F.support, (F.coeff m).natAbs

def w247484 {σ : Type} (F : MvPolynomial σ ℤ) (Q : ℕ) : ℕ := 2 * Q * (w661807 F + 1)

def w462363 (γ : Type) [Fintype γ] {σ : Type} (F : MvPolynomial σ ℤ) (Q : ℕ) : ℕ :=
  2 * Q * F.totalDegree * Fintype.card γ + 1

@[simp] theorem w349322 (m : γ ⊕ ι →₀ ℕ) (i : ι) : w453375 m i = m (Sum.inr i) := rfl

theorem w878704 (m m' : γ ⊕ ι →₀ ℕ) : w453375 (m + m') = w453375 m + w453375 m' := by
  ext i; simp

theorem w981624 [Fintype γ] (c : γ → ℤ) (m : γ ⊕ ι →₀ ℕ) (r : ℤ) :
    w294026 c (X : ι → MvPolynomial ι ℤ) (monomial m r) = monomial (w453375 m) (r * w288834 c m) := by
  classical
  induction m using Finsupp.induction generalizing r with
  | zero =>
    have h0 : w453375 (0 : γ ⊕ ι →₀ ℕ) = 0 := by ext i; simp
    simp [w294026, w288834, h0]
  | single_add a b f _ _ ih =>
    rw [show monomial (Finsupp.single a b + f) r = X a ^ b * monomial f r by
      rw [X_pow_eq_monomial, monomial_mul, one_mul], map_mul, ih, map_pow, w878704]
    have hw : w288834 c (Finsupp.single a b + f) = w288834 c (Finsupp.single a b) * w288834 c f := by
      simp only [w288834, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
    rw [hw]
    rcases a with g | i
    · have h1 : w453375 (Finsupp.single (Sum.inl g : γ ⊕ ι) b) = 0 := by ext i; simp
      have h2 : w288834 c (Finsupp.single (Sum.inl g : γ ⊕ ι) b) = c      g ^ b := by
        simp only [w288834, Finsupp.single_apply, Sum.inl.injEq]
        rw [Finset.prod_eq_single g (fun g' _ h => by simp [Ne.symm h]) (by simp)]
        simp
      rw [h1, h2, zero_add]
      simp only [w294026, coe_eval₂Hom, eval₂_X, Sum.elim_inl]
      rw [show ((c g : MvPolynomial ι ℤ)) ^ b = C (c g ^ b) by simp, C_mul_monomial]
      congr 1; ring
    · have h1 : w453375 (Finsupp.single (Sum.inr i : γ ⊕ ι) b) = Finsupp.single i b := by
        ext j; simp [Finsupp.single_apply]
      have h2 : w288834 c (Finsupp.single (Sum.inr i : γ ⊕ ι) b) = 1 := by
        simp [w288834, Finsupp.single_apply]
      rw [h1, h2]
      simp only [w294026, coe_eval₂Hom, eval₂_X, Sum.elim_inr]
      rw [X_pow_eq_monomial, monomial_mul]
      congr 1; ring

theorem w689741 [Fintype γ] (c : γ → ℤ) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    w294026 c (X : ι → MvPolynomial ι ℤ) F =
      ∑ m ∈ F.support, monomial (w453375 m) (F.coeff m * w288834 c m) := by
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun m _ => w981624 c m _

theorem w273291 (m : γ ⊕ ι →₀ ℕ) : ((w453375 m).sum fun _ e => e) ≤ m.sum fun _ e => e := by
  classical
  change ∑ i ∈ m.support.preimage Sum.inr (Set.injOn_of_injective Sum.inr_injective), m (Sum.inr i) ≤
    ∑ x ∈ m.support, m x
  rw [Finset.sum_preimage']
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

theorem w414804 {σ : Type} (m : σ →₀ ℕ) (v : σ) : m v ≤ m.sum fun _ e => e := by
  by_cases h : m v = 0
  · rw [h]; exact Nat.zero_le _
  · exact Finset.single_le_sum (f := fun v => m v) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.2 h)

theorem w462489 [Fintype γ] (c : γ → ℤ) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    (w294026 c (X : ι → MvPolynomial ι ℤ) F).totalDegree ≤ F.totalDegree := by
  rw [w689741]
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun m hm => ?_)
  exact (totalDegree_monomial_le _ _).trans ((w273291 m).trans (le_totalDegree hm))

theorem w307615 [Fintype γ] (c : γ → ℤ) {F : MvPolynomial (γ ⊕ ι) ℤ} {m : γ ⊕ ι →₀ ℕ}
    (hm : m ∈ F.support) :
    |(w288834 c m : ℝ)| ≤ ∏ g, max 1 |(c g : ℝ)| ^ F.totalDegree := by
  rw [w288834, Int.cast_prod, Finset.abs_prod]
  gcongr with g
  rw [Int.cast_pow, abs_pow]
  calc |(c g : ℝ)| ^ m (Sum.inl g) ≤ max 1 |(c g : ℝ)| ^ m (Sum.inl g) :=
        pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _
    _ ≤ max 1 |(c g : ℝ)| ^ F.totalDegree :=
        pow_le_pow_right₀ (le_max_left _ _) ((w414804 m _).trans (le_totalDegree hm))

theorem w009250 [Fintype γ] (c : γ → ℤ) (F : MvPolynomial (γ ⊕ ι) ℤ) (a : ι →₀ ℕ) :
    |((w294026 c (X : ι → MvPolynomial ι ℤ) F).coeff a : ℝ)| ≤
      (w661807 F : ℝ) * ∏ g, max 1 |(c g : ℝ)| ^ F.totalDegree := by
  classical
  rw [w689741, coeff_sum, Int.cast_sum, w661807, Nat.cast_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [coeff_monomial]
  split_ifs
  · rw [Int.cast_mul, abs_mul, Nat.cast_natAbs, Int.cast_abs]
    exact mul_le_mul_of_nonneg_left (w307615 c hm) (abs_nonneg _)
  · simp only [Int.cast_zero, abs_zero]
    positivity

theorem w409784 [Fintype γ] (c : γ → ℤ) (F : MvPolynomial (γ ⊕ ι) ℤ) (a : ι →₀ ℕ) :
    v023688 ((w294026 c (X : ι → MvPolynomial ι ℤ) F).coeff a) ≤
      (w661807 F : ℝ) + F.totalDegree * ∑ g, v023688 (c g) := by
  set P := ∏ g, max 1 |(c g : ℝ)| ^ F.totalDegree with hP
  have hP1 : 1 ≤ P := Finset.prod_induction _ (fun t : ℝ => 1 ≤ t)
    (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun g _ => one_le_pow₀ (le_max_left _ _)
  have hL : (0 : ℝ) ≤ w661807 F := Nat.cast_nonneg _
  have hmax : max 1 |((w294026 c (X : ι → MvPolynomial ι ℤ) F).coeff a : ℝ)| ≤ (w661807 F + 1) * P := by
    refine max_le (by nlinarith) ((w009250 c F a).trans ?_)
    nlinarith
  have hpos : (0 : ℝ) < w661807 F + 1 := by linarith
  calc v023688 ((w294026 c (X : ι → MvPolynomial ι ℤ) F).coeff a)
      ≤ Real.log ((w661807 F + 1) * P) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
    _ = Real.log (w661807 F + 1) + F.totalDegree * ∑ g, v023688 (c g) := by
        rw [Real.log_mul hpos.ne' (by linarith), hP, Real.log_prod (fun g _ =>
          (pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _).ne'), Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Real.log_pow, v023688]
    _ ≤ (w661807 F : ℝ) + F.totalDegree * ∑ g, v023688 (c g) := by
        have := Real.log_le_sub_one_of_pos hpos
        linarith

private theorem w796135 (z : ℤ) : 0 ≤ v023688 z := Real.log_nonneg (le_max_left _ _)

theorem w070260 [Fintype γ] (F : MvPolynomial (γ ⊕ ι) ℤ) (Q : ℕ) (J : ℝ) (c : γ → ℤ)
    (w513829 : (w247484 F Q : ℝ) ≤ J) (hc : ∀ g, (w462363 γ F Q : ℝ) * v023688 (c g) ≤ J) :
    v665907 F.totalDegree Q J (w294026 c MvPolynomial.X F) := by
  refine ⟨w462489 c F, fun a => ?_⟩
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ F.totalDegree := Nat.cast_nonneg _
  have hS : (0 : ℝ) ≤ ∑ g, v023688 (c g) := Finset.sum_nonneg fun g _ => w796135 _
  have hstart : 2 * Q * ((w661807 F : ℝ) + 1) ≤ J := by
    simpa [w247484] using w513829
  have w484628 : 2 * Q * F.totalDegree * ∑ g, v023688 (c g) ≤ J := by
    rcases Nat.eq_zero_or_pos (Fintype.card γ) with hn | hn
    · rw [Fintype.card_eq_zero_iff] at hn
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
      nlinarith
    · have hn' : (0 : ℝ) < Fintype.card γ := Nat.cast_pos.2 hn
      have hsum : ∑ g, (2 * Q * F.totalDegree * Fintype.card γ : ℝ) * v023688 (c g) ≤ ∑ _g : γ, J := by
        refine Finset.sum_le_sum fun g _ => ?_
        have h1 := hc g
        simp only [w462363, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h1
        nlinarith [w796135 (c g)]
      rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
      nlinarith
  have h := w409784 c F a
  calc (Q : ℝ) * v023688 ((w294026 c MvPolynomial.X F).coeff a)
      ≤ Q * ((w661807 F : ℝ) + F.totalDegree * ∑ g, v023688 (c g)) :=
        mul_le_mul_of_nonneg_left h hQ
    _ ≤ J := by nlinarith

end w439130.w966260.Loc

theorem w439130.w966260.Loc.w581963 : w439130.w966260.Loc.w632584 := fun γ _ _ F =>
  ⟨F.totalDegree, fun Q => ⟨w439130.w966260.Loc.w247484 F Q, w439130.w966260.Loc.w462363 γ F Q,
    fun J c w513829 hc => w439130.w966260.Loc.w070260 F Q J c w513829 hc⟩⟩
