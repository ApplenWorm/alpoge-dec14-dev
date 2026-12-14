import P.M78830
section

noncomputable section
namespace w403962.w560503.w403862
open w439130
open _root_.NumberField w439130 MvPolynomial

variable {F : Type} [Field F] [NumberField F]

theorem w315641 (x : 𝓞 F) : 0 ≤ house (x : F) := by
  unfold house
  exact norm_nonneg _

theorem w782200 : house ((0 : 𝓞 F) : F) = 0 := by
  rw [show ((0 : 𝓞 F) : F) = 0 from map_zero (algebraMap (𝓞 F) F)]
  unfold house
  simp

theorem w537019 : house ((1 : 𝓞 F) : F) ≤ 1 := by
  rw [show ((1 : 𝓞 F) : F) = 1 from map_one (algebraMap (𝓞 F) F)]
  unfold house
  rw [map_one]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i => ?_)
  simp

theorem w643845 (x y : 𝓞 F) : house ((x + y : 𝓞 F) : F) ≤ house (x : F) + house (y :
    F) := by
  rw [show ((x + y : 𝓞 F) : F) = (x : F) + (y : F) from map_add (algebraMap (𝓞 F) F) x y]
  unfold house
  rw [map_add]
  exact norm_add_le _ _

theorem w882271 (x y : 𝓞 F) : house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y :
    F) := by
  rw [show ((x * y : 𝓞 F) : F) = (x : F) * (y : F) from map_mul (algebraMap (𝓞 F) F) x y]
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _

theorem w351187 (x : 𝓞 F) : house ((-x : 𝓞 F) : F) = house (x : F) := by
  rw [show ((-x : 𝓞 F) : F) = -(x : F) from map_neg (algebraMap (𝓞 F) F) x]
  unfold house
  rw [map_neg, norm_neg]

theorem w443945 (M : ℤ) : house (((M : 𝓞 F) : F)) ≤ |(M : ℝ)| := by
  rw [show (((M : 𝓞 F)) : F) = (M : F) from map_intCast (algebraMap (𝓞 F) F) M]
  unfold house
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun φ => ?_
  simp [NumberField.canonicalEmbedding.apply_at]

theorem w656941 (n : ℕ) : house (((n : 𝓞 F) : F)) ≤ n := by
  have h := w443945 (F := F) (n : ℤ)
  rw [Int.cast_natCast] at h
  simpa using h

section Poly
variable {σ : Type}

def w366717 (p : MvPolynomial σ (𝓞 F)) : ℝ :=
  ∑ m ∈ p.support, house ((p.coeff m : 𝓞 F) : F)

theorem w018911 (p : MvPolynomial σ (𝓞 F)) : 0 ≤ w366717 p :=
  Finset.sum_nonneg fun _ _ => w315641 _

theorem w607065 (p : MvPolynomial σ (𝓞 F)) {s : Finset (σ →₀ ℕ)} (hs : p.support ⊆
    s) :
    w366717 p = ∑ m ∈ s, house ((p.coeff m : 𝓞 F) : F) := by
  unfold w366717
  refine Finset.sum_subset hs (fun m _ hm => ?_)
  rw [MvPolynomial.mem_support_iff, not_not] at hm
  rw [hm, w782200]

theorem w526282 (p : MvPolynomial σ (𝓞 F)) (m : σ →₀ ℕ) :
    house ((p.coeff m : 𝓞 F) : F) ≤ w366717 p := by
  by_cases hm : m ∈ p.support
  · exact Finset.single_le_sum (f := fun m => house ((p.coeff m : 𝓞 F) : F))
      (fun _ _ => w315641 _) hm
  · rw [MvPolynomial.mem_support_iff, not_not] at hm
    rw [hm, w782200]
    exact w018911 p

theorem w786433 : w366717 (0 : MvPolynomial σ (𝓞 F)) = 0 := by
  simp [w366717]

theorem w911718 (m : σ →₀ ℕ) (c : 𝓞 F) : w366717 (MvPolynomial.monomial m
    c) = house (c : F) := by
  classical
  rw [w607065 _ MvPolynomial.support_monomial_subset, Finset.sum_singleton,
    MvPolynomial.coeff_monomial, if_pos rfl]

theorem w881142 (c : 𝓞 F) : w366717 (C c : MvPolynomial σ (𝓞 F)) = house (c : F) := by
  rw [MvPolynomial.C_apply, w911718]

theorem w558145 : w366717 (1 : MvPolynomial σ (𝓞 F)) ≤ 1 := by
  rw [← MvPolynomial.C_1, w881142]
  exact w537019

theorem w969787 (v : σ) : w366717 (X v : MvPolynomial σ (𝓞 F)) ≤ 1 := by
  rw [MvPolynomial.X, w911718]
  exact w537019

theorem w004567 (p q : MvPolynomial σ (𝓞 F)) : w366717 (p +
    q) ≤ w366717 p + w366717 q := by
  classical
  rw [w607065 (p + q) MvPolynomial.support_add,
    w607065 p Finset.subset_union_left, w607065 q
        Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by rw [MvPolynomial.coeff_add]; exact w643845 _ _

theorem w190183 (p : MvPolynomial σ (𝓞 F)) : w366717 (-p) = w366717 p := by
  unfold w366717
  rw [MvPolynomial.support_neg]
  exact Finset.sum_congr rfl fun m _ => by rw [MvPolynomial.coeff_neg, w351187]

theorem w590776 (p q : MvPolynomial σ (𝓞 F)) : w366717 (p -
    q) ≤ w366717 p + w366717 q := by
  rw [sub_eq_add_neg, ← w190183 q]
  exact w004567 _ _

theorem w580061 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ (𝓞 F)) :
    w366717 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w366717 (f i) :=
  Finset.le_sum_of_subadditive w366717 w786433.le w004567 s f

theorem w320811 (p q : MvPolynomial σ (𝓞 F)) : w366717 (p *
    q) ≤ w366717 p * w366717 q := by
  have e : p * q = ∑ a ∈ p.support, ∑ b ∈ q.support,
      MvPolynomial.monomial (a + b) (p.coeff a * q.coeff b) := by
    conv_lhs => rw [p.as_sum, q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [MvPolynomial.monomial_mul]
  rw [e]
  calc w366717 (∑ a ∈ p.support, ∑ b ∈ q.support, MvPolynomial.monomial (a + b) (p.coeff a *
         q.coeff b))
      ≤ ∑ a ∈ p.support, w366717 (∑ b ∈ q.support, MvPolynomial.monomial (a + b) (p.coeff a *
          q.coeff b)) :=
        w580061 _ _
    _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support, house ((p.coeff a : 𝓞 F) : F) * house ((q.coeff b : 𝓞 F)
        : F) := by
        refine Finset.sum_le_sum fun a _ => (w580061 _ _).trans (Finset.sum_le_sum fun
            b _ => ?_)
        rw [w911718]
        exact w882271 _ _
    _ = w366717 p * w366717 q := by
        unfold w366717
        rw [Finset.sum_mul_sum]

theorem w587745 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ (𝓞 F)) :
    w366717 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, w366717 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w558145
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (w320811 _ _).trans (mul_le_mul_of_nonneg_left ih (w018911 _))

theorem w518062 (p : MvPolynomial σ (𝓞 F)) (n : ℕ) : w366717 (p ^
    n) ≤ w366717 p ^ n := by
  induction n with
  | zero => simpa using w558145
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (w320811 _ _).trans (mul_le_mul_of_nonneg_right ih (w018911 _))

theorem w042231 (u : ℤˣ) (p : MvPolynomial σ (𝓞 F)) : w366717 (u •
    p) ≤ w366717 p := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact le_of_eq (by rw [one_smul])
  · exact le_of_eq (by rw [Units.neg_smul, one_smul, w190183])

theorem w680082 {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial σ (𝓞 F))) {B : ℝ} (hB : ∀ i j, w366717 (M i j) ≤ B) :
    w366717 M.det ≤ (Fintype.card n).factorial * B ^ Fintype.card n := by
  rw [Matrix.det_apply]
  calc w366717 (∑ σ : Equiv.Perm n, Equiv.Perm.sign σ • ∏ i, M (σ i) i)
      ≤ ∑ σ : Equiv.Perm n, w366717 (Equiv.Perm.sign σ • ∏ i, M (σ i) i) := w580061 _ _
    _ ≤ ∑ _σ : Equiv.Perm n, B ^ Fintype.card n := by
        refine Finset.sum_le_sum fun σ _ => (w042231 _ _).trans ?_
        refine (w587745 _ _).trans ?_
        rw [← Finset.card_univ, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun i _ => w018911 _) (fun i _ => hB _ _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

end Poly

theorem w344355 {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n (𝓞 F)) {B : ℝ}
    (hB : ∀ i j, house ((A i j : 𝓞 F) : F) ≤ B) :
    house ((A.det : 𝓞 F) : F) ≤ (Fintype.card n).factorial * B ^ Fintype.card n := by
  have h := w680082 (σ := Empty) ((MvPolynomial.C : 𝓞 F →+* MvPolynomial Empty (𝓞
      F)).mapMatrix A)
    (B := B) (fun i j => by
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, w881142]; exact hB i j)
  rwa [← RingHom.map_det, w881142] at h

theorem w779849 (x : 𝓞 F) : 0 ≤ v896959.w168457 x := Real.log_nonneg (le_max_left _ _)

theorem w794993 (x : 𝓞 F) : max 1 (house (x : F)) = Real.exp (v896959.w168457 x) :=
  (Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))).symm

theorem w763970 (x : 𝓞 F) : house (x : F) ≤ Real.exp (v896959.w168457 x) :=
  (w794993 x) ▸ le_max_right _ _

theorem w212577 (x : 𝓞 F) {L : ℝ} (hL : 0 ≤ L) (h : house (x : F) ≤ Real.exp
    L) : v896959.w168457 x ≤ L := by
  unfold v896959.w168457
  rw [← Real.log_exp L]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
    (max_le (Real.one_le_exp hL) h)

theorem w214858 : v896959.w168457 (0 : 𝓞 F) = 0 := by
  unfold v896959.w168457
  rw [w782200, max_eq_left zero_le_one, Real.log_one]

theorem w137327 (x y : 𝓞 F) : v896959.w168457 (x * y) ≤ v896959.w168457 x + v896959.w168457 y := by
  refine w212577 _ (add_nonneg (w779849 x) (w779849 y)) ?_
  rw [Real.exp_add]
  exact (w882271 x y).trans (mul_le_mul (w763970 x) (w763970 y)
    (w315641 y) (Real.exp_pos _).le)

theorem w200685 (x : 𝓞 F) (n : ℕ) : v896959.w168457 (x ^ n) ≤ n * v896959.w168457 x := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact w212577 _ le_rfl (by rw [Real.exp_zero]; exact w537019)
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (w137327 _ _).trans (by linarith)

theorem w755273 {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) : v896959.w168457 (∏ i ∈ s, f
    i) ≤ ∑ i ∈ s, v896959.w168457 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact w212577 _ le_rfl (by rw [Real.exp_zero]; exact w537019)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (w137327 _ _).trans (by linarith)

theorem w796135 (M : ℤ) : 0 ≤ w439130.v023688 M := Real.log_nonneg (le_max_left _ _)

theorem w266271 (M : ℤ) : max 1 |(M : ℝ)| = Real.exp (w439130.v023688 M) :=
  (Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))).symm

theorem w900382 (M : ℤ) : Real.log |(M : ℝ)| ≤ w439130.v023688 M := by
  rcases eq_or_ne M 0 with rfl | hM
  · simpa using w796135 0
  · exact Real.log_le_log (abs_pos.2 (by exact_mod_cast hM)) (le_max_right _ _)

theorem w291279 (M M' : ℤ) : w439130.v023688 (M * M') ≤ w439130.v023688 M + w439130.v023688 M' := by
  unfold w439130.v023688
  rw [← Real.log_mul (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'
    (lt_of_lt_of_le one_pos (le_max_left _ _)).ne']
  refine Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _)
      (le_trans zero_le_one (le_max_left _ _))

theorem w729829 {ι : Type} (s : Finset ι) (f : ι → ℤ) : w439130.v023688 (∏ i ∈ s, f
    i) ≤ ∑ i ∈ s, w439130.v023688 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w439130.v023688]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (w291279 _ _).trans (by linarith)

theorem w958100 (M : ℤ) : house (((M : 𝓞 F) : F)) ≤ Real.exp (w439130.v023688 M) :=
  (w443945 M).trans ((le_max_right _ _).trans (w266271 M).le)

end w403962.w560503.w403862
