module
public import P.M59331

public section

noncomputable section

namespace w439130.w611278

open Matrix MvPolynomial Complex Filter Topology

variable {g : ℕ}

private lemma w472700 : Summable fun k : ℤ => Real.exp (-|(k : ℝ)|) := by
  have h : Summable fun n : ℕ => Real.exp (-1) ^ n :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by norm_num))
  refine Summable.of_nat_of_neg (h.congr fun n => ?_) (h.congr fun n => ?_) <;>
    rw [← Real.exp_nat_mul] <;> simp

private lemma w685938 :
    Summable fun n : Fin g → ℤ => Real.exp (-∑ j, |(n j : ℝ)|) := by
  classical
  set C := ∑' k : ℤ, Real.exp (-|(k : ℝ)|)
  refine summable_of_sum_le (c := C ^ g) (fun _ => (Real.exp_pos _).le) fun s => ?_
  set u : Finset ℤ := s.biUnion fun n => Finset.univ.image n
  have hs : s ⊆ Fintype.piFinset fun _ : Fin g => u := fun n hn =>
    Fintype.mem_piFinset.2 fun j => Finset.mem_biUnion.2
      ⟨n, hn, Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩⟩
  calc ∑ n ∈ s, Real.exp (-∑ j, |(n j : ℝ)|)
      ≤ ∑ n ∈ Fintype.piFinset fun _ : Fin g => u, Real.exp (-∑ j, |(n j : ℝ)|) :=
        Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => (Real.exp_pos _).le
    _ = ∏ _j : Fin g, ∑ k ∈ u, Real.exp (-|(k : ℝ)|) := by
        rw [Finset.prod_univ_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [← Finset.sum_neg_distrib, Real.exp_sum]
    _ ≤ ∏ _j : Fin g, C :=
        Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
          fun _ _ => w472700.sum_le_tsum u fun _ _ => (Real.exp_pos _).le
    _ = C ^ g := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma w484281 (k : ℤ) {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1 / 4) :
    (k : ℝ) ^ 2 / 2 ≤ ((k : ℝ) + a) ^ 2 - a ^ 2 := by
  rcases le_or_gt 0 k with hk | hk
  · have : (0 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_iff.2 hk
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (by linarith : (k : ℝ) ≤ 0)
      (by linarith : (k : ℝ) + 1 ≤ 0),
      mul_nonneg_of_nonpos_of_nonpos (by linarith : (k : ℝ) ≤ 0) (by linarith : a - 1 / 4 ≤ 0)]

private lemma w267687 (k : ℤ) : |(k : ℝ)| ≤ (k : ℝ) ^ 2 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    nlinarith [sq_abs (k : ℝ), abs_nonneg (k : ℝ)]

private def w310555 (a : Fin g → ℝ) (n : Fin g → ℤ) : ℝ :=
  ∑ j, (((n j : ℝ) + a j) ^ 2 - a j ^ 2)

private def w526579 (a b : Fin g → ℝ) (n : Fin g → ℤ) : ℝ :=
  2 * Real.pi * ∑ j, ((n j : ℝ) + a j) * b j

private def w068506 (a b : Fin g → ℝ) (t : ℝ) (n : Fin g → ℤ) : ℂ :=
  cexp ((-(Real.pi * t * w310555 a n) : ℝ) + (w526579 a b n : ℂ) * I)

private lemma w914695 (a b : Fin g → ℝ) (t : ℝ) (n : Fin g → ℤ) :
    ‖w068506 a b t n‖ = Real.exp (-(Real.pi * t * w310555 a n)) := by
  rw [w068506, Complex.norm_exp]
  simp

private lemma w185018 (a : Fin g → ℝ) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1 / 4)
    (n : Fin g → ℤ) : ∑ j, (n j : ℝ) ^ 2 / 2 ≤ w310555 a n :=
  Finset.sum_le_sum fun j _ => w484281 (n j) (ha j).1 (ha j).2

private lemma w901177 (a : Fin g → ℝ) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1 / 4)
    {n : Fin g → ℤ} (hn : n ≠ 0) : 0 < w310555 a n := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hn
  have hj0 : n j ≠ 0 := by simpa using hj
  have h1 : (1 : ℝ) ≤ (n j : ℝ) ^ 2 := by
    have := w267687 (n j)
    have : (1 : ℝ) ≤ |(n j : ℝ)| := by exact_mod_cast Int.one_le_abs hj0
    linarith
  refine lt_of_lt_of_le ?_ (w185018 a ha n)
  calc (0 : ℝ) < (n j : ℝ) ^ 2 / 2 := by linarith
    _ ≤ ∑ i, (n i : ℝ) ^ 2 / 2 :=
      Finset.single_le_sum (f := fun i => (n i : ℝ) ^ 2 / 2) (fun i _ => by positivity)
        (Finset.mem_univ j)

private lemma w794144 (a b : Fin g → ℝ) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1 / 4) {t : ℝ}
    (ht : 1 ≤ t) (n : Fin g → ℤ) :
    ‖w068506 a b t n‖ ≤ Real.exp (-∑ j, |(n j : ℝ)|) := by
  rw [w914695]
  refine Real.exp_le_exp.2 (neg_le_neg ?_)
  have h1 := w185018 a ha n
  have h2 : ∑ j, |(n j : ℝ)| ≤ ∑ j, (n j : ℝ) ^ 2 :=
    Finset.sum_le_sum fun j _ => w267687 (n j)
  have h3 : ∑ j, (n j : ℝ) ^ 2 / 2 = (∑ j, (n j : ℝ) ^ 2) / 2 := by rw [Finset.sum_div]
  have h0 : 0 ≤ w310555 a n := le_trans (Finset.sum_nonneg fun j _ => by positivity) h1
  have h4 : 2 ≤ Real.pi * t := by nlinarith [Real.pi_gt_three]
  have h5 : 2 * w310555 a n ≤ Real.pi * t * w310555 a n :=
    mul_le_mul_of_nonneg_right h4 h0
  linarith

private lemma w765980 (a b : Fin g → ℝ)
    (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1 / 4) : ∀ᶠ t in atTop, ∑' n, w068506 a b t n ≠ 0 := by
  have hlim : Tendsto (fun t => ∑' n, w068506 a b t n) atTop
      (𝓝 (∑' n : Fin g → ℤ, if n = 0 then cexp ((w526579 a b 0 : ℂ) * I) else 0)) := by
    refine tendsto_tsum_of_dominated_convergence w685938 (fun n => ?_)
      ((eventually_ge_atTop 1).mono fun t ht n => w794144 a b ha ht n)
    by_cases hn : n = 0
    · subst hn
      simp only [ite_true]
      refine tendsto_const_nhds.congr fun t => ?_
      simp [w068506, w310555]
    · simp only [hn, ite_false]
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [w914695]
      have hE := w901177 a ha hn
      exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        ((tendsto_id.const_mul_atTop Real.pi_pos).atTop_mul_const hE))
  rw [tsum_ite_eq] at hlim
  exact hlim.eventually_ne (Complex.exp_ne_zero _)

private def w215823 (v : (Fin g → Fin 2) × (Fin g → Fin 2)) :
    (Fin g → Fin 4) × (Fin g → Fin 4) :=
  (fun j => Fin.castLE (by norm_num) (v.1 j), fun j => Fin.castLE (by norm_num) (v.2 j))

private lemma w472783 {M : ℕ} [NeZero M] (hM : 4 ∣ M) (x : Fin 2) :
    (((Fin.ofNat M (M / 4 * (x : ℕ)) : Fin M) : ℕ) : ℂ) / M = ((x : ℕ) : ℂ) / 4 := by
  obtain ⟨k, rfl⟩ := hM
  have hk : k ≠ 0 := by
    have := NeZero.ne (4 * k)
    omega
  have w157548 : 4 * k / 4 = k := Nat.mul_div_cancel_left k (by norm_num)
  have hlt : k * (x : ℕ) < 4 * k := by
    have : (x : ℕ) < 2 := x.is_lt
    have := Nat.pos_of_ne_zero hk
    nlinarith
  rw [Fin.val_ofNat, w157548, Nat.mod_eq_of_lt hlt]
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  push_cast
  field_simp

private lemma w563837 (v : (Fin g → Fin 2) × (Fin g → Fin 2)) (j : Fin g) :
    0 ≤ ((v.1 j : ℕ) : ℝ) / 4 ∧ ((v.1 j : ℕ) : ℝ) / 4 ≤ 1 / 4 := by
  have h : ((v.1 j : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 (v.1 j).is_lt
  constructor
  · positivity
  · linarith

private lemma w275062 {M : ℕ} [NeZero M] (hM : 4 ∣ M)
    (v : (Fin g → Fin 2) × (Fin g → Fin 2)) (t : ℝ) :
    w667951 M (diagonal fun _ : Fin g => (t : ℂ) * I)
        (w936420 M (w215823 v)) =
      (∑' n, w068506 (fun j => ((v.1 j : ℕ) : ℝ) / 4) (fun j => ((v.2 j : ℕ) : ℝ) / 4) t n) *
        (Real.exp (-(Real.pi * t * ∑ j, (((v.1 j : ℕ) : ℝ) / 4) ^ 2)) : ℂ) := by
  rw [← tsum_mul_right]
  refine tsum_congr fun n => ?_
  rw [w068506, Complex.ofReal_exp, ← Complex.exp_add]
  simp only [w215823, w936420, Fin.val_castLE, w472783 hM, dotProduct,
    mulVec_diagonal, Pi.zero_apply, zero_add, w310555, w526579]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine congrArg cexp (Finset.sum_congr rfl fun j _ => ?_)
  linear_combination ((Real.pi : ℂ) * t * ((n j : ℂ) + ((v.1 j : ℕ) : ℂ) / 4) ^ 2) * I_sq

private lemma w891082 {t : ℝ} (ht : 0 < t) :
    w137641 (diagonal fun _ : Fin g => (t : ℂ) * I) := by
  refine ⟨isSymm_diagonal _, ?_⟩
  rw [diagonal_map (by simp)]
  exact posDef_diagonal_iff.2 fun _ => by simpa using ht

theorem w565999 : w500792 := by
  intro g M _ hM v
  refine ⟨w215823 v, fun j => ⟨?_, ?_⟩, ?_⟩
  · simp [w215823, Nat.mod_eq_of_lt (v.1 j).is_lt]
  · simp [w215823, Nat.mod_eq_of_lt (v.2 j).is_lt]
  · obtain ⟨t, w846707, w713276⟩ := ((eventually_gt_atTop 0).and
      (w765980 _ (fun j => ((v.2 j : ℕ) : ℝ) / 4)
        (w563837 v))).exists
    intro hmem
    rw [w341971, RingHom.mem_ker, w090014, aeval_X] at hmem
    have h0 := congrFun hmem (1, ⟨_, w891082 w846707⟩)
    simp only [one_mul, Pi.zero_apply] at h0
    rw [w275062 hM v t] at h0
    exact mul_ne_zero w713276 (by exact_mod_cast (Real.exp_pos _).ne') h0

end w439130.w611278
