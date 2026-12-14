import P.M16617

noncomputable section

namespace w439130.w705092.v746865

open NumberField Height Module Polynomial

theorem w885791 (m : ℤ) :
    w570589 m = ((∏ p ∈ m.natAbs.primeFactors, p : ℕ) : ℝ) := by
  simp [w570589]

theorem w227323 (n : ℕ) : 0 < ∏ p ∈ n.primeFactors, p :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

theorem w504544 (m : ℤ) : 1 ≤ w570589 m := by
  rw [w885791]
  exact_mod_cast w227323 m.natAbs

theorem w033069 (m : ℤ) (hm : m ≠ 0) : w570589 m ≤ |(m : ℝ)| := by
  rw [w885791]
  have h : ∏ p ∈ m.natAbs.primeFactors, p ≤ m.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hm) (Nat.prod_primeFactors_dvd _)
  have h2 : ((m.natAbs : ℕ) : ℝ) = |(m : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [← h2]
  exact_mod_cast h

theorem w378452 (m m' : ℤ) : w570589 (m * m') ≤ w570589 m * w570589 m' := by
  by_cases h : m = 0 ∨ m' = 0
  · have h0 : m * m' = 0 := by rcases h with h | h <;> simp [h]
    rw [h0]
    have : w570589 0 = 1 := by simp [w570589]
    rw [this]
    exact one_le_mul_of_one_le_of_one_le (w504544 m)
      (w504544                  m')
  rw [not_or] at h
  simp only [w885791, Int.natAbs_mul]
  rw [Nat.primeFactors_mul (Int.natAbs_ne_zero.mpr h.1) (Int.natAbs_ne_zero.mpr h.2)]
  have hu := Finset.prod_union_inter (f := fun p : ℕ => p)
    (s₁ := m.natAbs.primeFactors) (s₂ := m'.natAbs.primeFactors)
  have hi : 0 < ∏ p ∈ m.natAbs.primeFactors ∩ m'.natAbs.primeFactors, p :=
    Finset.prod_pos fun _ hp =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos
  have key : ∏ p ∈ m.natAbs.primeFactors ∪ m'.natAbs.primeFactors, p ≤
      (∏ p ∈ m.natAbs.primeFactors, p) * ∏ p ∈ m'.natAbs.primeFactors, p := by
    rw [← hu]
    exact Nat.le_mul_of_pos_right _ hi
  exact_mod_cast key

theorem w688864 (f : ℤ[X]) (i : ℕ) : |(f.coeff i : ℝ)| ≤ size f := by
  unfold size
  by_cases hi : i ∈ f.support
  · have h : (f.coeff i).natAbs ≤ f.support.sup fun i => (f.coeff i).natAbs :=
      Finset.le_sup (f := fun i => (f.coeff i).natAbs) hi
    have h2 : (((f.coeff i).natAbs : ℕ) : ℝ) = |(f.coeff i : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [← h2]
    exact_mod_cast h
  · rw [Polynomial.notMem_support_iff.mp hi]
    simp

theorem w003818 (f : ℤ[X]) (hf : f ≠ 0) : 1 ≤ size f := by
  refine le_trans ?_ (w688864 f f.natDegree)
  have h := Int.one_le_abs (leadingCoeff_ne_zero.mpr hf)
  rw [coeff_natDegree, ← Int.cast_abs]
  exact_mod_cast h

theorem w891890 {ι : Type*} (s : Finset ι) (g : ι → ℂ[X]) :
    (∏ i ∈ s, g i).mahlerMeasure = ∏ i ∈ s, (g i).mahlerMeasure := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mahlerMeasure_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, mahlerMeasure_mul, ih]

theorem w292314 (f : ℤ[X]) (d : ℕ) (hd : f.natDegree = d) :
    (f.map (algebraMap ℤ ℂ)).mahlerMeasure ≤ (d + 1) * size f := by
  have hinj : Function.Injective (algebraMap ℤ ℂ) := (algebraMap ℤ ℂ).injective_int
  refine (mahlerMeasure_le_sum_norm_coeff _).trans ?_
  rw [Polynomial.sum_def, support_map_of_injective _ hinj]
  have hs : 0 ≤ size f := by unfold size; positivity
  have hcard : (f.support.card : ℝ) ≤ d + 1 := by
    have := Finset.card_le_card (supp_subset_range_natDegree_succ (p := f))
    rw [Finset.card_range, hd] at this
    exact_mod_cast this
  calc ∑ i ∈ f.support, ‖(f.map (algebraMap ℤ ℂ)).coeff i‖
      ≤ ∑ _i ∈ f.support, size f := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [coeff_map]
        simpa [Complex.norm_intCast] using w688864 f i
    _ = f.support.card * size f := by simp
    _ ≤ (d + 1) * size f := by gcongr

theorem w683704 (f : ℤ[X]) {d : ℕ} (α : Fin d → ℂ) (h : w905247 f α) :
    (f.map (algebraMap ℤ ℂ)).mahlerMeasure =
      |(f.leadingCoeff : ℝ)| * ∏ i, max 1 ‖α i‖ := by
  unfold w905247 at h
  rw [h, mahlerMeasure_mul, mahlerMeasure_const, w891890]
  simp [mahlerMeasure_X_sub_C, Complex.norm_intCast]

theorem w024863 {M : Type*} [CommMonoid M] (l : List M) (n : ℕ)
    (h : l.length = n) : ∏ i : Fin n, l[(i : ℕ)]'(by omega) = l.prod := by
  subst h
  exact Fin.prod_univ_getElem l

theorem w025056 (f : ℤ[X]) :
    ∃ α : Fin f.natDegree → ℂ, w905247 f α := by
  have hinj : Function.Injective (algebraMap ℤ ℂ) := (algebraMap ℤ ℂ).injective_int
  have w795580 : (f.map (algebraMap ℤ ℂ)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective hinj f
  have hcard : (f.map (algebraMap ℤ ℂ)).roots.card = (f.map (algebraMap ℤ ℂ)).natDegree :=
    IsAlgClosed.card_roots_eq_natDegree
  have hlen : ((f.map (algebraMap ℤ ℂ)).roots.toList.map fun a => X - C a).length =
      f.natDegree := by
    rw [List.length_map, Multiset.length_toList, hcard, w795580]
  refine ⟨fun i => (f.map (algebraMap ℤ ℂ)).roots.toList[(i : ℕ)]'(by
    rw [Multiset.length_toList, hcard, w795580]; exact i.2), ?_⟩
  unfold w905247
  have w728137 := w024863 _ _ hlen
  simp only [List.getElem_map] at w728137
  rw [w728137, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList,
    ← leadingCoeff_map_of_injective hinj]
  exact (C_leadingCoeff_mul_prod_multiset_X_sub_C hcard).symm

theorem w280479 (f : ℤ[X]) (hf : f ≠ 0) (z : ℂ) (hz : z ∈ f.rootSet ℂ) :
    ‖z‖ ≤ (f.map (algebraMap ℤ ℂ)).mahlerMeasure := by
  classical
  obtain ⟨α, hα⟩ := w025056 f
  rw [w683704 f α hα]
  have h1 : aeval z f = 0 := (mem_rootSet.mp hz).2
  have h2 : (f.map (algebraMap ℤ ℂ)).eval z = 0 := by rw [eval_map_algebraMap]; exact h1
  unfold w905247 at hα
  rw [hα] at h2
  simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X, mul_eq_zero,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero] at h2
  rcases h2 with h2 | ⟨i, hi⟩
  · exact absurd h2 (by simpa using hf)
  have hlc : (1 : ℝ) ≤ |(f.leadingCoeff : ℝ)| := by
    have := Int.one_le_abs (leadingCoeff_ne_zero.mpr hf)
    rw [← Int.cast_abs]; exact_mod_cast this
  have w220781 : (1 : ℝ) ≤ ∏ j ∈ Finset.univ.erase i, max 1 ‖α j‖ :=
    Finset.one_le_prod₀ fun j _ => le_max_left _ _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hi]
  have hm : ‖α i‖ ≤ max 1 ‖α i‖ := le_max_right _ _
  have h0 : (0 : ℝ) ≤ max 1 ‖α i‖ := le_trans zero_le_one (le_max_left _ _)
  calc ‖α i‖ ≤ max 1 ‖α i‖ := hm
    _ ≤ max 1 ‖α i‖ * ∏ j ∈ Finset.univ.erase i, max 1 ‖α j‖ :=
        le_mul_of_one_le_right h0 w220781
    _ ≤ _ := le_mul_of_one_le_left (by positivity) hlc

theorem w620205 {d : ℕ} (M : Fin d → ℝ) :
    ∏ i, ∏ j ∈ Finset.Ioi i, (M i * M j) = (∏ i, M i) ^ (d - 1) := by
  simp only [Finset.prod_mul_distrib]
  rw [Finset.prod_comm' (t' := Finset.univ) (s' := fun j => Finset.Iio j)
    (f := fun _ j => M j) (by intro i j; simp)]
  simp only [Finset.prod_const, Fin.card_Ioi, Fin.card_Iio, ← Finset.prod_mul_distrib,
    ← pow_add, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  have := i.2
  omega

theorem w536581 (a b : ℂ) : ‖a - b‖ ≤ 2 * (max 1 ‖a‖ * max 1 ‖b‖) := by
  have h1 := norm_sub_le a b
  have ha := le_max_right 1 ‖a‖
  have hb := le_max_right 1 ‖b‖
  have w350689 := le_max_left 1 ‖a‖
  have hb1 := le_max_left 1 ‖b‖
  nlinarith

def w150804 (d : ℕ) : ℝ := (∏ i : Fin d, ∏ _j ∈ Finset.Ioi i, (2 : ℝ)) ^ 2

theorem w203548 (discr : w056826) (f : ℤ[X]) (hf : f ≠ 0) {d : ℕ}
    (α : Fin d → ℂ) (hα : w905247 f α) :
    |(f.discr : ℝ)| ≤ w150804 d *
      (|(f.leadingCoeff : ℝ)| * ∏ i, max 1 ‖α i‖) ^ (2 * d - 2) := by
  have h := (discr ℤ ℂ f d α hf hα).2
  have hn : |(f.discr : ℝ)| = |(f.leadingCoeff : ℝ)| ^ (2 * d - 2) *
      ∏ i, ∏ j ∈ Finset.Ioi i, ‖α i - α j‖ ^ 2 := by
    have := congrArg norm h
    simp only [norm_mul, norm_pow, norm_prod, eq_intCast, Complex.norm_intCast] at this
    exact this
  rw [hn]
  have hle : ∏ i, ∏ j ∈ Finset.Ioi i, ‖α i - α j‖ ^ 2 ≤
      ∏ i, ∏ j ∈ Finset.Ioi i, (2 * (max 1 ‖α i‖ * max 1 ‖α j‖)) ^ 2 := by
    refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
    refine Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_
    exact pow_le_pow_left₀ (norm_nonneg _) (w536581 _ _) 2
  have heq : ∏ i, ∏ j ∈ Finset.Ioi i, (2 * (max 1 ‖α i‖ * max 1 ‖α j‖)) ^ 2 =
      w150804 d * ((∏ i, max 1 ‖α i‖) ^ (d - 1)) ^ 2 := by
    rw [w150804, ← w620205 (fun i => max 1 ‖α i‖), ← mul_pow]
    simp only [Finset.prod_pow, Finset.prod_mul_distrib]
  have w354342 : (2 * d - 2) = (d - 1) * 2 := by omega
  calc |(f.leadingCoeff : ℝ)| ^ (2 * d - 2) * ∏ i, ∏ j ∈ Finset.Ioi i, ‖α i - α j‖ ^ 2
      ≤ |(f.leadingCoeff : ℝ)| ^ (2 * d - 2) *
          (w150804 d * ((∏ i, max 1 ‖α i‖) ^ (d - 1)) ^ 2) := by
        rw [← heq]; gcongr
    _ = w150804 d *
          (|(f.leadingCoeff : ℝ)| * ∏ i, max 1 ‖α i‖) ^ (2 * d - 2) := by
        rw [w354342, mul_pow, ← pow_mul, pow_mul]
        ring

theorem w449039 (f : ℤ[X]) (n : ℕ) (x y : ℤ) :
    MvPolynomial.eval ![x, y] (f.homogenize n) =
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, f.coeff kl.1 * (x ^ kl.1 * y ^ kl.2) := by
  simp only [homogenize, MvPolynomial.eval_sum]
  refine Finset.sum_congr rfl fun kl _ => ?_
  rw [MvPolynomial.eval_monomial, Finsupp.update_eq_add_single, Finsupp.prod_add_index',
    Finsupp.prod_single_index, Finsupp.prod_single_index]
  all_goals simp [pow_add]

theorem w546956 (f : ℤ[X]) (n : ℕ) (x y : ℤ) :
    |(MvPolynomial.eval ![x, y] (f.homogenize n) : ℝ)| ≤
      (n + 1) * size f * max |(x : ℝ)| |(y : ℝ)| ^ n := by
  rw [w449039]
  push_cast
  set m := max |(x : ℝ)| |(y : ℝ)|
  have hx : |(x : ℝ)| ≤ m := le_max_left _ _
  have hy : |(y : ℝ)| ≤ m := le_max_right _ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
        |(f.coeff kl.1 : ℝ) * ((x : ℝ) ^ kl.1 * (y : ℝ) ^ kl.2)|
      ≤ ∑ w957693 ∈ Finset.HasAntidiagonal.antidiagonal n, size f * m ^ n := by
        refine Finset.sum_le_sum fun kl w794563 => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at w794563
        rw [abs_mul, abs_mul, abs_pow, abs_pow, ← w794563, pow_add]
        have hs : 0 ≤ size f := le_trans (abs_nonneg _) (w688864 f 0)
        gcongr
        exact w688864 f kl.1
    _ = (n + 1) * size f * m ^ n := by
        rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
        push_cast
        ring

theorem w736519 : w482730 := by
  intro discr
  refine ⟨fun m => ⟨w504544 m, w033069 m,
    w378452 m⟩, fun d => ?_⟩
  have hK : 0 ≤ w150804 d := by unfold w150804; positivity
  refine ⟨max ((d : ℝ) + 1) (w150804 d * ((d : ℝ) + 1) ^ (2 * d - 2)),
    le_max_of_le_left (by linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)]), fun f hf hd => ?_⟩
  have hc1 : (d : ℝ) + 1 ≤
      max ((d : ℝ) + 1) (w150804 d * ((d : ℝ) + 1) ^ (2 * d - 2)) := le_max_left _ _
  have w009678 : w150804 d * ((d : ℝ) + 1) ^ (2 * d - 2) ≤
      max ((d : ℝ) + 1) (w150804 d * ((d : ℝ) + 1) ^ (2 * d - 2)) := le_max_right _ _
  set c := max ((d : ℝ) + 1) (w150804 d * ((d : ℝ) + 1) ^ (2 * d - 2))
  have hs1 := w003818 f hf
  have hmm := w292314 f d hd
  have w171211 : (f.map (algebraMap ℤ ℂ)).mahlerMeasure ≤ c * size f :=
    hmm.trans (by gcongr)
  refine ⟨hs1, w688864 f, ?_, fun z hz =>
    (w280479 f hf z hz).trans w171211, fun α hα => ?_, fun x y => ?_⟩
  · obtain ⟨α, hα⟩ := w025056 f
    have key := w203548 discr f hf α hα
    rw [← w683704 f α hα, hd] at key
    have hm0 : 0 ≤ (f.map (algebraMap ℤ ℂ)).mahlerMeasure := mahlerMeasure_nonneg _
    have hs0 : (0 : ℝ) ≤ size f ^ (2 * d - 2) := by positivity
    calc |(f.discr : ℝ)| ≤ w150804 d *
          (f.map (algebraMap ℤ ℂ)).mahlerMeasure ^ (2 * d - 2) := key
      _ ≤ w150804 d * (((d : ℝ) + 1) * size f) ^ (2 * d - 2) := by gcongr
      _ = w150804 d * ((d : ℝ) + 1) ^ (2 * d - 2) * size f ^ (2 * d - 2) := by
          rw [mul_pow]; ring
      _ ≤ c * size f ^ (2 * d - 2) := by gcongr
  · rw [← w683704 f α hα]
    exact w171211
  · refine (w546956 f d x y).trans ?_
    have : 0 ≤ max |(x : ℝ)| |(y : ℝ)| ^ d := by positivity
    have : 0 ≤ size f := by linarith
    gcongr

end w439130.w705092.v746865
