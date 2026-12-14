import P.M55511
import P.M39966
import P.M65558

set_option autoImplicit false
noncomputable section
namespace w581521.w608183.w119390
open NumberField Finset
open Module (finrank)
open E (w870640)
open w209888.w119390 (w800825)
variable {K : Type} [Field K]
open E.w628956 Polynomial Filter Topology
open scoped IntermediateField

theorem w635405 (v : Val K) {z : K} (h : IsIntegral ℤ z) : v.ν z ≤ 1 :=
  letI := v.ν.toNormedField
  haveI : IsUltrametricDist K := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm v.w173738
  w265827 h
theorem w233927 {q : ℚ} (h : ∀ (l : ℕ) [Fact l.Prime], ‖(q : ℚ_[l])‖ ≤ 1) : (q.num : ℚ) = q :=
  Rat.coe_int_num_of_den_eq_one (by_contra fun n => by
    have := Fact.mk (Nat.minFac_prime n)
    exact this.out.coprime_iff_not_dvd.1 (PadicInt.norm_natCast_eq_one_iff.1
      (PadicInt.isUnit_iff.1 (PadicInt.isUnit_den q (h _)))) q.den.minFac_dvd)
theorem w940624 {Ω : Type} [NormedField Ω] [IsUltrametricDist Ω] {M : ℝ} (w064955 : 1 ≤ M) (s : Multiset Ω) (h : ∀ a ∈ s, ‖a‖ ≤ M) :
    ∀ i, ‖(s.map (X - C ·)).prod.coeff i‖ ≤ M ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => exact fun i => by rw [Multiset.map_zero, Multiset.prod_zero, coeff_one]; split_ifs <;> simp
  | cons a s ih =>
    replace ih := ih fun b c => h b (Multiset.mem_cons_of_mem c)
    have b := fun i => (norm_neg _).trans_le ((norm_mul _ _).trans_le (mul_le_mul (h a (Multiset.mem_cons_self a s)) (ih i)
      (norm_nonneg _) (zero_le_one.trans w064955)))
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
    rintro (_ | i)
    · rw [mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, neg_mul]
      exact b 0
    rw [coeff_X_sub_C_mul, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((ih i).trans
      (le_mul_of_one_le_left (by positivity) w064955)) (b _))
variable [NumberField K]
theorem w110703 {w : K} {d : ℕ} (hd : finrank ℚ K ≤ d)
    (h : ∀ (p : ℕ) [Fact p.Prime] (φ : K →+* PadicAlgCl p), ‖φ w‖ ^ d < p) : IsIntegral ℤ w := by
  classical
  have m := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ) w)
  obtain ⟨g, e, -, g1⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap ℤ ℚ) ((lifts_iff_coeff_lifts _).2 fun i =>
    ⟨_, w233927 fun p hp => by
      have s := IsAlgClosed.splits ((minpoly ℚ w).map (algebraMap ℚ (PadicAlgCl p)))
      obtain ⟨x, x1, w838305⟩ := (insert 1 ((minpoly ℚ w).aroots (PadicAlgCl p)).toFinset).exists_max_image norm
        (insert_nonempty _ _)
      have x0 := norm_one.symm.trans_le (w838305 1 (mem_insert_self _ _))
      have := w940624 x0 _ (fun a c => w838305 a (mem_insert_of_mem (Multiset.mem_toFinset.2 c))) i
      rw [← s.eq_prod_roots_of_monic (m.map _), ← s.natDegree_eq_card_roots, m.natDegree_map, coeff_map, eq_ratCast,
        ← map_ratCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap'] at this
      refine ((Padic.norm_le_pow_iff_norm_lt_pow_add_one _ 0).2 ((this.trans (pow_le_pow_right₀ x0
        ((minpoly.natDegree_le w).trans hd))).trans_lt ?_)).trans_eq (zpow_zero _)
      rw [zero_add, zpow_one]
      rcases mem_insert.1 x1 with rfl | c
      · rw [norm_one, one_pow]; exact Nat.one_lt_cast.2 hp.out.one_lt
      obtain ⟨φ, rfl⟩ := (Embeddings.range_eval_eq_rootSet_minpoly K (PadicAlgCl p) w).ge
        (mem_rootSet.2 (mem_aroots.1 (Multiset.mem_toFinset.1 c)))
      exact h p φ⟩) m
  exact ⟨g, g1, by rw [← aeval_def, ← aeval_map_algebraMap ℚ, e, minpoly.aeval]⟩
variable {l : ℕ} [hl : Fact l.Prime]
theorem w505024 (i i' : K →+* PadicAlgCl l) (h : ∀ z, ‖i z‖ < 1 → ‖i' z‖ < 1) :
    ∃ g : Gal(PadicAlgCl l/ℚ_[l]), ∀ z, g (i z) = i' z := by
  let b := Field.powerBasisOfFiniteOfSeparable ℚ K
  obtain ⟨g, e⟩ := (isConjRoot_of_aeval_eq_zero (Algebra.IsIntegral.isIntegral (R := ℚ_[l]) (i b.gen)) (y := i' b.gen)
    (by_contra fun n => by
      have z := minpoly.aeval ℚ_[l] (i b.gen)
      rw [aeval_eq_sum_range, sum_range] at n z
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 n) ((w268076 l l).2 dvd_rfl)
      rw [← norm_pow] at hk
      have q0 : ((l : ℤ) : PadicAlgCl l) ^ k ≠ 0 := pow_ne_zero _ (Int.cast_ne_zero.2 (Int.natCast_ne_zero.2 hl.out.ne_zero))
      have w130284 : ∀ x : PadicAlgCl l, Continuous fun c : Fin ((minpoly ℚ_[l] (i b.gen)).natDegree + 1) → ℚ_[l] =>
        ‖∑ m, c m • x ^ (m : ℕ)‖ := fun x => by fun_prop
      obtain ⟨c, c1, c2⟩ := (DenseRange.piMap fun _ => Padic.denseRange_ratCast l).mem_nhds
        ((((w130284 _).tendsto fun m => (minpoly ℚ_[l] (i b.gen)).coeff m).eventually_lt_const
          ((congrArg norm z).trans_lt (norm_zero.trans_lt (norm_pos_iff.2 q0)))).and
          (((w130284 _).tendsto _).eventually_const_lt hk))
      have := h ((∑ m, (c m : K) * b.gen ^ (m : ℕ)) / (l : ℤ) ^ k)
      simp only [Pi.map_apply, Algebra.smul_def, map_ratCast] at c1 c2
      simp only [map_div₀, map_sum, map_mul, map_ratCast, map_pow, map_intCast, norm_div,
        div_lt_one (norm_pos_iff.2 q0)] at this
      exact (this c1).not_gt c2)).symm.exists_algEquiv
  exact ⟨g, AlgHom.congr_fun (b.algHom_ext (f := (g.toRingEquiv.toRingHom.comp i).toRatAlgHom) (g := i'.toRatAlgHom) e)⟩
def v132842 (j : ℂ ≃+* PadicAlgCl l) : v921748 l where
  ν := (NormedField.toAbsoluteValue _).comp (f := j.toRingHom) j.injective
  w173738 a b := (congrArg norm (map_add j a b)).trans_le (IsUltrametricDist.norm_add_le_max _ _)
  κ := j.symm.toRingHom.comp (algebraMap _ _)
  nm a := (congrArg norm (j.apply_symm_apply _)).trans (norm_algebraMap' _ a)
  iso σ h z := (congrArg (fun x => ‖j (σ x)‖) (j.symm_apply_apply z).symm).trans (w440391 l
    (AlgEquiv.ofRingEquiv (f := j.symm.trans (σ.trans j)) fun a => (congrArg j (h a)).trans (j.apply_symm_apply _)) (j z))
  fix z h := ((InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ_[l]) (j z)).2 fun g => j.symm_apply_eq.1
    (h (j.trans (g.toRingEquiv.trans j.symm)) fun a => congrArg j.symm ((congrArg g (j.apply_symm_apply _)).trans
      (g.commutes a)))).imp fun _ e => j.symm_apply_eq.2 e
  w391106 σ F f h :=
    have : NumberField F := { to_finiteDimensional := f }
    let ⟨g, e⟩ := w505024 (j.toRingHom.comp (algebraMap F ℂ)) ((σ.trans j).toRingHom.comp (algebraMap F ℂ))
      fun z => (h z z.2).2
    ⟨j.trans (g.toRingEquiv.trans j.symm), fun a => congrArg j.symm ((congrArg g (j.apply_symm_apply _)).trans
      (g.commutes a)), fun z c => j.symm_apply_eq.2 (e ⟨z, c⟩)⟩
theorem v763995 {w : K} {d a : ℕ} (hd : finrank ℚ K ≤ d) (h : IsIntegral ℤ ((l : K) ^ (a + 1) * w))
    (n : ¬ IsIntegral ℤ ((l : K) ^ a * w)) : ∃ φ : K →+* PadicAlgCl l, (l : ℝ) ^ (a + 1) ≤ ‖φ w‖ ^ (2 * d) := by
  by_contra! c
  refine n (w110703 hd fun p hp φ => ?_)
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.out.one_lt
  obtain rfl | e := eq_or_ne p l
  · have d0 := Module.finrank_pos.trans_le hd
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap',
      Padic.norm_p, mul_pow, inv_pow, inv_pow, inv_mul_lt_iff₀ (by positivity), ← pow_mul, ← pow_succ]
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [← pow_mul', ← pow_mul]
    exact (c φ).trans_le (pow_le_pow_right₀ p1.le (by nlinarith [Nat.le_mul_of_pos_right a d0]))
  have := w265827 (map_isIntegral_int φ h)
  rw [pow_succ', mul_assoc, map_mul, map_natCast, norm_mul] at this
  refine (pow_le_one₀ (norm_nonneg _) ((le_mul_of_one_le_left (norm_nonneg _) (not_lt.1 fun u => e ?_)).trans this)).trans_lt p1
  exact (Nat.prime_dvd_prime_iff_eq hp.out hl.out).1 (Int.natCast_dvd_natCast.1 ((w268076 p l).1 (by rwa [Int.cast_natCast])))
theorem w075365 : w210422 := fun l hl => ⟨(w332316 l).map v132842, fun v _ => w635405 v, fun d a z hd h n => by
  have i : IsIntegral ℚ z := by
    have := (h.tower_top (A := ℚ)).smul ((l : ℚ) ^ (a + 1))⁻¹
    rwa [Algebra.smul_def, map_inv₀, map_pow, map_natCast,
      inv_mul_cancel_left₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 hl.out.ne_zero))] at this
  have : NumberField ℚ⟮z⟯ := { to_finiteDimensional := IntermediateField.adjoin.finiteDimensional i }
  have e : ∀ k, IsIntegral ℤ ((l : ℂ) ^ k * z) ↔ IsIntegral ℤ ((l : ℚ⟮z⟯) ^ k * IntermediateField.AdjoinSimple.gen ℚ z) :=
    fun k => by rw [← isIntegral_algebraMap_iff (A := ℚ⟮z⟯) (B := ℂ), map_mul, map_pow, map_natCast]; rfl
  obtain ⟨φ, c⟩ := v763995 ((IntermediateField.adjoin.finrank i).trans_le hd) ((e _).1 h) (mt (e _).2 n)
  obtain ⟨j⟩ := w332316 l
  obtain ⟨s, hs⟩ := w800825 (algebraMap ℚ⟮z⟯ ℂ) (j.symm.toRingHom.comp φ)
  exact ⟨v132842 (s.trans j), c.trans_eq (congrArg (‖·‖ ^ (2 * d)) (j.symm_apply_eq.1 (hs _).symm))⟩⟩

theorem w505307 (x : K) : ∏ τ : K →+* ℂ, τ x = (Algebra.norm ℚ x : ℚ) :=
  (Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) _ _ fun _ => rfl).trans
    ((Algebra.norm_eq_prod_embeddings ℚ ℂ x).symm.trans (eq_ratCast _ _))
theorem v798563 {x : K} {R : ℝ} (h : ∀ τ : K →+* ℂ, ‖τ x‖ ≤ R) : |((Algebra.norm ℚ x : ℚ) : ℝ)| ≤ R ^ finrank ℚ K := by
  rw [← Complex.norm_ratCast, ← w505307, norm_prod, ← Embeddings.card K ℂ, ← card_univ, ← prod_const]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun τ _ => h τ
theorem w842555 (v : v921748 l) (q : ℚ) : v.ν q = ‖(q : ℚ_[l])‖ := by rw [← v.nm, map_ratCast v.κ]
theorem w027704 {x : K} {s : ℚ} (x0 : x ≠ 0) (s0 : s ≠ 0) (h : ∀ (l : ℕ) [Fact l.Prime], ∃ v : v921748 l,
    ∏ τ : K →+* ℂ, v.ν (τ x) ≤ ‖(s : ℚ_[l])‖) : |(s : ℝ)| ≤ |((Algebra.norm ℚ x : ℚ) : ℝ)| := by
  have e := (eq_div_iff s0).1 (w233927 (q := Algebra.norm ℚ x / s) fun l _ => by
    obtain ⟨v, c⟩ := h l
    rw [← map_prod, w505307, w842555] at c
    rw [Rat.cast_div, norm_div]
    exact div_le_one_of_le₀ c (norm_nonneg _))
  have := Int.one_le_abs (Rat.num_ne_zero.2 (div_ne_zero ((Algebra.norm_ne_zero_iff (R := ℚ)).2 x0) s0))
  rw [← e, Rat.cast_mul, abs_mul]
  exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast this)
theorem w209878 : w424224 := fun _ _ _ _ _ x0 s0 h h' => (w027704 x0 s0 h').trans (v798563 h)

theorem w553883 : w749718 := fun k => ⟨(k ^ k) ^ 2 ^ k, fun N h => by
  rw [Nat.card_divisors h.ne']
  refine ⟨?_, pow_card_le_prod _ _ 2 fun p c => Nat.succ_le_succ ((Nat.prime_of_mem_primeFactors c).factorization_pos_of_dvd
    h.ne' (Nat.dvd_of_mem_primeFactors c))⟩
  obtain rfl | w450000 := k.eq_zero_or_pos
  · simpa using Nat.succ_le_of_lt h
  refine le_trans ?_ (Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.pow_pos w450000) ((card_le_card
    (s := N.primeFactors.filter (· < 2 ^ k)) fun p c => mem_range.2 (mem_filter.1 c).2).trans_eq (card_range _)))
    (Nat.prod_factorization_pow_eq_self h.ne').le)
  rw [Nat.prod_factorization_eq_prod_primeFactors, ← prod_const, prod_filter, ← prod_mul_distrib, ← prod_pow]
  refine prod_le_prod' fun p c => ?_
  generalize N.factorization p = a
  split_ifs with e
  · refine (Nat.pow_le_pow_left ((Nat.lt_mul_div_succ a w450000).trans_le (Nat.mul_le_mul_left k Nat.lt_two_pow_self)) k).trans ?_
    rw [mul_pow, ← pow_mul]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right two_pos (Nat.div_mul_le_self a k)).trans
      (Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors c).two_le a))
  rw [one_mul]
  exact (Nat.pow_le_pow_left Nat.lt_two_pow_self k).trans ((pow_right_comm 2 a k).trans_le (Nat.pow_le_pow_left (not_lt.1 e) a))⟩

end w581521.w608183.w119390
