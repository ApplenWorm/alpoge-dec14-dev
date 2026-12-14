import P.M02475

set_option autoImplicit false
noncomputable section
namespace w581521.w209888.w119390
open MvPolynomial hiding funext
open Finset Filter Topology
variable {σ : Type} [Fintype σ] {B ε : ℝ} {n n' κ : ℕ} {u v u' v' : ℂ}

theorem w919638 {P : MvPolynomial σ ℂ} (h : P.totalDegree ≤ κ) : P.support.card ≤ (κ + 1) ^ Fintype.card σ := by
  classical
  refine (card_le_card_of_injOn (t := Fintype.piFinset fun _ : σ => range (κ + 1)) (fun μ i => μ i) (fun μ a =>
    mem_coe.2 (Fintype.mem_piFinset.2 fun i => mem_range.2 (Nat.lt_succ_of_le ((monomial_le_degreeOf i (mem_coe.1 a)).trans
      ((degreeOf_le_totalDegree P i).trans h))))) fun _ _ _ _ e => Finsupp.ext (congrFun e)).trans_eq ?_
  rw [Fintype.card_piFinset, prod_const, card_range, card_univ]
theorem w242273 {P : MvPolynomial σ ℂ} (h : P.totalDegree ≤ κ) {μ : σ →₀ ℕ} (a : μ ∈ P.support) : ∑ i, μ i ≤ κ :=
  (Finsupp.sum_fintype μ (fun _ e => e) fun _ => rfl).symm.trans_le ((le_totalDegree a).trans h)
theorem w746703 {P : MvPolynomial σ ℂ} (h : P.totalDegree ≤ κ)
    (z : ∀ ν : σ → Fin (κ + 1), eval (fun i => ((ν i : ℕ) : ℂ)) P = 0) : P = 0 := by
  refine eq_zero_of_eval_zero_at_prod_finset P (fun _ => univ.map ⟨fun j : Fin (κ + 1) => ((j : ℕ) : ℂ),
    Nat.cast_injective.comp Fin.val_injective⟩) (fun i => ?_) fun x a => ?_
  · rw [card_map, card_univ, Fintype.card_fin]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree P i).trans h)
  choose ν _ e using fun i => Finset.mem_map.1 (a i)
  exact (congrArg (eval · P) (funext e)).symm.trans (z ν)
theorem w089393 (n : ℕ) : ((2 ^ n : ℕ) : ℝ) ≤ Real.exp n := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.exp_one_pow]
  exact pow_le_pow_left₀ zero_le_two (one_add_one_eq_two.symm.trans_le (Real.add_one_le_exp 1)) n
def w625294 (B ε : ℝ) (n : ℕ) (u v : ℂ) : Prop := ‖u‖ ≤ B ^ n ∧ ‖v‖ ≤ B ^ n ∧ ‖u - v‖ ≤ n * B ^ n * ε
theorem w625294.v122109 : w625294 B ε 0 1 1 := by simp [w625294]
theorem w625294.mul (a : w625294 B ε n u v) (b : w625294 B ε n' u' v') : w625294 B ε (n + n') (u * u') (v * v') := by
  have p := (norm_nonneg _).trans a.1
  rw [w625294, pow_add, norm_mul, norm_mul, show u * u' - v * v' = u * (u' - v') + (u - v) * v' by ring]
  refine ⟨mul_le_mul a.1 b.1 (norm_nonneg _) p, mul_le_mul a.2.1 b.2.1 (norm_nonneg _) p, (norm_add_le_of_le
    ((norm_mul _ _).trans_le (mul_le_mul a.1 b.2.2 (norm_nonneg _) p)) ((norm_mul _ _).trans_le
      (mul_le_mul a.2.2 b.2.1 (norm_nonneg _) ((norm_nonneg _).trans a.2.2)))).trans_eq ?_⟩
  rw [Nat.cast_add]; ring
theorem w625294.v227210 {ι : Type} (s : Finset ι) {n : ι → ℕ} {u v : ι → ℂ} (a : ∀ i, w625294 B ε (n i) (u i) (v i)) :
    w625294 B ε (∑ i ∈ s, n i) (∏ i ∈ s, u i) (∏ i ∈ s, v i) := by
  induction s using cons_induction with
  | empty => exact w625294.v122109
  | cons i s _ ih => rw [sum_cons, prod_cons, prod_cons]; exact (a i).mul ih
theorem w625294.pow (a : w625294 B ε 1 u v) (k : ℕ) : w625294 B ε k (u ^ k) (v ^ k) := by
  simpa using w625294.v227210 (range k) fun _ => a
theorem w623496 : w473236 := fun e => ⟨2 * e + 3, fun κ x P h1 h2 h3 => by_contra fun p0 => by
  classical
  obtain ⟨f, hf⟩ := not_forall.1 (mt (w368697 fun (μ : P.support) (ν : Fin e → Fin (κ + 1)) =>
    ∏ i, ((ν i : ℕ) : ℂ) ^ μ.1 i).1 fun ⟨c, c0, z⟩ => c0 (funext fun μ => by
      have := w746703 (P := ∑ μ : P.support, monomial μ.1 (c μ)) (totalDegree_finsetSum_le fun μ _ =>
        (totalDegree_monomial_le _ _).trans ((le_totalDegree μ.2).trans h2)) fun ν => by
          simpa [eval_monomial, Finsupp.prod_fintype] using congrFun z ν
      simpa [coeff_sum, coeff_monomial, Subtype.val_inj] using congrArg (·.coeff μ.1) this))
  have z := (w368697 fun (μ : P.support) ν => ∏ i, x ν i ^ μ.1 i).2 ⟨fun μ => P.coeff μ, fun w =>
    (support_nonempty.2 p0).elim fun μ a => mem_support_iff.1 a (congrFun w ⟨μ, a⟩), funext fun ν =>
      (Finset.sum_apply _ _ _).trans ((sum_coe_sort P.support fun μ => P.coeff μ * ∏ i, x ν i ^ μ i).trans
        ((eval_eq' _ _).symm.trans (h3 ν)))⟩ f
  have l : 1 ≤ ‖(Matrix.of fun j μ : P.support => ∏ i, ((f j i : ℕ) : ℂ) ^ μ.1 i).det‖ := by
    have c : (Matrix.of fun j μ : P.support => ∏ i, ((f j i : ℕ) : ℂ) ^ μ.1 i).det =
        ((Matrix.of fun j μ : P.support => ∏ i, ((f j i : ℕ) : ℤ) ^ μ.1 i).det : ℤ) :=
      Eq.trans (congrArg _ (Matrix.ext fun _ _ => by simp)) ((Int.castRingHom ℂ).map_det _).symm
    rw [c] at hf ⊢
    rw [Complex.norm_intCast]
    exact Int.cast_one.symm.trans_le ((Int.cast_le.2 (Int.one_le_abs (Int.cast_ne_zero.1 hf))).trans_eq Int.cast_abs)
  have w873955 : Real.exp (-((κ : ℝ) + 2) ^ (2 * e + 3)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have b : ∀ ν i, w625294 (κ + 1) (Real.exp (-((κ : ℝ) + 2) ^ (2 * e + 3))) 1 (x ν i) (ν i : ℕ) := fun ν i => by
    have : ‖((ν i : ℕ) : ℂ)‖ ≤ κ := (Complex.norm_natCast _).trans_le (Nat.cast_le.2 (ν i).is_le)
    rw [w625294, pow_one, Nat.cast_one, one_mul]
    exact ⟨(norm_le_insert' _ _).trans (add_le_add this ((h1 ν i).trans w873955)), this.trans (le_add_of_nonneg_right zero_le_one),
      (h1 ν i).trans (le_mul_of_one_le_left (Real.exp_pos _).le (le_add_of_nonneg_left κ.cast_nonneg))⟩
  rw [← norm_neg, ← zero_sub, ← z, Matrix.det_apply', Matrix.det_apply', ← sum_sub_distrib] at l
  replace l := l.trans ((norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _ fun s _ => le_of_eq_of_le (by
    rw [← mul_sub, norm_mul]
    rcases Int.units_eq_one_or s.sign with w | w <;> simp [w])
    (w625294.v227210 univ fun μ : P.support => w625294.v227210 univ fun i => (b (f (s μ)) i).pow (μ.1 i)).2.2))
  have N := (w919638 h2).trans (Nat.pow_le_pow_left (κ + 1).le_succ _)
  have n := sum_le_card_nsmul univ _ κ fun (μ : P.support) _ => w242273 h2 μ.2
  rw [card_univ, Fintype.card_coe, smul_eq_mul] at n
  rw [card_univ, Fintype.card_perm, Fintype.card_coe, nsmul_eq_mul, ← mul_assoc, Real.exp_neg, ← div_eq_mul_inv,
    one_le_div (Real.exp_pos _)] at l
  rw [Fintype.card_fin] at N
  generalize P.support.card = M, ∑ μ : P.support, ∑ i, μ.1 i = k at l n N
  have := w089393 ((κ + 2) ^ (2 * e + 3))
  rw [Nat.cast_pow (κ + 2), Nat.cast_add, Nat.cast_ofNat] at this
  replace l : 2 ^ (κ + 2) ^ (2 * e + 3) ≤ M.factorial * (k * (κ + 1) ^ k) := by exact_mod_cast this.trans l
  replace l := l.trans (Nat.mul_le_mul (M.factorial_le_pow.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le M))
    (Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left Nat.lt_two_pow_self.le k)))
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, Nat.pow_le_pow_iff_right one_lt_two, pow_add, pow_mul', sq] at l
  have p : 1 ≤ (κ + 1).succ ^ e := Nat.one_le_pow _ _ (Nat.succ_pos _)
  change _ ≤ (κ + 2) ^ e at p N
  generalize (κ + 2) ^ e = A at *
  have a1 := Nat.mul_le_mul N N
  have a2 := Nat.mul_le_mul_left (κ + 2) (n.trans (Nat.mul_le_mul_right κ (N.trans (Nat.le_mul_self A))))
  have a3 := Nat.mul_le_mul p p
  generalize A * A = A' at *
  nlinarith [Nat.zero_le (A' * κ), Nat.zero_le (A' * κ ^ 2), Nat.zero_le (A' * κ ^ 3)]⟩

theorem w482369 {p : Polynomial ℂ} (p0 : p ≠ 0) {a : ℂ} (z : p.eval a = 0)
    (h : ∀ j, IsIntegral ℤ (p.coeff j) ∧ ∀ s : ℂ ≃+* ℂ, ‖s (p.coeff j)‖ ≤ B) :
    ∀ b ∈ ({p.leadingCoeff, p.leadingCoeff * a} : Set ℂ), IsIntegral ℤ b ∧ ∀ s : ℂ ≃+* ℂ, ‖s b‖ ≤ 2 * B := by
  have w858269 := (norm_nonneg _).trans ((h 0).2 (.refl ℂ))
  rintro _ (rfl | rfl)
  · exact ⟨(h _).1, fun s => ((h _).2 s).trans (le_mul_of_one_le_left w858269 one_le_two)⟩
  refine ⟨?_, fun s => ?_⟩
  · obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts p).1 ((Polynomial.lifts_iff_coeff_lifts
      (f := algebraMap (integralClosure ℤ ℂ) ℂ) p).2 fun j => ⟨⟨_, (h j).1⟩, rfl⟩)
    rw [Polynomial.leadingCoeff_map_of_injective Subtype.val_injective, ← Algebra.smul_def]
    exact isIntegral_trans _ (isIntegral_leadingCoeff_smul q a ((Polynomial.eval_map_algebraMap _ _).symm.trans z))
  have d := norm_pos_iff.2 ((map_ne_zero s).2 (Polynomial.leadingCoeff_ne_zero.2 p0))
  have c := NNReal.coe_le_coe.2 (Polynomial.IsRoot.norm_lt_cauchyBound (Polynomial.map_ne_zero (f := s.toRingHom) p0)
    (Polynomial.IsRoot.map z)).le
  rw [Polynomial.cauchyBound, Polynomial.leadingCoeff_map, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, coe_nnnorm,
    coe_nnnorm] at c
  rw [_root_.map_mul, norm_mul, two_mul]
  refine (mul_le_mul_of_nonneg_left c d.le).trans (((mul_add_one _ _).trans (congrArg (· + _) (mul_div_cancel₀ _ d.ne'))).trans_le
    (add_le_add ((Real.le_toNNReal_iff_coe_le w858269).1 (Finset.sup_le fun i _ => (Real.le_toNNReal_iff_coe_le w858269).2 ?_))
      ((h _).2 s)))
  rw [coe_nnnorm, Polynomial.coeff_map]
  exact (h i).2 s
theorem w933928 {G : Polynomial (Polynomial ℂ)} (w400965 : G ≠ 0) {a : ℂ} (h : ∀ p : ℂ → Prop, (∀ᶠ t in 𝓝 a, p t) →
    ∀ᶠ s in 𝓝 (0 : ℂ), ∃ t, p t ∧ G.eval₂ (Polynomial.evalRingHom t) s = 0) : ∃ k, G.coeff k ≠ 0 ∧ (G.coeff k).eval a = 0 := by
  obtain ⟨q, e, n⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd G w400965 0
  generalize G.rootMultiplicity 0 = k at e
  rw [Polynomial.C_0, sub_zero] at e n
  subst e
  refine ⟨0 + k, ?_⟩
  rw [Polynomial.coeff_X_pow_mul]
  refine ⟨mt Polynomial.X_dvd_iff.2 n, by_contra fun w => ?_⟩
  have c : Continuous fun z : ℂ × ℂ => q.eval₂ (Polynomial.evalRingHom z.2) z.1 := by
    simp only [Polynomial.eval₂_eq_sum_range]
    exact continuous_finset_sum _ fun i _ => ((q.coeff i).continuous.comp continuous_snd).mul (continuous_fst.pow i)
  have := (c.tendsto (0, a)).eventually_ne ((Polynomial.eval₂_at_zero _).trans_ne w)
  rw [nhds_prod_eq] at this
  obtain ⟨p, a1, p', a2, a3⟩ := eventually_prod_iff.1 this
  obtain ⟨s, ⟨s1, t, t1, t2⟩, s0⟩ := (((a1.and (h p' a2)).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := {0}ᶜ))).exists
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at t2
  exact mul_ne_zero (pow_ne_zero k s0) (a3 s1 t1) t2
theorem w435584 (P : MvPolynomial (Option σ) ℂ) (ν : σ → ℕ) : ∃ G : Polynomial (Polynomial ℂ), (∀ t s : ℂ,
    G.eval₂ (Polynomial.evalRingHom t) s = eval (fun o => o.elim t (s • fun i => (ν i : ℂ))) P) ∧
    ∀ k j, ∃ T ⊆ P.support, (G.coeff k).coeff j = ∑ μ ∈ T, P.coeff μ * (∏ i, ν i ^ μ (some i) : ℕ) := by
  refine ⟨∑ μ ∈ P.support, Polynomial.monomial (∑ i, μ (some i)) (Polynomial.monomial (μ none)
    (P.coeff μ * (∏ i, ν i ^ μ (some i) : ℕ))), fun t s => ?_, fun k j =>
      ⟨_, filter_subset (fun μ => ∑ i, μ (some i) = k ∧ μ none = j) _, ?_⟩⟩
  · rw [Polynomial.eval₂_finsetSum, eval_eq']
    refine sum_congr rfl fun μ _ => ?_
    simp only [Polynomial.eval₂_monomial, Polynomial.coe_evalRingHom, Polynomial.eval_monomial, Fintype.prod_option,
      Option.elim_none, Option.elim_some, Pi.smul_apply, smul_eq_mul, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum,
      Nat.cast_prod, Nat.cast_pow]
    ring
  rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff, sum_filter]
  refine sum_congr rfl fun μ _ => ?_
  rw [Polynomial.coeff_monomial, ite_and]
  split_ifs with a b
  exacts [b ▸ Polynomial.coeff_monomial_same _ _, Polynomial.coeff_monomial_of_ne _ (Ne.symm b), Polynomial.coeff_zero _]
theorem w861536 {e N : ℕ} (h : N ≤ (κ + 1) ^ (e + 1)) : 2 * (N * (κ + 1) ^ κ) ≤ 2 ^ (κ + 2) ^ (e + 4) := by
  refine (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (h.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
    (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))).trans ?_
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_succ', Nat.pow_le_pow_iff_right one_lt_two, pow_add]
  refine le_trans ?_ (Nat.mul_le_mul_right _ (show e + 1 ≤ (κ + 2) ^ e from Nat.lt_pow_self (by omega)))
  nlinarith [Nat.zero_le (e * κ), Nat.zero_le (e * κ ^ 2), Nat.zero_le (e * κ ^ 3), Nat.zero_le (e * κ ^ 4),
    Nat.zero_le (κ ^ 2), Nat.zero_le (κ ^ 3), Nat.zero_le (κ ^ 4)]
theorem low : w687506 := fun e => ⟨e + 4, fun A l φ u a κ B P h1 h2 p0 h3 _ h4 h5 => by
  obtain ⟨ν, hν⟩ := not_forall.1 (mt (w746703 h3) p0)
  obtain ⟨G, ev, co⟩ := w435584 P fun i => ν (some i)
  have w400965 : G ≠ 0 := fun w => hν (by
    rw [show (fun o => ((ν o : ℕ) : ℂ)) = fun o => o.elim ((ν none : ℕ) : ℂ) ((1 : ℂ) • fun i => ((ν (some i) : ℕ) : ℂ)) from
      funext fun o => by cases o <;> simp, ← ev, w, Polynomial.eval₂_zero])
  have w627172 : Tendsto (fun s : ℂ => s • fun i => ((ν (some i) : ℕ) : ℂ)) (𝓝 0) (l.map u) :=
    ((continuous_id.smul continuous_const).tendsto' (0 : ℂ) 0 (zero_smul ℂ _)).mono_right h2
  obtain ⟨k, w450000, w456038⟩ := w933928 w400965 (a := a) fun p c => by
    filter_upwards [w627172 (image_mem_map ((h1.eventually c).and h5))] with s w
    obtain ⟨y, w223984, y2⟩ := w
    exact ⟨φ y, w223984.1, by rw [ev, ← show u y = s • _ from y2]; exact w223984.2⟩
  refine ⟨_, Polynomial.leadingCoeff_ne_zero.2 w450000, fun b c => (w482369
    (B := P.support.card * (Real.exp B * ((κ + 1) ^ κ : ℕ))) w450000 w456038 (fun j => ?_) b c).imp_right fun w s => (w s).trans ?_⟩
  · obtain ⟨T, t, w⟩ := co k j
    rw [w]
    refine ⟨IsIntegral.sum _ fun μ _ => (h4 μ).1.mul (isIntegral_natCast _), fun s => ?_⟩
    rw [map_sum]
    refine ((norm_sum_le _ _).trans (sum_le_card_nsmul _ _ (Real.exp B * ((κ + 1) ^ κ : ℕ)) fun μ m => ?_)).trans
      ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_card t)) (by positivity)))
    rw [_root_.map_mul, map_natCast, norm_mul, Complex.norm_natCast]
    refine mul_le_mul ((h4 μ).2 s) (Nat.cast_le.2 ?_) (Nat.cast_nonneg _) (Real.exp_pos B).le
    have := w242273 h3 (t m)
    rw [Fintype.sum_option] at this
    refine le_trans ?_ (Nat.pow_le_pow_right κ.succ_pos ((Nat.le_add_left _ _).trans this))
    rw [← prod_pow_eq_pow_sum]
    exact prod_le_prod' fun i _ => Nat.pow_le_pow_left (ν (some i)).2.le _
  have N := w919638 h3
  rw [Fintype.card_option, Fintype.card_fin] at N
  have := (Nat.cast_le.2 (w861536 N)).trans (w089393 ((κ + 2) ^ (e + 4)))
  rw [Nat.cast_pow (κ + 2), Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at this
  rw [Real.exp_add, mul_left_comm _ (Real.exp B), mul_left_comm _ (Real.exp B)]
  exact mul_le_mul_of_nonneg_left this (Real.exp_pos B).le⟩

end w581521.w209888.w119390
