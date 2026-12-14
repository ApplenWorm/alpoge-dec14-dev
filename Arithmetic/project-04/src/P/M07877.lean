import P.M39456
import P.M89315

namespace E291425
open MvPolynomial NumberField Height
noncomputable section
variable {K : Type} [Field K] [NumberField K]

def w225675 (w : FinitePlace K) : ℝ := (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
def v296260 (T : Finset (FinitePlace K)) : ℝ := ∑ w ∈ T, Real.log (w225675 w)

theorem w469043 (w : FinitePlace K) (x : K) : w x = (WithZeroMulInt.toNNReal
    (NumberField.HeightOneSpectrum.absNorm_ne_zero w.maximalIdeal) (w.maximalIdeal.valuation K x) : ℝ) :=
  (w.norm_embedding_eq x).symm.trans (FinitePlace.norm_embedding' _ x)
theorem w532659 (w : FinitePlace K) {x y : K} : w x ≤ w y ↔ w.maximalIdeal.valuation K x ≤ w.maximalIdeal.valuation K y := by
  rw [w469043, w469043, NNReal.coe_le_coe]
  exact (WithZeroMulInt.toNNReal_strictMono (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)).le_iff_le

theorem w763459 (w : FinitePlace K) : 1 < w225675 w := by
  unfold w225675; exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
theorem w179779 (w : FinitePlace K) {x : K} (h : w x < 1) : w x ≤ (w225675 w)⁻¹ := by
  have n1 := w763459 w
  rcases eq_or_ne x 0 with rfl | hx
  · rw [map_zero]; positivity
  obtain ⟨k, hk⟩ : ∃ k : ℤ, w x = w225675 w ^ k := ⟨_, (w469043 w x).trans
    ((congrArg _ (WithZeroMulInt.toNNReal_neg_apply _ ((Valuation.ne_zero_iff _).2 hx))).trans (NNReal.coe_zpow _ _))⟩
  rw [hk] at h ⊢
  rw [← zpow_neg_one]
  exact zpow_le_zpow_right₀ n1.le (by have := (zpow_lt_one_iff_right₀ n1).1 h; omega)
theorem w909724 (w : FinitePlace K) {x y : K} (h : w x < w y) : w x ≤ (w225675 w)⁻¹ ^ 1 * w y := by
  have w253539 := (apply_nonneg w x).trans_lt h
  rw [pow_one, ← div_le_iff₀ w253539, ← map_div₀]
  exact w179779 w (by rwa [map_div₀, div_lt_one w253539])
theorem w009076 (T : Finset (FinitePlace K)) : 0 ≤ v296260 T := Finset.sum_nonneg fun w _ => Real.log_nonneg (w763459 w).le
theorem w599539 {T T' : Finset (FinitePlace K)} (h : T ⊆ T') : v296260 T ≤ v296260 T' := 
  Finset.sum_le_sum_of_subset_of_nonneg h fun w _ _ => Real.log_nonneg (w763459 w).le
theorem w815679 {ι : Type} (s : Finset ι) (T : Finset (FinitePlace K)) (p : ι → FinitePlace K → Prop)
    (b : ι → ℝ) (h : ∀ w ∈ T, ∃ i ∈ s, p i w) (hb : ∀ i ∈ s, ∀ T' ⊆ T, (∀ w ∈ T', p i w) → v296260 T' ≤ b i) :
    v296260 T ≤ ∑ i ∈ s, b i := by
  classical
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [Finset.eq_empty_of_forall_notMem fun w hw => (h w hw).elim fun i _ => isEmptyElim i, Finset.eq_empty_of_isEmpty s]; simp [v296260]
  choose! f f1 f2 using h
  rw [v296260, ← Finset.sum_fiberwise_of_maps_to f1]
  exact Finset.sum_le_sum fun i hi => hb i hi _ (Finset.filter_subset _ _) fun w hw =>
    (Finset.mem_filter.1 hw).2 ▸ f2 w (Finset.mem_filter.1 hw).1
theorem w694172 {x : K} (hx : x ≠ 0) : {w : FinitePlace K | w x ≠ 1}.Finite := FinitePlace.hasFiniteMulSupport hx

theorem w312047 {ι : Type} [Fintype ι] (z : ι → K) (i : ι) (hi : z i ≠ 0) (M : ℕ) (T : Finset (FinitePlace K))
    (h : ∀ w ∈ T, ∃ j, w (z i) ≤ (w225675 w)⁻¹ ^ M * w (z j)) : M * v296260 T ≤ logHeight z := by
  classical
  rw [← logHeight_smul_eq_logHeight z (inv_ne_zero hi)]
  have w223984 : ((z i)⁻¹ • z) i = 1 := inv_mul_cancel₀ hi
  replace h : ∀ w ∈ T, ∃ j, w225675 w ^ M ≤ w (((z i)⁻¹ • z) j) := fun w hw => (h w hw).imp fun j h => by
    rw [inv_pow, le_inv_mul_iff₀ (pow_pos (one_pos.trans (w763459 w)) M)] at h
    rwa [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, le_inv_mul_iff₀ (FinitePlace.pos_iff.2 hi), mul_comm]
  generalize (z i)⁻¹ • z = y at *
  have : Nonempty ι := ⟨i⟩
  have g1 : ∀ w : FinitePlace K, 1 ≤ ⨆ j, w (y j) := fun w => Finite.le_ciSup_of_le i (by rw [w223984, map_one])
  have g2 : 1 ≤ ∏ v : InfinitePlace K, (⨆ j, v (y j)) ^ v.mult := Finset.prod_induction _ (1 ≤ ·)
    (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun v _ => one_le_pow₀ (Finite.le_ciSup_of_le i (by rw [w223984, map_one]))
  have fin : (Function.mulSupport fun w : FinitePlace K => ⨆ j, w (y j)).Finite :=
    (Set.finite_iUnion fun j : {j // y j ≠ 0} => w694172 j.2).subset fun w hw => not_not.1 fun e =>
      hw (le_antisymm (ciSup_le fun j => by
        by_cases w253539 : y j = 0
        · rw [w253539, map_zero]; exact zero_le_one
        · exact (not_not.1 fun e' => e (Set.mem_iUnion.2 ⟨⟨j, w253539⟩, e'⟩) : w (y j) = 1).le) (g1 w))
  rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq fun e => one_ne_zero (w223984.symm.trans (congrFun e i)),
    finprod_eq_prod_of_mulSupport_subset _ (s := T ∪ fin.toFinset) fun w hw => Finset.mem_union_right _ (fin.mem_toFinset.2 hw),
    Real.log_mul (one_pos.trans_le g2).ne' (Finset.prod_ne_zero_iff.2 fun w _ => (one_pos.trans_le (g1 w)).ne'),
    Real.log_prod fun w _ => (one_pos.trans_le (g1 w)).ne', v296260, Finset.mul_sum]
  refine le_add_of_nonneg_of_le (Real.log_nonneg g2) ((Finset.sum_le_sum fun w hw => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun w _ _ => Real.log_nonneg (g1 w)))
  rw [← Real.log_pow]
  exact (h w hw).elim fun j h => Real.log_le_log (pow_pos (one_pos.trans (w763459 w)) M) (Finite.le_ciSup_of_le j h)
theorem w235404 {x : K} (hx : x ≠ 0) (M : ℕ) (T : Finset (FinitePlace K))
    (h : ∀ w ∈ T, w x ≤ (w225675 w)⁻¹ ^ M) : M * v296260 T ≤ logHeight₁ x := 
  logHeight₁_eq_logHeight x ▸ w312047 ![x, 1] 0 hx M T fun w hw => ⟨1, by simpa using h w hw⟩
theorem w460293 (x : K) (T : Finset (FinitePlace K)) (h : ∀ w ∈ T, 1 < w x) : v296260 T ≤ logHeight₁ x := by
  simpa [logHeight₁_eq_logHeight] using w312047 ![x, 1] 1 one_ne_zero 1 T fun w hw =>
    ⟨0, w909724 w (show w 1 < w x by rw [map_one]; exact h w hw)⟩
theorem w950628 {ι : Type} [Fintype ι] {A : MvPolynomial ι K} {m : ℕ} (hA : A.IsHomogeneous m) : ∃ C : ℝ,
    ∀ x : ι → K, eval x A ≠ 0 → ∀ T : Finset (FinitePlace K), (∀ w ∈ T, ∃ j, w (eval x A) < w (x j) ^ m) →
      v296260 T ≤ m * logHeight x + C := by
  obtain ⟨C, hC⟩ := logHeight_eval_le' (K := K) (p := fun o : Option ι => o.elim A fun j => X j ^ m)
    (Option.rec hA fun j => isHomogeneous_X_pow j m)
  refine ⟨C, fun x hx T h => ?_⟩
  have := (w312047 _ none hx 1 T fun w hw => (h w hw).elim fun j h => ⟨some j, w909724 w (by simpa using h)⟩).trans (hC x)
  rwa [Nat.cast_one, one_mul, add_comm] at this
theorem w994414 {n : ℕ} : ∃ C : ℝ, ∀ (a : Fin (n + 1) → K) (u : K), a ≠ 0 → ∑ i, a i * u ^ (i : ℕ) = 0 →
    logHeight₁ u ≤ logHeight a + C := by
  induction n with
  | zero => exact ⟨0, fun a u h e => (h (_root_.funext (Fin.forall_fin_one.2 (by simpa using e)))).elim⟩
  | succ n ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨C1, h1⟩ := logHeight_eval_le' (K := K) (N := 1) (p := (![-∑ i : Fin (n + 1), X (i.castSucc, i), X (Fin.last _, 0)] :
      Fin 2 → MvPolynomial (Fin (n + 2) × Fin (n + 1)) K)) (Fin.forall_fin_two.2
        ⟨(IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X _ _).neg, isHomogeneous_X _ _⟩)
    obtain ⟨w171972, h2⟩ := logHeight_eval_le' (K := K) (N := n) (p := fun j : Fin (n + 1) =>
      (X 0 ^ (j : ℕ) * X 1 ^ (n - j) : MvPolynomial (Fin 2) K)) fun j => by
        have := (isHomogeneous_X_pow (R := K) (0 : Fin 2) j).mul (isHomogeneous_X_pow 1 (n - j))
        rwa [Nat.add_sub_cancel' (Nat.lt_succ_iff.1 j.2)] at this
    refine ⟨max C (C1 + w171972), fun a u a0 e => ?_⟩
    rw [Fin.sum_univ_castSucc] at e
    simp only [Fin.val_castSucc, Fin.val_last] at e
    by_cases h : a (Fin.last _) = 0
    · exact (hC (a ∘ Fin.castSucc) u (fun e => a0 (funext (Fin.lastCases h (congrFun e)))) (by simpa [h] using e)).trans
        (add_le_add (logHeight_comp_le _ _) (le_max_left _ _))
    have w456038 := h1 fun q => a q.1 * u ^ (q.2 : ℕ)
    have w475049 := h2 ![u, 1]
    rw [logHeight_fun_mul_eq a0 (y := fun j : Fin (n + 1) => u ^ (j : ℕ)) fun e => one_ne_zero ((pow_zero u).symm.trans (congrFun e 0))] at w456038
    replace w456038 := (congrArg logHeight (show a (Fin.last _) • ![u ^ (n + 1), 1] = _ from funext
      (Fin.forall_fin_two.2 ⟨by simpa using eq_neg_of_add_eq_zero_right e, by simp⟩))).trans_le w456038
    rw [logHeight_smul_eq_logHeight _ h, ← logHeight₁_eq_logHeight, logHeight₁_pow] at w456038
    simp only [map_mul, map_pow, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow, mul_one,
      ← logHeight₁_eq_logHeight] at w475049
    push_cast at w456038
    linarith [le_max_right C (C1 + w171972)]
theorem w379817 (p : Polynomial K) : ∃ C : ℝ, ∀ x : K, logHeight₁ (p.eval x) ≤ p.natDegree * logHeight₁ x + C := by
  obtain ⟨C, h⟩ := logHeight_eval_le' (K := K) (p := ![p.homogenize p.natDegree, X 1 ^ p.natDegree])
    (Fin.forall_fin_two.2 ⟨p.isHomogeneous_homogenize, isHomogeneous_X_pow _ _⟩)
  refine ⟨C, fun x => ?_⟩
  rw [logHeight₁_eq_logHeight, logHeight₁_eq_logHeight, add_comm]
  refine le_of_eq_of_le (congrArg logHeight (funext (Fin.forall_fin_two.2 ⟨?_, by simp⟩))) (h ![x, 1])
  simpa using (Polynomial.eval_homogenize le_rfl ![x, 1] one_ne_zero).symm
theorem w084624 {ι : Type} [Fintype ι] (x : ι → K) {j : ι} (hj : x j ≠ 0) :
    logHeight x ≤ ∑ i, logHeight₁ (x i / x j) := by
  classical
  simp only [logHeight₁_eq_logHeight]
  rw [← logHeight_fun_prod_eq (x := fun a => ![x a / x j, 1]) fun a e => one_ne_zero (congrFun e 1),
    ← logHeight_smul_eq_logHeight x (inv_ne_zero hj)]
  refine le_of_eq_of_le (congrArg logHeight (funext fun i => ?_)) (logHeight_comp_le (fun i a => if a = i then 0 else 1) _)
  rw [Function.comp_apply, Finset.prod_eq_single i (fun a _ h => by simp [h]) (by simp)]
  simp [div_eq_inv_mul]
theorem w670958 {ι : Type} [Fintype ι] (x : ι → K) (i j : ι) : logHeight₁ (x i / x j) ≤ logHeight x := by
  rw [logHeight₁_div_eq_logHeight, show ![x i, x j] = x ∘ ![i, j] from _root_.funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)]
  exact logHeight_comp_le _ _

theorem w338935 {k σ ι : Type} [Field k] [IsAlgClosed k] [Algebra K k] [Fintype σ] [Fintype ι]
    (G : ι → MvPolynomial σ K) (e : ℕ) (hG : ∀ i, (G i).IsHomogeneous e)
    (h : ∀ y : σ → k, (∀ i, aeval y (G i) = 0) → y = 0) :
    ∃ C : ℝ, ∀ x : σ → K, |logHeight (fun i => eval x (G i)) - e * logHeight x| ≤ C := by
  obtain ⟨M, q, w087246, w105579⟩ := v560693 (fun i => map (algebraMap K k) (G i)) e (fun i => (hG i).map _)
    fun y hy => h y fun i => by rw [aeval_def, ← eval_map]; exact hy i
  obtain ⟨π, hπ⟩ := (Algebra.linearMap K k).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap K k).injective)
  have w553975 : ∀ a b, π (a * algebraMap K k b) = π a * b := fun a b => by rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  obtain ⟨C1, h1⟩ := logHeight_eval_le' hG
  obtain ⟨w171972, h2⟩ := logHeight_eval_ge' (N := e) (q := fun a : σ × ι => ∑ α ∈ (q a.1 a.2).support, monomial α (π ((q a.1 a.2).coeff α)))
    fun a => IsHomogeneous.sum _ _ _ fun α hα => isHomogeneous_monomial _
      (not_not.1 fun e => mem_support_iff.1 hα ((w087246 a.1 a.2).coeff_eq_zero e))
  refine ⟨max C1 (-w171972), fun x => abs_le.2 ⟨?_, by linarith [h1 x, le_max_left C1 (-w171972)]⟩⟩
  suffices w171972 + e * logHeight x ≤ logHeight fun i => eval x (G i) by linarith [le_max_right C1 (-w171972)]
  refine h2 G fun s => ?_
  have := congrArg (fun P => π (eval (algebraMap K k ∘ x) P)) (w105579 s)
  simp only [map_sum, map_mul, ← map_eval, w553975, eval_pow, eval_X, Function.comp_apply, ← map_pow (algebraMap K k)] at this
  refine Eq.trans (Finset.sum_congr rfl fun i _ => congrArg (· * _) ?_) (this.trans (LinearMap.congr_fun hπ _))
  rw [eval_eq' (algebraMap K k ∘ x), map_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, ← w553975, map_prod]
  simp only [map_pow, Function.comp_apply]

theorem w641568 {σ : Type} [Fintype σ] (x : ℕ → σ → K) (d : ℕ) (hd : 2 ≤ d) (C : ℝ)
    (h : ∀ n, |logHeight (x (n + 1)) - d * logHeight (x n)| ≤ C)
    (hx : ∀ m n, m ≠ n → ∀ c : K, x m ≠ c • x n) :
    ∃ a b : ℝ, 0 < a ∧ (∀ n, logHeight (x n) ≤ b * d ^ n) ∧ ∀ᶠ n in Filter.atTop, a * d ^ n ≤ logHeight (x n) := by
  have C0 : 0 ≤ C := (abs_nonneg _).trans (h 0)
  have d2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨m, hm⟩ : ∃ m, C < logHeight (x m) := not_forall_not.1 fun e => by
    choose j hj using fun n => Function.ne_iff.1 (hx n (n + 1) (by omega) 0)
    simp only [Pi.smul_apply, smul_eq_mul, zero_mul] at hj
    refine Set.infinite_of_injective_forall_mem (f := fun n i => x n i / x n (j n)) (s := {f | ∀ i, f i ∈ {a | logHeight₁ a ≤ C}}) (fun a b e => not_not.1 fun ne =>
      hx a b ne (x a (j a) / x b (j b)) (funext fun i => ?_)) (fun n i => (w670958 (x n) i (j n)).trans (not_lt.1 (e n)))
        (Set.Finite.pi' fun _ => Northcott.finite_le (h := logHeight₁ (K := K)) C)
    rw [(div_eq_iff (hj a)).1 (congrFun e i), Pi.smul_apply, smul_eq_mul]; ring
  have up : ∀ n, logHeight (x n) + C ≤ (logHeight (x 0) + C) * d ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mul_assoc]; nlinarith [(abs_le.1 (h n)).2]
  have lo : ∀ n, (logHeight (x m) - C) * d ^ n ≤ logHeight (x (m + n)) - C := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mul_assoc, ← add_assoc]; nlinarith [(abs_le.1 (h (m + n))).1]
  refine ⟨(logHeight (x m) - C) / d ^ m, _, div_pos (sub_pos.2 hm) (by positivity), fun n => (le_add_of_nonneg_right C0).trans (up n),
    Filter.eventually_atTop.2 ⟨m, fun n hn => ?_⟩⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  linarith [lo n]

section Prime
variable {σ R S : Type} [Fintype σ] [DecidableEq σ] [CommRing R] [CommRing S]

theorem w397782 {F : σ → MvPolynomial σ R} {d : ℕ} (hF : ∀ i, (F i).IsHomogeneous d) :
    (Matrix.of fun i j => pderiv j (F i)).det.IsHomogeneous (Fintype.card σ * (d - 1)) := by
  rw [Matrix.det_apply']
  refine IsHomogeneous.sum _ _ _ fun s _ => ?_
  simpa using (IsHomogeneous.prod Finset.univ (fun i => pderiv i (F (s i))) (fun _ => d - 1) fun i _ => (hF _).pderiv).C_mul
    ((Equiv.Perm.sign s : ℤ) : R)

theorem w314033 (f : R →+* S) (F : σ → MvPolynomial σ R) (y : σ → R) : f (eval y (Matrix.of fun i j => pderiv j (F i)).det) =
    eval (f ∘ y) (Matrix.of fun i j => pderiv j (map f (F i))).det := by
  rw [map_eval, RingHom.map_det (map f)]
  exact congrArg (fun M : Matrix σ σ (MvPolynomial σ S) => eval (f ∘ y) M.det) (Matrix.ext fun i j => pderiv_map.symm)

theorem w186485 {κ : Type} [Field κ] {F : σ → MvPolynomial σ κ} {d π : ℕ} (hF : ∀ i, (F i).IsHomogeneous d) (y : ℕ → σ → κ)
    (hy : ∀ n i, y (n + 1) i = eval (y n) (F i)) (w837908 : 0 < π) (w253539 : y 0 ≠ 0)
    (w513829 : ∀ j < π, y j ≠ 0 → eval (y j) (Matrix.of fun i j => pderiv j (F i)).det ≠ 0) (c : κ) (hc : y π = c • y 0) (n : ℕ) :
    eval (y n) (Matrix.of fun i j => pderiv j (F i)).det ≠ 0 := by
  have nz : ∀ j ≤ π, y j ≠ 0 := fun j => by
    induction j with
    | zero => exact fun _ => w253539
    | succ j ih =>
      intro h e
      have a := ih (Nat.le_of_succ_le h)
      have b := w513829 j h a
      rw [RingHom.map_det] at b
      refine a (Matrix.eq_zero_of_mulVec_eq_zero b (funext fun i => ?_))
      have := congrArg (eval (y j)) (hF i).sum_X_mul_pderiv
      rw [map_nsmul, ← hy, e, Pi.zero_apply, smul_zero, map_sum] at this
      exact Eq.trans (Finset.sum_congr rfl fun k _ => by rw [map_mul, eval_X, mul_comm]; rfl) this
  have c0 : c ≠ 0 := fun e => nz π le_rfl (by rw [hc, e, zero_smul])
  have sh : ∀ n, y (π + n) = c ^ d ^ n • y n := fun n => by
    induction n with
    | zero => simpa using hc
    | succ n ih =>
      funext i
      rw [← add_assoc, hy, ih, Pi.smul_apply, hy, pow_succ, pow_mul]
      exact w399216 (hF i) _ _
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  rcases lt_or_ge n π with h | h
  · exact w513829 n h (nz n h.le)
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [sh]
    exact (w399216 (w397782 hF) _ _).trans_ne (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ c0)) (ih n (by omega)))

variable {w : FinitePlace K} [Algebra R K] (w573381 : (w.maximalIdeal.valuation K).Integers R)
include w573381

theorem w837359 {a b : R} : a ∣ b ↔ w (algebraMap R K b) ≤ w (algebraMap R K a) := w573381.dvd_iff_le.trans (w532659 w).symm
theorem w370224 {a : R} : IsUnit a ↔ 1 ≤ w (algebraMap R K a) := by rw [isUnit_iff_dvd_one, w837359 w573381, map_one, map_one]
theorem w694942 {x : K} (h : w x ≤ 1) : ∃ a, algebraMap R K a = x :=
  w573381.exists_of_le_one (((w532659 w).1 (h.trans_eq (map_one w).symm)).trans_eq (map_one _))
theorem w482398 {τ : Type} {A : MvPolynomial τ K} (h : ∀ α, w (A.coeff α) ≤ 1) : ∃ A', map (algebraMap R K) A' = A :=
  mem_range_map_iff_coeffs_subset.2 fun _ hc => (mem_coeffs_iff.1 hc).elim fun α e => w694942 w573381 (e.2 ▸ h α)

theorem w431229 {m : ℕ} (hm : m ≠ 0) : Finite (R ⧸ Ideal.span {(m : R)}) := by
  have := Ideal.finiteQuotientOfFreeOfNeBot (Ideal.span {(m : 𝓞 K)}) (by simpa using hm)
  choose f hf using fun a : 𝓞 K => w573381.exists_of_le_one (r := algebraMap (𝓞 K) K a) (w.maximalIdeal.valuation_le_one (K := K) a)
  refine Finite.of_surjective (fun q : 𝓞 K ⧸ Ideal.span {(m : 𝓞 K)} => Ideal.Quotient.mk _ (f q.out)) fun y => ?_
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨a, ha⟩ := w.maximalIdeal.exists_valuation_sub_lt_of_integer (w573381.map_le_one y)
    (Units.mk0 _ ((w.maximalIdeal.valuation K).ne_zero_iff.2 (Nat.cast_ne_zero.2 hm)))
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (Ideal.Quotient.mk_out (Ideal.Quotient.mk (Ideal.span {(m : 𝓞 K)}) a)))
  refine ⟨Ideal.Quotient.mk _ a, Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (w573381.dvd_iff_le.2 ?_))⟩
  rw [map_sub, hf, eq_add_of_sub_eq hc, map_add, map_mul, add_sub_assoc, map_natCast, map_natCast]
  exact Valuation.map_add_le _ ((map_mul _ _ _).trans_le (mul_le_of_le_one_right' (w.maximalIdeal.valuation_le_one c))) ha.le

theorem w850850 [IsLocalRing R] (F : σ → MvPolynomial σ R) (x : ℕ → σ → R) (hx : ∀ n i, x (n + 1) i = eval (x n) (F i))
    (w513829 : ∀ n, IsUnit (eval (x n) (Matrix.of fun i j => pderiv j (F i)).det)) (H : MvPolynomial σ R) : w612598 {n | eval (x n) H = 0} := by
  have := w573381.hom_inj.isDomain
  have := (algebraMap R K).charZero
  obtain ⟨p, _⟩ := CharP.exists (IsLocalRing.ResidueField R)
  have u : ∀ n : ℕ, IsUnit (n : R) ↔ ¬ p ∣ n := fun n => by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_natCast, Ne, CharP.cast_eq_zero_iff _ p]
  have hp : p.Prime := (CharP.char_is_prime_or_zero (IsLocalRing.ResidueField R) p).resolve_right fun e => by
    have a := (FinitePlace.norm_lt_one_iff_mem K w.maximalIdeal _).2 (Ideal.absNorm_mem _)
    have b := NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
    have c := (w370224 w573381).1 ((u (Ideal.absNorm w.maximalIdeal.asIdeal)).2 (by rw [e, zero_dvd_iff]; omega))
    rw [w.norm_embedding_eq, map_natCast] at a
    rw [map_natCast] at c
    exact a.not_ge c
  refine w888341 p hp (fun n => (u n).2) (Nat.cast_pow (α := R) p 4 ▸ w431229 w573381 (pow_ne_zero 4 hp.ne_zero))
    (fun a h => not_not.1 fun a0 => ?_) F x hx w513829 H
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (FinitePlace.pos_iff (w := w).2 ((map_ne_zero_iff _ w573381.hom_inj).2 a0))
    (not_le.1 (mt (w370224 w573381).2 fun e => (u p).1 e dvd_rfl))
  exact hj.not_ge (((w837359 w573381).1 (h j)).trans_eq (by rw [map_pow, map_pow]))
end Prime

theorem w740073 {σ : Type} [Fintype σ] [DecidableEq σ] (F : σ → MvPolynomial σ K) (d : ℕ) (hd : 0 < d)
    (hF : ∀ i, (F i).IsHomogeneous d) (x : ℕ → σ → K) (hx : ∀ n i, x (n + 1) i = eval (x n) (F i))
    (w : FinitePlace K) (hw : w (d : K) = 1) (hc : ∀ i α, w ((F i).coeff α) ≤ 1) {m n : ℕ} (hmn : m < n) (b : σ)
    (hm : x m b ≠ 0) (hn : x n b ≠ 0) (hint : ∀ i, w (x m i / x m b) ≤ 1)
    (hcong : ∀ i, w (x n i / x n b - x m i / x m b) < 1)
    (w513829 : ∀ j, m ≤ j → j < n → ∀ i, w (x j i) ^ (Fintype.card σ * (d - 1)) ≤
      w (eval (x j) (Matrix.of fun i j => pderiv j (F i)).det))
    {A : MvPolynomial σ K} {r : ℕ} (hA : A.IsHomogeneous r) : w612598 {n | eval (x n) A = 0} := by
  obtain ⟨R, _, _, _, w573381⟩ : ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (_ : Algebra R K), (w.maximalIdeal.valuation K).Integers R :=
    ⟨_, _, inferInstance, _, Valuation.valuationSubring.integers _⟩
  choose F' hF' using fun i => w482398 w573381 (hc i)
  obtain rfl : F = fun i => map (algebraMap R K) (F' i) := funext fun i => (hF' i).symm
  choose Y hY using fun i => w694942 w573381 (hint i)
  choose e he using fun i => w694942 w573381 (hcong i).le
  obtain ⟨y, w253539, w660904⟩ : ∃ y : ℕ → σ → R, y 0 = Y ∧ ∀ j i, y (j + 1) i = eval (y j) (F' i) :=
    ⟨fun j => Nat.rec Y (fun _ z i => eval z (F' i)) j, rfl, fun _ _ => rfl⟩
  have sc : ∀ j, ∃ c ≠ (0 : K), algebraMap R K ∘ y j = c • x (m + j) := fun j => by
    induction j with
    | zero => exact ⟨_, inv_ne_zero hm, funext fun i => by rw [w253539]; exact (hY i).trans (div_eq_inv_mul _ _)⟩
    | succ j ih =>
      obtain ⟨c, c0, h⟩ := ih
      refine ⟨c ^ d, pow_ne_zero _ c0, funext fun i => ?_⟩
      rw [Function.comp_apply, w660904, map_eval, h, Pi.smul_apply, ← add_assoc, hx]
      exact w399216 (hF i) _ _
  choose c c0 sc using sc
  obtain ⟨a, a0, ha⟩ : ∃ a ≠ (0 : K), ∀ α, w ((C a * A).coeff α) ≤ 1 := by
    rcases eq_or_ne A 0 with rfl | w160042
    · exact ⟨1, one_ne_zero, by simp⟩
    obtain ⟨β, w747348, w583709⟩ := A.support.exists_max_image (fun α => w (A.coeff α)) (support_nonempty.2 w160042)
    refine ⟨_, inv_ne_zero (mem_support_iff.1 w747348), fun α => ?_⟩
    rw [coeff_C_mul, map_mul, map_inv₀, inv_mul_le_one₀ (FinitePlace.pos_iff.2 (mem_support_iff.1 w747348))]
    by_cases h : α ∈ A.support
    · exact w583709 α h
    · rw [notMem_support_iff.1 h, map_zero]; exact apply_nonneg _ _
  obtain ⟨A', hA'⟩ := w482398 w573381 ha
  obtain ⟨π, rfl⟩ := Nat.exists_eq_add_of_le hmn.le
  have w093081 : ∀ i, y π i = y π b * (Y i + e i) := fun i => w573381.hom_inj (by
    rw [map_mul, map_add, hY, he, add_sub_cancel, show algebraMap R K (y π i) = c π * _ from congrFun (sc π) i,
      show algebraMap R K (y π b) = c π * _ from congrFun (sc π) b, mul_assoc, mul_div_cancel₀ _ hn])
  refine w612598.w580368 m ((congrArg w612598 (Set.ext fun j => ?_)).mp (w850850 w573381 F' y w660904 (fun j =>
    (IsLocalRing.residue_ne_zero_iff_isUnit _).1 ((w314033 _ _ _).trans_ne (w186485 (π := π)
      (fun i => ((hF i).of_map w573381.hom_inj).map _) (fun j => IsLocalRing.residue R ∘ y j) (fun j i => ?_) (by omega) (fun h => ?_)
        (fun j hj h => ?_) (IsLocalRing.residue R (y π b)) (funext fun i => ?_) j))) A'))
  · change eval (y j) A' = 0 ↔ eval (x (m + j)) A = 0
    rw [← map_eq_zero_iff _ w573381.hom_inj, map_eval, hA', sc, map_mul, eval_C, mul_eq_zero_iff_left a0,
      show eval (c j • x (m + j)) A = c j ^ r * eval (x (m + j)) A from w399216 hA _ _, mul_eq_zero_iff_left (pow_ne_zero _ (c0 j))]
  · rw [Function.comp_apply, w660904, map_eval]
  · exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 ((w370224 w573381).2 (by rw [w253539, hY, div_self hm, map_one])) (congrFun h b)
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    have u := (w370224 w573381).1 ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 hi)
    rw [show algebraMap R K (y j i) = c j * _ from congrFun (sc j) i, map_mul] at u
    rw [← w314033, IsLocalRing.residue_ne_zero_iff_isUnit, w370224 w573381, w314033, sc]
    refine le_of_le_of_eq ?_ (congrArg w (w399216 (w397782 hF) _ _).symm)
    rw [map_mul, map_pow]
    exact (one_le_pow₀ u).trans ((mul_pow _ _ _).trans_le (mul_le_mul_of_nonneg_left (w513829 _ (by omega) (by omega) i)
      (pow_nonneg (apply_nonneg _ _) _)))
  · have z : IsLocalRing.residue R (e i) = 0 := not_not.1 fun h =>
      (hcong i).not_ge (he i ▸ (w370224 w573381).1 ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 h))
    rw [Function.comp_apply, w093081, map_mul, map_add, z, add_zero, w253539]; rfl

def w488205 : Prop := ∀ (K : Type) [Field K] [NumberField K] (C : Finset K), ∀ ε > (0 : ℝ), ∃ c : ℝ, ∀ x : K, x ∉ C →
  ∃ T : Finset (FinitePlace K), ((C.card : ℝ) - 2 - ε) * logHeight₁ x ≤ v296260 T + c ∧ ∀ w ∈ T, ∃ a ∈ C, w (x - a) < 1

def w897742 : Prop := ∀ H : w704041 ℚ 2, w042895 H → Squarefree H → ∃ G : w704041 ℚ 2, w042895 G ∧
  ∀ (K : Type) [Field K] [NumberField K], ∃ c : ℝ, ∀ x : Fin 3 → K, x 0 = 1 → aeval x G ≠ 0 →
    ∀ T : Finset (FinitePlace K), (∀ w ∈ T, w (aeval x H) ≤ (w225675 w)⁻¹ ^ 2) → v296260 T ≤ 9 * logHeight x + c

end
end E291425
