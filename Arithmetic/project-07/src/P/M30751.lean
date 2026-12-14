module
public import P.M33308

@[expose] public section

noncomputable section

namespace w387988

namespace w218170

open NumberField Height Real Module MvPolynomial w552837 w439130.V.w618655 AdmissibleAbsValues

variable {K : Type} [Field K]

private lemma w799126 (v : AbsoluteValue K ℝ) (k : ℤ) : v (k : K) ≤ k.natAbs := by
  have w083233 : ∀ m : ℕ, v (m : K) ≤ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      push_cast
      calc v ((m : K) + 1) ≤ v (m : K) + v 1 := v.add_le _ _
        _ ≤ m + 1 := by rw [map_one]; linarith
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simpa using w083233 m
  · simpa [map_neg_eq_map] using w083233 m

private lemma w459181 {κ : Type} [Fintype κ] (v : AbsoluteValue K ℝ) {b : ℕ}
    {Q : MvPolynomial κ ℤ} (hQ : Q.totalDegree ≤ b) {s : κ →₀ ℕ} (hs : s ∈ Q.support)
    (z : κ → K) : v (∏ i ∈ s.support, z i ^ s i) ≤ ∏ c, max (v (z c)) 1 ^ b := by
  classical
  have w795580 : ∀ i, s i ≤ b := by
    intro i
    refine le_trans ?_ ((le_totalDegree hs).trans hQ)
    by_cases hi : i ∈ s.support
    · exact Finset.single_le_sum (f := fun j => s j) (fun _ _ => Nat.zero_le _) hi
    · simp [Finsupp.notMem_support_iff.mp hi]
  rw [map_prod]
  calc ∏ i ∈ s.support, v (z i ^ s i) ≤ ∏ i ∈ s.support, max (v (z i)) 1 ^ b := by
        refine Finset.prod_le_prod₀ (fun i _ => v.nonneg _) fun i _ => ?_
        rw [map_pow]
        calc v (z i) ^ s i ≤ max (v (z i)) 1 ^ s i :=
              pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _
          _ ≤ max (v (z i)) 1 ^ b := pow_le_pow_right₀ (le_max_right _ _) (w795580 i)
    _ ≤ ∏ c, max (v (z c)) 1 ^ b := by
        rw [← Finset.prod_sdiff (Finset.subset_univ s.support)]
        exact le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ => by positivity)
          (Finset.one_le_prod₀ fun _ _ => one_le_pow₀ (le_max_right _ _))

private lemma w908925 {κ : Type} [Fintype κ] (v : AbsoluteValue K ℝ) {b : ℕ}
    {Q : MvPolynomial κ ℤ} (hQ : v992012 b Q) (z : κ → K) :
    v (aeval z Q) ≤ 2 ^ b * ∏ c, max (v (z c)) 1 ^ b := by
  rw [aeval_def, eval₂_eq]
  calc v (∑ s ∈ Q.support, algebraMap ℤ K (Q.coeff s) * ∏ i ∈ s.support, z i ^ s i)
      ≤ ∑ s ∈ Q.support, v (algebraMap ℤ K (Q.coeff s) * ∏ i ∈ s.support, z i ^ s i) :=
        v.sum_le _ _
    _ ≤ ∑ s ∈ Q.support, ((Q.coeff s).natAbs : ℝ) * ∏ c, max (v (z c)) 1 ^ b := by
        refine Finset.sum_le_sum fun s hs => ?_
        rw [map_mul, eq_intCast]
        exact mul_le_mul (w799126 v _) (w459181 v hQ.1 hs z) (v.nonneg _)
          (by positivity)
    _ = ((∑ s ∈ Q.support, (Q.coeff s).natAbs : ℕ) : ℝ) * ∏ c, max (v (z c)) 1 ^ b := by
        rw [← Finset.sum_mul]
        push_cast
        rfl
    _ ≤ 2 ^ b * ∏ c, max (v (z c)) 1 ^ b := by
        gcongr
        exact_mod_cast hQ.2

private lemma w843095 {κ : Type} [Fintype κ] {v : AbsoluteValue K ℝ}
    (w573381 : IsNonarchimedean v) {b : ℕ} {Q : MvPolynomial κ ℤ} (hQ : Q.totalDegree ≤ b)
    (z : κ → K) : v (aeval z Q) ≤ ∏ c, max (v (z c)) 1 ^ b := by
  rw [aeval_def, eval₂_eq]
  rcases Q.support.eq_empty_or_nonempty with h | h
  · rw [h, Finset.sum_empty, map_zero]
    positivity
  refine (w573381.apply_sum_le_sup h).trans (Finset.sup'_le h _ fun s hs => ?_)
  rw [map_mul, eq_intCast]
  calc v (Q.coeff s : K) * v (∏ i ∈ s.support, z i ^ s i)
      ≤ 1 * ∏ c, max (v (z c)) 1 ^ b :=
        mul_le_mul (IsNonarchimedean.apply_intCast_le_one (f := ⇑v) (by simp) (map_one v)
          (fun a => map_neg_eq_map v a) w573381) (w459181 v hQ hs z) (v.nonneg _) zero_le_one
    _ = ∏ c, max (v (z c)) 1 ^ b := one_mul _

private lemma w539347 {n : ℕ} (v : AbsoluteValue K ℝ) (σ : Equiv.Perm (Fin n)) :
    v ((Equiv.Perm.sign σ : ℤ) : K) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private lemma w083482 {n : ℕ} (v : AbsoluteValue K ℝ) (A : Matrix (Fin n) (Fin n) K)
    {B : ℝ} (hA : ∀ i j, v (A i j) ≤ B) : v A.det ≤ n.factorial * B ^ n := by
  rw [Matrix.det_apply']
  calc v (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : K) * ∏ i, A (σ i) i)
      ≤ ∑ σ : Equiv.Perm (Fin n), v (((Equiv.Perm.sign σ : ℤ) : K) * ∏ i, A (σ i) i) :=
        v.sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), B ^ n := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [map_mul, w539347, one_mul, map_prod]
        calc ∏ i, v (A (σ i) i) ≤ ∏ _i : Fin n, B :=
              Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun i _ => hA _ _
          _ = B ^ n := by simp
    _ = n.factorial * B ^ n := by simp [Fintype.card_perm]

private lemma w522681 {n : ℕ} {v : AbsoluteValue K ℝ}
    (w573381 : IsNonarchimedean v) (A : Matrix (Fin n) (Fin n) K) {B : ℝ}
    (hA : ∀ i j, v (A i j) ≤ B) : v A.det ≤ B ^ n := by
  rw [Matrix.det_apply']
  refine (w573381.apply_sum_le_sup Finset.univ_nonempty).trans
    (Finset.sup'_le _ _ fun σ _ => ?_)
  rw [map_mul, w539347, one_mul, map_prod]
  calc ∏ i, v (A (σ i) i) ≤ ∏ _i : Fin n, B :=
        Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun i _ => hA _ _
    _ = B ^ n := by simp

private lemma w924097 {n : ℕ} (v : AbsoluteValue K ℝ) (A : Matrix (Fin n) (Fin n) K)
    (i : Fin n) (e : Fin n → K) (he : ∀ l, v (e l) ≤ 1) {B : ℝ} (hB : 1 ≤ B)
    (hA : ∀ l k, v (A l k) ≤ B) (l k : Fin n) : v (A.updateCol i e l k) ≤ B := by
  rw [Matrix.updateCol_apply]
  split_ifs
  · exact (he l).trans hB
  · exact hA l k

variable [AdmissibleAbsValues K]

private lemma w544780 (x : K) (D : ℕ) :
    (fun v : nonarchAbsVal (K := K) => max (v.val x) 1 ^ D).HasFiniteMulSupport := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Function.HasFiniteMulSupport]
  refine Set.Finite.subset (AdmissibleAbsValues.hasFiniteMulSupport hx) fun v w573381 => ?_
  rw [Function.mem_mulSupport] at w573381 ⊢
  intro h
  apply w573381
  simp [h]

private lemma w727345 {ι : Type} [Finite ι] {y : ι → K} (hy : y ≠ 0) :
    (fun v : nonarchAbsVal (K := K) => ⨆ j, v.val (y j)).HasFiniteMulSupport := by
  obtain ⟨j₀, w095346⟩ := Function.ne_iff.mp hy
  have hfin : (⋃ j : {j // y j ≠ 0},
      Function.mulSupport fun v : nonarchAbsVal (K := K) => v.val (y j)).Finite :=
    Set.finite_iUnion fun j => AdmissibleAbsValues.hasFiniteMulSupport j.prop
  refine hfin.subset fun v w573381 => ?_
  by_contra hnot
  have h1 : ∀ j, y j ≠ 0 → v.val (y j) = 1 := fun j hj => by
    by_contra h
    exact hnot (Set.mem_iUnion.mpr ⟨⟨j, hj⟩, Function.mem_mulSupport.mpr h⟩)
  apply Function.mem_mulSupport.mp w573381
  have : Nonempty ι := ⟨j₀⟩
  refine le_antisymm (ciSup_le fun j => ?_) ?_
  · rcases eq_or_ne (y j) 0 with h | h
    · simp [h]
    · exact (h1 j h).le
  · exact le_ciSup_of_le (Finite.bddAbove_range _) j₀ (h1 j₀ w095346).ge

private lemma w553860 {ι κ : Type} [Finite ι] [Fintype κ] (y : ι → K)
    (z : κ → K) {C : ℝ} (hC : 1 ≤ C) (D : ℕ)
    (w075085 : ∀ v : AbsoluteValue K ℝ, ∀ j, v (y j) ≤ C * ∏ c, max (v (z c)) 1 ^ D)
    (hnon : ∀ v : AbsoluteValue K ℝ, IsNonarchimedean v → ∀ j,
      v (y j) ≤ ∏ c, max (v (z c)) 1 ^ D) :
    mulHeight y ≤ C ^ totalWeight K * ∏ c, mulHeight₁ (z c) ^ D := by
  have hR : 1 ≤ C ^ totalWeight K * ∏ c, mulHeight₁ (z c) ^ D :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC)
      (Finset.one_le_prod₀ fun c _ => one_le_pow₀ (one_le_mulHeight₁ _))
  rcases eq_or_ne y 0 with rfl | hy
  · simpa using hR
  have : Nonempty ι := (Function.ne_iff.mp hy).nonempty
  have w179759 : ∀ c, (fun v : nonarchAbsVal (K := K) => max (v.val (z c)) 1).HasFiniteMulSupport :=
    fun c => by simpa using w544780 (z c) 1
  have w045833 : (fun v : nonarchAbsVal (K := K) =>
      ∏ c, max (v.val (z c)) 1 ^ D).HasFiniteMulSupport :=
    Function.HasFiniteMulSupport.prod (fun c => w544780 (z c) D) _
  have e1 : (archAbsVal.map fun v => C * ∏ c, max (v (z c)) 1 ^ D).prod =
      C ^ totalWeight K * ∏ c, (archAbsVal.map fun v => max (v (z c)) 1).prod ^ D := by
    rw [Multiset.prod_map_mul, Multiset.prod_map_prod]
    simp [Multiset.prod_map_pow, totalWeight]
  have e2 : ∏ᶠ v : nonarchAbsVal (K := K), ∏ c, max (v.val (z c)) 1 ^ D =
      ∏ c, (∏ᶠ v : nonarchAbsVal (K := K), max (v.val (z c)) 1) ^ D := by
    rw [finprod_prod_comm _ _ fun c _ => w544780 (z c) D]
    exact Finset.prod_congr rfl fun c _ => (finprod_pow (w179759 c) D).symm
  rw [mulHeight_eq hy]
  calc (archAbsVal.map fun v => ⨆ j, v (y j)).prod * ∏ᶠ v : nonarchAbsVal, ⨆ j, v.val (y j)
      ≤ (archAbsVal.map fun v => C * ∏ c, max (v (z c)) 1 ^ D).prod *
          ∏ᶠ v : nonarchAbsVal (K := K), ∏ c, max (v.val (z c)) 1 ^ D := by
        refine mul_le_mul ?_ ?_ ?_ ?_
        · exact Multiset.prod_map_le_prod_map₀ _ _
            (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _)
            fun v _ => ciSup_le (w075085 v)
        · exact finprod_le_finprod₀ (w727345 hy)
            (fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _) w045833
            fun v => ciSup_le (hnon v.val (isNonarchimedean _ v.prop))
        · exact finprod_nonneg fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _
        · exact Multiset.prod_map_nonneg fun v _ => by positivity
    _ = C ^ totalWeight K * ∏ c, mulHeight₁ (z c) ^ D := by
        rw [e1, e2]
        simp only [Height.mulHeight₁_eq, mul_pow, Finset.prod_mul_distrib]
        ring

theorem w666952 : w221403 := by
  intro F _ _ n b κ _ P hP z t w557112 w317217
  set M : Matrix (Fin n) (Fin n) F := Matrix.of fun l i => aeval z (P l i) with hM
  set e : Fin n → F := fun l => if (l : ℕ) = 0 then 1 else 0 with he
  have w245137 : Matrix.mulVec M t = e := by
    ext l
    simp [Matrix.mulVec, dotProduct, hM, he, w317217 l]
  have w350116 : Matrix.cramer M e = M.det • t := by
    have hunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr w557112)
    apply Matrix.mulVec_injective_iff_isUnit.mpr hunit
    rw [Matrix.mulVec_cramer, Matrix.mulVec_smul, w245137]
  let y : Fin (n + 1) → F := Fin.cons M.det fun i => (M.updateCol i e).det
  have hy : y = M.det • (Fin.cons 1 t : Fin (n + 1) → F) := by
    ext j
    cases j using Fin.cases with
    | zero => simp [y]
    | succ i =>
      have := congrFun w350116 i
      rw [Matrix.cramer_apply] at this
      simp [y, this]
  have w000881 : ∀ v : AbsoluteValue F ℝ, ∀ l, v (e l) ≤ 1 := by
    intro v l
    simp only [he]
    split_ifs <;> simp
  set D := b * n with hD
  set C : ℝ := (n.factorial : ℝ) * 2 ^ D with w517777
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le (by exact_mod_cast n.factorial_pos)
    (one_le_pow₀ one_le_two)
  have hMb : ∀ v : AbsoluteValue F ℝ, 1 ≤ ∏ c, max (v (z c)) 1 ^ b :=
    fun v => Finset.one_le_prod₀ fun _ _ => one_le_pow₀ (le_max_right _ _)
  have w462571 : ∀ v : AbsoluteValue F ℝ,
      (∏ c, max (v (z c)) 1 ^ b) ^ n = ∏ c, max (v (z c)) 1 ^ D := by
    intro v
    rw [← Finset.prod_pow]
    simp_rw [← pow_mul]
    rfl
  have w075085 : ∀ v : AbsoluteValue F ℝ, ∀ j, v (y j) ≤ C * ∏ c, max (v (z c)) 1 ^ D := by
    intro v j
    have hB : 1 ≤ 2 ^ b * ∏ c, max (v (z c)) 1 ^ b :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (hMb v)
    have w023342 : ∀ l i, v (M l i) ≤ 2 ^ b * ∏ c, max (v (z c)) 1 ^ b :=
      fun l i => w908925 v (hP l i) z
    have key : v (y j) ≤ n.factorial * (2 ^ b * ∏ c, max (v (z c)) 1 ^ b) ^ n := by
      cases j using Fin.cases with
      | zero => simpa [y] using w083482 v M w023342
      | succ i =>
        simpa [y] using w083482 v _ (w924097 v M i e (w000881 v) hB w023342)
    calc v (y j) ≤ n.factorial * (2 ^ b * ∏ c, max (v (z c)) 1 ^ b) ^ n := key
      _ = C * ∏ c, max (v (z c)) 1 ^ D := by
        rw [mul_pow, w462571, ← pow_mul, w517777, hD]
        ring
  have hnon : ∀ v : AbsoluteValue F ℝ, IsNonarchimedean v → ∀ j,
      v (y j) ≤ ∏ c, max (v (z c)) 1 ^ D := by
    intro v w573381 j
    have w023342 : ∀ l i, v (M l i) ≤ ∏ c, max (v (z c)) 1 ^ b :=
      fun l i => w843095 w573381 (hP l i).1 z
    rw [← w462571]
    cases j using Fin.cases with
    | zero => simpa [y] using w522681 w573381 M w023342
    | succ i =>
      simpa [y] using w522681 w573381 _
        (w924097 v M i e (w000881 v) (hMb v) w023342)
  have w127178 := w553860 y z hC D w075085 hnon
  have w289965 : logHeight y ≤ totalWeight F * log C + D * ∑ c, logHeight₁ (z c) := by
    rw [logHeight_eq_log_mulHeight]
    calc log (mulHeight y) ≤ log (C ^ totalWeight F * ∏ c, mulHeight₁ (z c) ^ D) :=
          log_le_log (mulHeight_pos y) w127178
      _ = totalWeight F * log C + D * ∑ c, logHeight₁ (z c) := by
          rw [log_mul (by positivity) (by positivity), log_pow,
            log_prod (fun c _ => by positivity)]
          simp [log_pow, logHeight₁_eq_log_mulHeight₁, Finset.mul_sum]
  have hw : (totalWeight F : ℝ) = finrank ℚ F := by
    rw [NumberField.totalWeight_eq_finrank]
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hCK : n.factorial * 2 ^ D ≤ w015623 n b := by
    unfold w015623
    refine Nat.mul_le_mul (Nat.factorial_le (Nat.le_succ n))
      (Nat.pow_le_pow_right (by norm_num) ?_)
    rw [hD, Nat.mul_comm]
    exact Nat.le_add_right_of_le (Nat.le_add_right _ _)
  have w730030 : D ≤ w015623 n b :=
    calc D ≤ 2 ^ D := Nat.lt_two_pow_self.le
      _ ≤ n.factorial * 2 ^ D := Nat.le_mul_of_pos_left _ n.factorial_pos
      _ ≤ w015623 n b := hCK
  have w980973 : log C ≤ w015623 n b := by
    calc log C ≤ C := (log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      _ ≤ w015623 n b := by rw [w517777]; exact_mod_cast hCK
  have hS0 : 0 ≤ (∑ c, logHeight₁ (z c)) / finrank ℚ F := by positivity
  have w140101 : (D : ℝ) ≤ w015623 n b := by exact_mod_cast w730030
  have hcons : logHeight (Fin.cons (α := fun _ => F) 1 t) = logHeight y := by
    rw [hy, logHeight_smul_eq_logHeight _ w557112]
  unfold w712361
  rw [hcons, ← Finset.sum_div]
  calc logHeight y / finrank ℚ F
      ≤ (finrank ℚ F * log C + D * ∑ c, logHeight₁ (z c)) / finrank ℚ F := by
        rw [hw] at w289965
        exact div_le_div_of_nonneg_right w289965 hd.le
    _ = log C + D * ((∑ c, logHeight₁ (z c)) / finrank ℚ F) := by
        field_simp
    _ ≤ w015623 n b * ((∑ c, logHeight₁ (z c)) / finrank ℚ F + 1) := by
        rw [mul_add, mul_one]
        nlinarith [mul_le_mul_of_nonneg_right w140101 hS0]

end w218170

end w387988
