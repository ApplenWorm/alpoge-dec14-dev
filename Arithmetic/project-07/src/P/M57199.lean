module
public import P.M52602
public import P.M99787
public import Mathlib.NumberTheory.Height.NumberField

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial IntermediateField w351061 Finset
namespace w938098

section Arith

theorem w097610 {g : ℕ} (hg : 1 ≤ g) :
    g ^ 4 + 2 * g ^ 3 + 6 * g ^ 2 + 9 * g + 3 ≤ (g + 2) ^ (g + 2) := by
  rcases Nat.lt_or_ge g 2 with h | h
  · obtain rfl : g = 1 := by omega
    norm_num
  · calc g ^ 4 + 2 * g ^ 3 + 6 * g ^ 2 + 9 * g + 3 ≤ (g + 2) ^ 4 := by ring_nf; nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem w377493 : Real.log 2 ≤ 0.6932 := by
  have := Real.log_two_lt_d9
  linarith

theorem w941832 {g c : ℕ} (hg : 2 ≤ g) (hc : c ≤ g) {H Hc : ℝ} (hH : 0 ≤ H)
    (w069535 : 0 ≤ Hc) (hX : Hc ≤ 2 * g ^ 3 * H + (2 * g ^ 2 + g + 2) * Real.log (g + 1)) :
    ((c : ℝ) + 1) * (((g : ℝ) + 1) * (Hc + ((c : ℝ) + 1) * H) +
      2 * ((c : ℝ) + 2) * Real.log (((c + 2) * g + 2 : ℕ))) ≤ ((g : ℝ) + 2) ^ (g + 2) * (1 + H) := by
  have hcg : (c : ℝ) ≤ g := by exact_mod_cast hc
  have hg2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  set L := Real.log ((g : ℝ) + 1) with hL
  have w262360 : 0 ≤ L := Real.log_nonneg (by linarith)
  have w463900 : Real.log (((c + 2) * g + 2 : ℕ)) ≤ Real.log 2 + 2 * L := by
    rw [hL, ← Real.log_rpow (by linarith), ← Real.log_mul (by norm_num) (by positivity)]
    apply Real.log_le_log (by positivity)
    push_cast
    rw [show ((g : ℝ) + 1) ^ (2 : ℝ) = ((g : ℝ) + 1) ^ (2 : ℕ) by norm_cast]
    nlinarith
  have w667311 := w377493
  have w746835 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have w846386 : 0 ≤ Real.log (((c + 2) * g + 2 : ℕ)) := Real.log_natCast_nonneg _
  have w586911 : ((c : ℝ) + 1) * (((g : ℝ) + 1) * (Hc + ((c : ℝ) + 1) * H) +
      2 * ((c : ℝ) + 2) * Real.log (((c + 2) * g + 2 : ℕ))) ≤
      ((g : ℝ) + 1) * (((g : ℝ) + 1) * (2 * g ^ 3 * H + (2 * g ^ 2 + g + 2) * L + ((g : ℝ) + 1) * H) +
        2 * ((g : ℝ) + 2) * (Real.log 2 + 2 * L)) := by
    gcongr
  refine w586911.trans ?_
  rcases Nat.lt_or_ge g 3 with h3 | h3
  · obtain rfl : g = 2 := by omega
    have w643367 : L ≤ 2 * 0.6932 := by
      rw [hL]
      calc Real.log ((2 : ℕ) + 1 : ℝ) ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
        _ = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
        _ ≤ 2 * 0.6932 := by linarith
    norm_num
    nlinarith
  · have w859586 : L ≤ g := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < g + 1 by linarith)
      linarith
    rcases Nat.lt_or_ge g 4 with h4 | h4
    · obtain rfl : g = 3 := by omega
      have w643367 : L ≤ 2 * 0.6932 := by
        rw [hL]
        calc Real.log ((3 : ℕ) + 1 : ℝ) = 2 * Real.log 2 := by
              rw [show ((3 : ℕ) + 1 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
          _ ≤ 2 * 0.6932 := by linarith
      norm_num
      nlinarith
    · have w504046 : (4 : ℝ) ≤ g := by exact_mod_cast h4
      have w462571 : ((g : ℝ) + 2) ^ 6  ≤ ((g : ℝ) + 2) ^ (g + 2) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      have hA : ((g : ℝ) + 1) ^ 2 *     (2 * g ^ 3 + g + 1) ≤ ((g : ℝ) + 2) ^ 6 := by
        nlinarith [pow_pos (show (0     : ℝ) < g by linarith) 5, pow_pos (show (0 : ℝ) < g by linarith) 4,
          pow_pos (show (0 : ℝ) < g     by linarith) 3, pow_pos (show (0 : ℝ) < g by linarith) 6]
      have hB : ((g : ℝ) + 1) ^ 2 *     (2 * g ^ 2 + g + 2) * g + 2 * ((g : ℝ) + 1) * (g + 2) * (1 + 2 * g)
          ≤ ((g : ℝ) + 2) ^ 6 := by
        nlinarith [pow_pos (show (0     : ℝ) < g by linarith) 5, pow_pos (show (0 : ℝ) < g by linarith) 4,
          pow_pos (show (0 : ℝ) < g     by linarith) 3, pow_pos (show (0 : ℝ) < g by linarith) 6]
      have hC : ((g : ℝ) + 1) * (((g    : ℝ) + 1) * (2 * g ^ 3 * H + (2 * g ^ 2 + g + 2) * L +
          ((g : ℝ) + 1) * H) + 2 * ((g  : ℝ) + 2) * (Real.log 2 + 2 * L)) ≤
          ((g : ℝ) + 1) ^ 2 * (2 * g    ^ 3 + g + 1) * H +
            (((g : ℝ) + 1) ^ 2 * (2     * g ^ 2 + g + 2) * g + 2 * ((g : ℝ) + 1) * (g + 2) * (1 + 2 * g)) := by
        have h1 : ((g : ℝ) + 1) ^ 2     * (2 * g ^ 2 + g + 2) * L ≤ ((g : ℝ) + 1) ^ 2 * (2 * g ^ 2 + g + 2) * g := by
          gcongr
        have h2 : 2 * ((g : ℝ) + 1)     * (g + 2) * (Real.log 2 + 2 * L) ≤ 2 * ((g : ℝ) + 1) * (g + 2) * (1 + 2 * g) := by
          gcongr
          linarith
        nlinarith
      have hpos : (0 : ℝ) ≤ ((g : ℝ)    + 2) ^ 6 := by positivity
      calc _ ≤ _ := hC
        _ ≤ ((g : ℝ) + 2) ^ 6 * H +     ((g : ℝ) + 2) ^ 6 := by nlinarith
        _ ≤ ((g : ℝ) + 2) ^ (g + 2)     * (1 + H) := by nlinarith

end Arith

section w075803
variable {F : Type} [Field F] [NumberField F]

def w392478 {ι : Type} (w : ι → F) : ℝ :=
  Height.logHeight (fun o : Option ι => o.elim 1 w) / finrank ℚ F

theorem w243799 {ι : Type} [Fintype ι] (w : ι → F) :
    Height.logHeight w ≤ ∑ i, Height.logHeight₁ (w i) := by
  classical
  have hx : ∀ i, (![w i, 1] : Fin 2 → F) ≠ 0 := by
    intro i h
    have := congrFun h 1
    simp at this
  have w434411 : Height.logHeight (fun I : ι → Fin 2 => ∏ i, ![w i, 1] (I i)) =
      ∑ i, Height.logHeight₁ (w i) := by
    rw [Height.logHeight_fun_prod_eq (x := fun i => ![w i, 1]) hx]
    simp [Height.logHeight₁_eq_logHeight]
  rw [← w434411]
  have h : w = (fun I : ι → Fin 2 => ∏ i, ![w i, 1] (I i)) ∘
      (fun j : ι => fun k : ι => if k = j then 0 else 1) := by
    funext j
    simp only [Function.comp_apply]
    rw [Finset.prod_eq_single j]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  conv_lhs => rw [h]
  exact Height.logHeight_comp_le _ _

theorem w459845 : (0 : ℝ) < finrank ℚ F := by
  exact_mod_cast Module.finrank_pos

theorem w004348 {ι : Type} [Finite ι] (w : ι → F) : 0 ≤ w392478 w := by
  unfold w392478
  exact div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)

theorem w466541 {ι : Type} [Finite ι] (w : ι → F) (i : ι) :
    ht (w i) ≤ w392478 w := by
  unfold ht w392478
  gcongr
  rw [Height.logHeight₁_eq_logHeight]
  have h : (![w i, 1] : Fin 2 → F) =
      (fun o : Option ι => o.elim 1 w) ∘ (![some i, none] : Fin 2 → Option ι) := by
    funext k
    fin_cases k <;> rfl
  rw [h]
  exact Height.logHeight_comp_le _ _

theorem w380069 {ι : Type} [Fintype ι] (w : ι → F) :
    w392478 w ≤ ∑ i, ht (w i) := by
  unfold w392478 ht
  rw [← Finset.sum_div]
  gcongr
  refine (w243799 _).trans ?_
  rw [Fintype.sum_option]
  simp [Height.logHeight₁_one]

theorem w862396 {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Finite κ]
    (u : ι → F) (v : ι' → F) (z : κ → F) (A : κ → Option ι × Option ι' → F)
    (hA : ∀ k p, A k p = 0 ∨ A k p = 1 ∨ A k p = -1)
    (hz : ∀ k, z k = ∑ p, A k p * (p.1.elim 1 u * p.2.elim 1 v)) :
    w392478 z ≤ w392478 u + w392478 v +
      Real.log (((Fintype.card ι + 1) * (Fintype.card ι' + 1) : ℕ)) := by
  have := Fintype.ofFinite κ
  classical
  set T : Option ι × Option ι' → F := fun p => p.1.elim 1 u * p.2.elim 1 v with hT
  set A' : Option κ × (Option ι × Option ι') → F := fun q =>
    q.1.elim (if q.2 = (none, none) then 1 else 0) (fun k => A k q.2) with hA'
  have hu : (fun o : Option ι => o.elim 1 u) ≠ 0 := by
    intro h
    have := congrFun h none
    simp at this
  have w573381 : (fun o : Option ι' => o.elim 1 v) ≠ 0 := by
    intro h
    have := congrFun h none
    simp at this
  have w112154 : Height.logHeight T = Height.logHeight (fun o : Option ι => o.elim 1 u) +
      Height.logHeight (fun o : Option ι' => o.elim 1 v) :=
    Height.logHeight_fun_mul_eq hu w573381
  have w745081 : (fun j => ∑ p, A' (j, p) * T p) = fun o : Option κ => o.elim 1 z := by
    funext j
    cases j with
    | none =>
      simp only [hA', Option.elim_none]
      rw [Finset.sum_eq_single (none, none)]
      · simp [hT]
      · intro p _ hp
        simp [hp]
      · simp
    | some k => simp [hA', hT, hz k]
  have w318764 : Height.logHeight A' ≤ 0 := by
    refine (w243799 A').trans (le_of_eq ?_)
    refine Finset.sum_eq_zero fun q _ => ?_
    rcases q with ⟨_ | k, p⟩
    · simp only [hA', Option.elim_none]
      split_ifs <;> simp
    · simp only [hA', Option.elim_some]
      rcases hA k p with h | h | h <;> simp [h]
  have h := Height.logHeight_linearMap_apply_le A' T
  rw [w745081, w112154] at h
  have hcard : (Nat.card (Option ι × Option ι') : ℝ) =
      (((Fintype.card ι + 1) * (Fintype.card ι' + 1) : ℕ) : ℝ) := by
    simp [Nat.card_eq_fintype_card, Fintype.card_option]
  rw [hcard, NumberField.totalWeight_eq_finrank] at h
  have hd := w459845 (F := F)
  unfold w392478
  rw [← add_div, div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  nlinarith

theorem w915946 {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι F) :
    ht M.det ≤ ∑ i, ∑ j, ht (M i j) + Fintype.card ι * Real.log ((Fintype.card ι + 1 : ℕ)) := by
  classical
  set x : ι → Option ι → F := fun i o => o.elim 1 (fun r => M r i) with hx
  set T : (ι → Option ι) → F := fun I => ∏ i, x i (I i) with hT
  have hx0 : ∀ i, x i ≠ 0 := by
    intro i h
    have := congrFun h none
    simp [hx] at this
  have w112154 : Height.logHeight T = ∑ i, Height.logHeight (x i) :=
    Height.logHeight_fun_prod_eq hx0
  set A : Fin 2 × (ι → Option ι) → F := fun q =>
    if q.1 = 0 then ∑ σ : Equiv.Perm ι,
      (if q.2 = (fun i => some (σ i)) then ((Equiv.Perm.sign σ : ℤ) : F) else 0)
    else if q.2 = (fun _ => none) then 1 else 0 with hA
  have w745081 : (fun j => ∑ I, A (j, I) * T I) = ![M.det, 1] := by
    funext j
    fin_cases j
    · simp only [hA, Fin.zero_eta, Fin.isValue, ↓reduceIte, Finset.sum_mul]
      rw [Finset.sum_comm, Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [ite_mul, zero_mul]
      rw [Finset.sum_ite_eq']
      simp [hT, hx, Units.smul_def, zsmul_eq_mul]
    · simp [hA, hT, hx]
  have w190548 : ∀ q, Height.logHeight₁ (A q) = 0 := by
    rintro ⟨j, I⟩
    by_cases hj : j = 0
    · simp only [hA, hj, ↓reduceIte]
      by_cases hI : ∃ σ : Equiv.Perm ι, I = fun i => some (σ i)
      · obtain ⟨σ, rfl⟩ := hI
        rw [Finset.sum_eq_single σ]
        · simp only [↓reduceIte]
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        · intro τ _ hτ
          simp only [ite_eq_right_iff]
          intro h
          exact absurd (Equiv.ext fun i => (Option.some_injective _ (congrFun h i)).symm) hτ
        · simp
      · push Not at hI
        rw [Finset.sum_eq_zero]
        · simp
        · intro σ _
          simp [hI σ]
    · simp only [hA, hj, ↓reduceIte]
      split_ifs <;> simp
  have w318764 : Height.logHeight A ≤ 0 := by
    refine (w243799 A).trans (le_of_eq ?_)
    exact Finset.sum_eq_zero fun q _ => w190548 q
  have hxh : ∀ i, Height.logHeight (x i) ≤ ∑ r, Height.logHeight₁ (M r i) := by
    intro i
    refine (w243799 (x i)).trans (le_of_eq ?_)
    rw [Fintype.sum_option]
    simp [hx, Height.logHeight₁_one]
  have h := Height.logHeight_linearMap_apply_le A T
  rw [w745081, ← Height.logHeight₁_eq_logHeight, w112154, NumberField.totalWeight_eq_finrank] at h
  have hcard : Real.log (Nat.card (ι → Option ι) : ℝ) =
      Fintype.card ι * Real.log ((Fintype.card ι + 1 : ℕ)) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_option]
    push_cast
    rw [Real.log_pow]
  rw [hcard] at h
  have hcols : ∑ i, Height.logHeight (x i) ≤ ∑ i, ∑ j, Height.logHeight₁ (M i j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun i _ => hxh i
  have hd := w459845 (F := F)
  have hsum : ∑ i, ∑ j, ht (M i j) = (∑ i, ∑ j, Height.logHeight₁ (M i j)) / finrank ℚ F := by
    simp only [ht, Finset.sum_div]
  rw [hsum]
  unfold ht
  rw [div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  nlinarith

theorem w429961 {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι F)
    (a b : ι) : ht (M⁻¹ a b) ≤
      2 * (∑ i, ∑ j, ht (M i j) + Fintype.card ι * Real.log ((Fintype.card ι + 1 : ℕ))) := by
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul, Matrix.adjugate_apply]
  refine (w748277 _ _).trans ?_
  rw [w212495]
  have h1 := w915946 M
  have h2 := w915946 (M.updateRow b (Pi.single a 1))
  have h3 : ∑ i, ∑ j, ht (M.updateRow b (Pi.single a 1) i j) ≤ ∑ i, ∑ j, ht (M i j) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · rcases eq_or_ne j a with rfl | h
      · simp only [Pi.single_eq_same, w658758]
        exact w552000 _
      · simp only [Pi.single_eq_of_ne h, w158926]
        exact w552000 _
    · exact le_rfl
  linarith

def w999789 (n : ℕ) (p : F[X]) : ℝ := w392478 (fun i : Fin (n + 1) => p.coeff i)

theorem w786565 {n : ℕ} {p : F[X]} (hp : p.natDegree ≤ n) (j : ℕ) :
    ht (p.coeff j) ≤ w999789 n p := by
  by_cases hj : j ≤ n
  · exact w466541 (fun i : Fin (n + 1) => p.coeff i) ⟨j, Nat.lt_succ_of_le hj⟩
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (not_le.mp hj)), w158926]
    exact w004348 _

theorem w082763 (n : ℕ) (p : F[X]) :
    w999789 n p ≤ ∑ i : Fin (n + 1), ht (p.coeff i) :=
  w380069 _

omit [NumberField F] in
theorem w114419 {n₁ n₂ : ℕ} {p q : F[X]} (hp : p.natDegree ≤ n₁)
    (hq : q.natDegree ≤ n₂) (k : ℕ) : (p * q).coeff k = ∑ i : Fin (n₁ + 1), ∑ j : Fin (n₂ + 1),
      if (i : ℕ) + j = k then p.coeff i * q.coeff j else 0 := by
  conv_lhs => rw [p.as_sum_range' (n₁ + 1) (Nat.lt_succ_of_le hp),
    q.as_sum_range' (n₂ + 1) (Nat.lt_succ_of_le hq)]
  rw [Finset.sum_mul_sum, finsetSum_coeff]
  simp only [monomial_mul_monomial, finsetSum_coeff, coeff_monomial]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun j => if (i : ℕ) + j = k then p.coeff i * q.coeff j else 0)]

theorem w189413 {n₁ n₂ : ℕ} {p q : F[X]} (hp : p.natDegree ≤ n₁)
    (hq : q.natDegree ≤ n₂) : w999789 (n₁ + n₂) (p * q) ≤
      w999789 n₁ p + w999789 n₂ q + Real.log (((n₁ + 2) * (n₂ + 2) : ℕ)) := by
  have h := w862396 (fun i : Fin (n₁ + 1) => p.coeff i)
    (fun j : Fin (n₂ + 1) => q.coeff j) (fun k : Fin (n₁ + n₂ + 1) => (p * q).coeff k)
    (fun k pr => match pr with
      | (some i, some j) => if (i : ℕ) + j = k then 1 else 0
      | (none, _) => 0
      | (some _, none) => 0)
    (fun k pr => by
      rcases pr with ⟨_ | i, _ | j⟩ <;> simp only [true_or]
      split_ifs <;> simp)
    (fun k => by
      rw [w114419 hp hq, Fintype.sum_prod_type, Fintype.sum_option]
      simp only [zero_mul, Finset.sum_const_zero, zero_add, Fintype.sum_option, Option.elim]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp)
  simp only [Fintype.card_fin] at h
  exact h

theorem w579562 (n : ℕ) (p q : F[X]) :
    w999789 n (p + q) ≤ w999789 n p + w999789 n q + Real.log (((n + 2) * (n + 2) : ℕ)) := by
  have h := w862396 (fun i : Fin (n + 1) => p.coeff i)
    (fun j : Fin (n + 1) => q.coeff j) (fun k : Fin (n + 1) => (p + q).coeff k)
    (fun k pr => match pr with
      | (some i, none) => if i = k then 1 else 0
      | (none, some j) => if j = k then 1 else 0
      | _ => 0)
    (fun k pr => by
      rcases pr with ⟨_ | i, _ | j⟩ <;> simp only [true_or] <;> split_ifs <;> simp)
    (fun k => by
      rw [coeff_add, Fintype.sum_prod_type, Fintype.sum_option]
      simp only [Fintype.sum_option, Option.elim, mul_one, one_mul, zero_mul, Finset.sum_const_zero,
        add_zero, zero_add, ite_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring)
  simp only [Fintype.card_fin] at h
  exact h

theorem w146749 {ι : Type} (s : Finset ι) (p : ι → F[X]) (n : ℕ)
    (hp : ∀ i ∈ s, (p i).natDegree ≤ n) : w999789 (s.card * n) (∏ i ∈ s, p i) ≤
      ∑ i ∈ s, w999789 n (p i) + s.card * Real.log (((s.card * n + 2) * (n + 2) : ℕ)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, zero_mul, Finset.sum_empty, CharP.cast_eq_zero,
      add_zero]
    refine (w082763 0 1).trans ?_
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have hps : ∀ i ∈ s, (p i).natDegree ≤ n := fun i hi => hp i (Finset.mem_insert_of_mem hi)
    have w795580 : (∏ i ∈ s, p i).natDegree ≤ s.card * n :=
      (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hps).trans (by simp))
    have hidx : (s.card + 1) * n = n + s.card * n := by ring
    rw [hidx]
    have hm := w189413 (hp a (Finset.mem_insert_self a s)) w795580
    have ih' := ih hps
    have w239942 : Real.log (((s.card * n + 2) * (n + 2) : ℕ)) ≤
        Real.log ((((n + s.card * n) + 2) * (n + 2) : ℕ)) := by
      apply Real.log_le_log (by positivity)
      exact_mod_cast Nat.mul_le_mul_right _ (by omega)
    have w667311 : Real.log (((n + 2) * (s.card * n + 2) : ℕ)) ≤
        Real.log ((((n + s.card * n) + 2) * (n + 2) : ℕ)) := by
      apply Real.log_le_log (by positivity)
      rw [Nat.mul_comm]
      exact_mod_cast Nat.mul_le_mul_right _ (by omega)
    have hc : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
    have w491648 := mul_le_mul_of_nonneg_left w239942 hc
    push_cast at w239942 w667311 w491648 hm ih' ⊢
    linarith

theorem w407093 {ι : Type} (s : Finset ι) (p : ι → F[X]) (n : ℕ) :
    w999789 n (∑ i ∈ s, p i) ≤
      ∑ i ∈ s, w999789 n (p i) + s.card * Real.log (((n + 2) * (n + 2) : ℕ)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, CharP.cast_eq_zero, zero_mul, add_zero]
    refine (w082763 n 0).trans ?_
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h := w579562 n (p a) (∑ i ∈ s, p i)
    push_cast at h ih ⊢
    linarith

end w075803

end w938098
end w387988.w897473
