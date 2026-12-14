module
public import P.M28522
public import P.M97467
public import P.M08399
public import P.M98213
public import P.M55831

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField Height

variable {K : Type} [Field K] [NumberField K]

private theorem w691142 {n : ℕ} {x : Fin n → K} (hx : x ≠ 0) :
    w126728 x = mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl

private theorem w188399 {n : ℕ} {x : Fin n → K} (hx : x ≠ 0) :
    v818239 x = logHeight x / (Module.finrank ℚ K : ℝ) := by
  rw [v818239, w691142 hx, logHeight_eq_log_mulHeight]

private theorem w653572 (a : K) :
    w819823 ![a] = logHeight₁ a / (Module.finrank ℚ K : ℝ) := by
  have w713276 : (![1, a] : Fin 2 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  change v818239 ![1, a] = _
  rw [w188399 w713276, logHeight₁_eq_logHeight, logHeight_swap]

private theorem w295333 (x : K) :
    ∑ᶠ v : FinitePlace K, Real.posLog (v x) ≤ logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have : 0 ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.posLog (v x) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  linarith

private theorem w404086 {n : ℕ} : v818239 (0 : Fin n → K) = 0 := by
  have hI : ∀ w : InfinitePlace K, w467041 w (0 : Fin n → K) = 0 := fun w => by
    unfold w467041
    simp [Real.iSup_const_zero]
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have h0 : w126728 (0 : Fin n → K) = 0 := by
    unfold w126728
    rw [Finset.prod_eq_zero (Finset.mem_univ w) (by rw [hI w]; exact zero_pow InfinitePlace.mult_ne_zero),
      zero_mul]
  rw [v818239, h0, Real.log_zero, zero_div]

private theorem w078663 {n : ℕ} (x : Fin n → K) :
    v818239 x ≤ logHeight x / (Module.finrank ℚ K : ℝ) := by
  by_cases hx : x = 0
  · rw [hx, w404086]
    exact div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  · exact (w188399 hx).le

private theorem w609949 {m : ℕ} (l : Fin m) (a : K) :
    logHeight (Pi.mulSingle l a : Fin m → K) ≤ logHeight₁ a := by
  have h : (Pi.mulSingle l a : Fin m → K) = ![a, 1] ∘ fun j => if j = l then 0 else 1 := by
    funext j
    by_cases hj : j = l
    · subst hj
      simp
    · simp [Pi.mulSingle_apply, hj]
  rw [h, logHeight₁_eq_logHeight]
  exact logHeight_comp_le _ _

private theorem w465102 {m : ℕ} (s : Finset (Fin m)) (f : Fin m → Fin m → K) :
    logHeight (∏ l ∈ s, f l) ≤ ∑ l ∈ s, logHeight (f l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (logHeight_mul_le _ _).trans (by linarith)

private theorem w135144 {n e : ℕ} (α : Fin n → K) (P : Fin n → Polynomial K) : 0 ≤ w561748 e α P := by
  unfold w561748
  have h1 := w355536 (K := K) α
  have h2 : 0 ≤ ∑ i, w819823 (fun j : Fin (e + 1) => (P i).coeff j) :=
    Finset.sum_nonneg fun i _ => w355536 _
  linarith

private theorem w117675 {n e : ℕ} (α : Fin n → K) (P : Fin n → Polynomial K) (k : ℕ) :
    w819823 α ≤ w444006 e α P k := by
  unfold w444006 w561748
  have h1 : 0 ≤ ∑ i, w819823 (fun j : Fin (e + 1) => (P i).coeff j) :=
    Finset.sum_nonneg fun i _ => w355536 _
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have h2 : 0 ≤ (e : ℝ) * Real.log ((k : ℝ) + 1) := mul_nonneg he (Real.log_nonneg (by linarith))
  have h3 : 0 ≤ Real.log ((e : ℝ) + 1) := Real.log_nonneg (by linarith)
  linarith

private theorem w941762 {n e : ℕ} (α : Fin n → K) (P : Fin n → Polynomial K) (k : ℕ) :
    0 ≤ w444006 e α P k :=
  (w355536 α).trans (w117675 α P k)

private theorem w362348 {n e : ℕ} (α : Fin n → K) (P : Fin n → Polynomial K) (k : ℕ) :
    w444006 e α P k ≤
      (1 + e) * (1 + w561748 e α P + Real.log |(discr K : ℝ)|) + e * Real.log ((k : ℝ) + 1) := by
  have h0 := w135144 (e := e) α P
  have hdisc := w441119 (K := K)
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have he : Real.log ((e : ℝ) + 1) ≤ e := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (e : ℝ) + 1 by positivity)
    linarith
  have hm : 0 ≤ (e : ℝ) * (w561748 e α P + Real.log |(discr K : ℝ)|) := mul_nonneg he0 (by linarith)
  unfold w444006
  nlinarith

private theorem w233417 {n e : ℕ} (α : Fin n → K) (P : Fin n → Polynomial K)
    (hP : ∀ i, (P i).natDegree ≤ e) (k : ℕ) (i : Fin n) :
    w819823 ![(P i).eval (k : K)] ≤ w444006 e α P k := by
  have h := w750351 K e (P i) (hP i) (k : ℤ)
  simp only [Int.cast_natCast] at h
  rw [Nat.abs_cast] at h
  have hc : w819823 (fun j : Fin (e + 1) => (P i).coeff j) ≤ w561748 e α P := by
    unfold w561748
    have h1 := w355536 (K := K) α
    have h2 : w819823 (fun j : Fin (e + 1) => (P i).coeff j) ≤
        ∑ i', w819823 (fun j : Fin (e + 1) => (P i').coeff j) :=
      Finset.single_le_sum (f := fun i' => w819823 (fun j : Fin (e + 1) => (P i').coeff j))
        (fun i' _ => w355536 _) (Finset.mem_univ i)
    linarith
  unfold w444006
  linarith

private theorem w632269 {w809109 : ℕ → ℕ} (hL : w059143 w809109) {n : ℕ} (hn : 2 ≤ n)
    {α : Fin n → K} (hα : w792472 α) :
    1 ≤ (w809109 (Module.finrank ℚ K) : ℝ) * v818239 α := by
  have w713276 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  have h1 := hL K _ rfl (α ⟨0, by omega⟩ / α ⟨1, by omega⟩) (div_ne_zero (hα.1 _) (hα.1 _))
    (hα.2 _ _ w713276)
  have h2 := (w103222 K).2.2.2.1 n α ⟨0, by omega⟩ ⟨1, by omega⟩ (hα.1 _)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))

private theorem w568023 {n e : ℕ} (α : Fin n → K) (P : Fin n → Polynomial K)
    (hP : ∀ i, (P i).natDegree ≤ e) (hα0 : α ≠ 0) (k m : ℕ) (ι : Fin m → Fin n) :
    v818239 (w807487 α P ι k) ≤ k * v818239 α + m * w444006 e α P k := by
  have hD : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hy : w807487 α P ι k = (fun l => (P (ι l)).eval (k : K)) * (α ∘ ι) ^ k := by
    funext l
    simp [w807487]
  have h1 : logHeight (w807487 α P ι k) ≤
      logHeight (fun l => (P (ι l)).eval (k : K)) + k * logHeight α := by
    rw [hy]
    refine (logHeight_mul_le _ _).trans ?_
    rw [logHeight_pow]
    have := logHeight_comp_le ι α
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    nlinarith
  have h3 : ∀ l, logHeight₁ ((P (ι l)).eval (k : K)) ≤
      (Module.finrank ℚ K : ℝ) * w444006 e α P k := fun l => by
    have h := w233417 α P hP k (ι l)
    rw [w653572, div_le_iff₀ hD] at h
    linarith
  have h2 : logHeight (fun l => (P (ι l)).eval (k : K)) ≤
      m * ((Module.finrank ℚ K : ℝ) * w444006 e α P k) := by
    calc logHeight (fun l => (P (ι l)).eval (k : K))
        = logHeight (∏ l, Pi.mulSingle l ((P (ι l)).eval (k : K))) := by
          rw [Finset.univ_prod_mulSingle]
      _ ≤ ∑ l, logHeight (Pi.mulSingle l ((P (ι l)).eval (k : K)) : Fin m → K) :=
          w465102 _ _
      _ ≤ ∑ l, logHeight₁ ((P (ι l)).eval (k : K)) :=
          Finset.sum_le_sum fun l _ => w609949 l _
      _ ≤ ∑ _l : Fin m, (Module.finrank ℚ K : ℝ) * w444006 e α P k :=
          Finset.sum_le_sum fun l _ => h3 l
      _ = m * ((Module.finrank ℚ K : ℝ) * w444006 e α P k) := by simp
  have h5 := w078663 (w807487 α P ι k)
  have w911673 : logHeight (w807487 α P ι k) / (Module.finrank ℚ K : ℝ) ≤
      k * (logHeight α / (Module.finrank ℚ K : ℝ)) + m * w444006 e α P k := by
    rw [div_le_iff₀ hD]
    have e1 : ((k : ℝ) * (logHeight α / (Module.finrank ℚ K : ℝ)) + m * w444006 e α P k) *
        (Module.finrank ℚ K : ℝ) =
        k * logHeight α + m * ((Module.finrank ℚ K : ℝ) * w444006 e α P k) := by
      rw [add_mul, mul_assoc (k : ℝ), div_mul_cancel₀ _ hD.ne']
      ring
    rw [e1]
    linarith
  rw [w188399 hα0]
  linarith

private theorem w606672 {w809109 : ℕ → ℕ} (hL : w059143 w809109) {n e : ℕ} {α : Fin n → K}
    {P : Fin n → Polynomial K} (hα : w792472 α) (hP : ∀ i, (P i).natDegree ≤ e)
    {k m : ℕ} {ι : Fin m → Fin n} (hι : Function.Injective ι)
    (hz : ∀ l, (P (ι l)).eval (k : K) ≠ 0) (hm : 2 ≤ m) :
    (k : ℝ) ≤ w809109 (Module.finrank ℚ K) * (v818239 (w807487 α P ι k) + 2 * w444006 e α P k) := by
  have hH := w103222 K
  obtain ⟨l₀, l₁, hl⟩ : ∃ l₀ l₁ : Fin m, l₀ ≠ l₁ := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  have w713276 : ι l₀ ≠ ι l₁ := fun h => hl (hι h)
  have ha₀ := hα.1 (ι l₀)
  have ha₁ := hα.1 (ι l₁)
  have hz₀ := hz l₀
  have hz₁ := hz l₁
  have hγ := hL K _ rfl (α (ι l₀) / α (ι l₁)) (div_ne_zero ha₀ ha₁) (hα.2 _ _ w713276)
  have w462571 : w819823 ![(α (ι l₀) / α (ι l₁)) ^ k] = k * w819823 ![α (ι l₀) / α (ι l₁)] := by
    rw [w653572, w653572, logHeight₁_pow, mul_div_assoc]
  have hy₁ : w807487 α P ι k l₁ ≠ 0 := mul_ne_zero hz₁ (pow_ne_zero _ ha₁)
  have heq : (α (ι l₀) / α (ι l₁)) ^ k = (w807487 α P ι k l₀ / w807487 α P ι k l₁) *
      ((P (ι l₁)).eval (k : K) / (P (ι l₀)).eval (k : K)) := by
    simp only [w807487]
    rw [div_pow]
    field_simp
  have w157548 : w819823 ![(P (ι l₁)).eval (k : K) / (P (ι l₀)).eval (k : K)] ≤
      w819823 ![(P (ι l₁)).eval (k : K)] + w819823 ![(P (ι l₀)).eval (k : K)] := by
    have hinv : w819823 ![((P (ι l₀)).eval (k : K))⁻¹] = w819823 ![(P (ι l₀)).eval (k : K)] := by
      rw [w653572, w653572, logHeight₁_inv]
    rw [div_eq_mul_inv, ← hinv]
    exact hH.1 _ _
  have w036682 : (k : ℝ) * w819823 ![α (ι l₀) / α (ι l₁)] ≤
      v818239 (w807487 α P ι k) + 2 * w444006 e α P k := by
    rw [← w462571, heq]
    have h1 := hH.1 (w807487 α P ι k l₀ / w807487 α P ι k l₁)
      ((P (ι l₁)).eval (k : K) / (P (ι l₀)).eval (k : K))
    have h2 := hH.2.2.2.1 m (w807487 α P ι k) l₀ l₁ hy₁
    have h3 := w233417 α P hP k (ι l₀)
    have h4 := w233417 α P hP k (ι l₁)
    linarith
  have hc : (0 : ℝ) ≤ w809109 (Module.finrank ℚ K) := Nat.cast_nonneg _
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  calc (k : ℝ) = k * 1 := (mul_one _).symm
    _ ≤ k * ((w809109 (Module.finrank ℚ K) : ℝ) * w819823 ![α (ι l₀) / α (ι l₁)]) :=
        mul_le_mul_of_nonneg_left hγ hk
    _ = (w809109 (Module.finrank ℚ K) : ℝ) * (k * w819823 ![α (ι l₀) / α (ι l₁)]) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left w036682 hc

private theorem w090325 {n e : ℕ} (α : Fin n → K) (P : Fin n → Polynomial K)
    (hα : ∀ i, α i ≠ 0) (hP : ∀ i, (P i).natDegree ≤ e) {k m : ℕ} (ι : Fin m → Fin n)
    (hz : ∀ l, (P (ι l)).eval (k : K) ≠ 0) :
    ∃ T : Finset (FinitePlace K),
      (∀ v : FinitePlace K, (∃ l l', v (w807487 α P ι k l) ≠ v (w807487 α P ι k l')) → v ∈ T) ∧
        Real.log (w285502 T) ≤ 4 * (Module.finrank ℚ K : ℝ) * m * w444006 e α P k := by
  classical
  have hH := w103222 K
  have hD : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  let g : Fin m ⊕ Fin m → K := Sum.elim (fun l => α (ι l)) fun l => (P (ι l)).eval (k : K)
  have hg : ∀ q, g q ≠ 0 := by
    rintro (l | l)
    · exact hα (ι l)
    · exact hz l
  have hfin : {v : FinitePlace K | ∃ q, v (g q) ≠ 1}.Finite := by
    have hU : {v : FinitePlace K | ∃ q, v (g q) ≠ 1} =
        ⋃ q, Function.mulSupport fun v : FinitePlace K => v (g q) := by
      ext v
      simp [Function.mem_mulSupport]
    rw [hU]
    exact Set.finite_iUnion fun q => FinitePlace.hasFiniteMulSupport (hg q)
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · rintro v ⟨l, l', hll⟩
    rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    by_contra hcon
    push_neg at hcon
    have h1 : ∀ l, v (w807487 α P ι k l) = 1 := fun l => by
      have w237843 := hcon (Sum.inl l)
      have w147078 := hcon (Sum.inr l)
      simp only [g, Sum.elim_inl, Sum.elim_inr] at w237843 w147078
      simp only [w807487, map_mul, map_pow, w237843, w147078, one_pow, mul_one]
    exact hll (by rw [h1 l, h1 l'])
  · let f : Fin m ⊕ Fin m → FinitePlace K → ℝ := fun q v =>
      if v (g q) ≠ 1 then Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0
    have w262360 : ∀ v : FinitePlace K, 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
      fun v => Real.log_natCast_nonneg _
    have w029106 : ∀ q v, 0 ≤ f q v := fun q v => by
      by_cases h : v (g q) ≠ 1
      · simp only [f, if_pos h]
        exact w262360 v
      · simp only [f, if_neg h]
        exact le_rfl
    have hsupp : ∀ q, Function.support (f q) ⊆ (hfin.toFinset : Set (FinitePlace K)) :=
      fun q v w573381 => by
        rw [Function.mem_support] at w573381
        rw [Finset.mem_coe, Set.Finite.mem_toFinset]
        by_contra hcon
        apply w573381
        have h1 : v (g q) = 1 := by
          by_contra h
          exact hcon ⟨q, h⟩
        simp [f, h1]
    have hq : ∀ q, (∑ᶠ v, f q v) ≤ 2 * (Module.finrank ℚ K : ℝ) * w444006 e α P k := fun q => by
      have h5 := hH.2.2.2.2 (g q) (hg q)
      rw [div_le_iff₀ hD] at h5
      have hgq : w819823 ![g q] ≤ w444006 e α P k := by
        rcases q with l | l
        · exact (w450239 K n α (ι l)).trans (w117675 α P k)
        · exact w233417 α P hP k (ι l)
      have w911673 : ∑ᶠ v, f q v ≤ 2 * w819823 ![g q] * (Module.finrank ℚ K : ℝ) := h5
      nlinarith
    have w154330 : Real.log (w285502 hfin.toFinset) =
        ∑ v ∈ hfin.toFinset, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      unfold w285502
      rw [Real.log_prod]
      intro v _
      exact Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr v.maximalIdeal.ne_bot)
    rw [w154330]
    calc ∑ v ∈ hfin.toFinset, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
        ≤ ∑ v ∈ hfin.toFinset, ∑ q, f q v := Finset.sum_le_sum fun v w573381 => by
          rw [Set.Finite.mem_toFinset] at w573381
          obtain ⟨q, w094685⟩ := w573381
          calc Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) = f q v := by
                simp only [f, if_pos w094685]
            _ ≤ ∑ q', f q' v :=
                Finset.single_le_sum (f := fun q' => f q' v) (fun q' _ => w029106 q' v) (Finset.mem_univ q)
      _ = ∑ q, ∑ v ∈ hfin.toFinset, f q v := Finset.sum_comm
      _ = ∑ q, ∑ᶠ v, f q v :=
          Finset.sum_congr rfl fun q _ => (finsum_eq_sum_of_support_subset (f q) (hsupp q)).symm
      _ ≤ ∑ _q : Fin m ⊕ Fin m, 2 * (Module.finrank ℚ K : ℝ) * w444006 e α P k :=
          Finset.sum_le_sum fun q _ => hq q
      _ = 4 * (Module.finrank ℚ K : ℝ) * m * w444006 e α P k := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast
          ring

private theorem w727243 (v : FinitePlace K) {a : K} (ha : a ≠ 0) :
    Real.exp (-((Module.finrank ℚ K : ℝ) * w819823 ![a])) ≤ v a := by
  classical
  have hD : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hva : 0 < v a := FinitePlace.pos_iff.mpr ha
  have hinv : a⁻¹ ≠ 0 := inv_ne_zero ha
  have hfin : (Function.mulSupport fun v' : FinitePlace K => v' a⁻¹).Finite :=
    FinitePlace.hasFiniteMulSupport hinv
  have hsupp : Function.support (fun v' : FinitePlace K => Real.posLog (v' a⁻¹)) ⊆
      ((insert v hfin.toFinset : Finset (FinitePlace K)) : Set (FinitePlace K)) := by
    intro v' hv'
    rw [Function.mem_support] at hv'
    rw [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Set.Finite.mem_toFinset,
      Function.mem_mulSupport]
    right
    intro h1
    exact hv' (by rw [h1, Real.posLog_one])
  have hs : Real.posLog (v a⁻¹) ≤ ∑ᶠ v' : FinitePlace K, Real.posLog (v' a⁻¹) := by
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    exact Finset.single_le_sum (f := fun v' : FinitePlace K => Real.posLog (v' a⁻¹))
      (fun _ _ => Real.posLog_nonneg) (Finset.mem_insert_self v _)
  have hh : ∑ᶠ v' : FinitePlace K, Real.posLog (v' a⁻¹) ≤ logHeight₁ a := by
    rw [← logHeight₁_inv a]
    exact w295333 a⁻¹
  have he : logHeight₁ a = (Module.finrank ℚ K : ℝ) * w819823 ![a] := by
    rw [w653572]
    field_simp
  have h1 : Real.log (v a⁻¹) = -Real.log (v a) := by rw [map_inv₀, Real.log_inv]
  have h2 : Real.log (v a⁻¹) ≤ Real.posLog (v a⁻¹) := by
    rw [Real.posLog_apply]
    exact le_max_right _ _
  have w463900 : -((Module.finrank ℚ K : ℝ) * w819823 ![a]) ≤ Real.log (v a) := by linarith
  calc Real.exp (-((Module.finrank ℚ K : ℝ) * w819823 ![a])) ≤ Real.exp (Real.log (v a)) :=
        Real.exp_le_exp.mpr w463900
    _ = v a := Real.exp_log hva

theorem w542696 : w218162 := by
  intro w809109 hL K _ _ n e d hd hn α P hα hP k m ι hι hz
  subst hd
  have hD : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hα0 : α ≠ 0 := fun h => hα.1 ⟨0, by omega⟩ (by rw [h]; rfl)
  refine ⟨w632269 hL hn hα, w568023 α P hP hα0 k m ι,
    fun hm => w606672 hL hα hP hι hz hm, w090325 α P hα.1 hP ι hz,
    fun w l => ?_, fun v l => ?_, w941762 α P k, w362348 α P k⟩
  · have h := w777965 K w.embedding _ (hz l)
    rw [InfinitePlace.norm_embedding_eq] at h
    refine le_trans (Real.exp_le_exp.mpr ?_) h
    exact neg_le_neg (mul_le_mul_of_nonneg_left (w233417 α P hP k (ι l)) hD.le)
  · refine le_trans (Real.exp_le_exp.mpr ?_) (w727243 v (hz l))
    exact neg_le_neg (mul_le_mul_of_nonneg_left (w233417 α P hP k (ι l)) hD.le)

end w439130.v447140.v804606
