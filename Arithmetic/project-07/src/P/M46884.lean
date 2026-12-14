module
public import P.M52396
public import P.M77049
public import P.M53020
public import P.M50059
public import P.M00611

@[expose] public section

noncomputable section

namespace w439130.w642147

open NumberField Height IsDedekindDomain Real Module w439130.w203918

private def w800300 (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2

private lemma w307855 (n : ℕ) : (w800300 n).card = n.choose 2 := by
  classical
  set P := w800300 n
  have hswap : (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1).card = P.card := by
    refine Finset.card_bij (fun p _ => p.swap) (by simp [P, w800300]) (by simp) ?_
    intro p hp
    exact ⟨p.swap, by simpa [P, w800300] using hp, by simp⟩
  have hunion : P ∪ (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1) =
      (Finset.univ : Finset (Fin n)).offDiag := by
    ext p
    simp only [P, w800300, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_offDiag, ne_eq]
    omega
  have hdisj : Disjoint P (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    simp only [P, w800300, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    omega
  have h2 : P.card * 2 = n * (n - 1) := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.offDiag_card, hswap, Finset.card_univ, Fintype.card_fin] at this
    rw [Nat.mul_sub, mul_one]
    omega
  rw [Nat.choose_two_right, ← h2, Nat.mul_div_cancel _ two_pos]

section w974681

variable {L : Type} [Field L] {n : ℕ}

private lemma w752105 (v : AbsoluteValue L ℝ) {c : ℝ} (hc : 0 ≤ c)
    (w573381 : ∀ s t : L, v (s - t) ≤ c * max (v s) (v t)) (β : Fin n → L) {M : ℝ} (w646646 : 0 ≤ M)
    (hM : ∀ a, v (β a) ≤ M) :
    v ((∏ a, β a) * ∏ p ∈ w800300 n, (β p.1 - β p.2)) ≤
      c ^ (w800300 n).card * M ^ (n + (w800300 n).card) := by
  rw [map_mul, map_prod, map_prod]
  calc (∏ a, v (β a)) * ∏ p ∈ w800300 n, v (β p.1 - β p.2)
      ≤ (∏ _a : Fin n, M) * ∏ _p ∈ w800300 n, c * M := by
        gcongr with a _ p _
        · exact hM a
        · exact (w573381 _ _).trans (by gcongr; exact max_le (hM _) (hM _))
    _ = c ^ (w800300 n).card * M ^ (n + (w800300 n).card) := by
        rw [Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, pow_add]
        ring

private lemma w636294 (v : AbsoluteValue L ℝ) (β : Fin n → L) (Q : L) (E : ℕ) (a₀ : Fin n)
    (h₀ : ∀ a, v (β a) ≤ v (β a₀)) :
    ⨆ a, v ((Q⁻¹ • β ^ E) a) = v (Q⁻¹ * β a₀ ^ E) := by
  have : Nonempty (Fin n) := ⟨a₀⟩
  apply le_antisymm
  · refine ciSup_le fun a => ?_
    simp only [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, map_mul, map_pow]
    gcongr
    exact h₀ a
  · exact le_ciSup_of_le (Finite.bddAbove_range _) a₀ (by simp)

end w974681

section w262670

variable {L : Type} [Field L] [NumberField L]

private lemma w142139 {n : ℕ} (y : Fin n → L) (a₀ : Fin n) (hy : ∀ a, y a ≠ 0) :
    logHeight y = ∑ w : InfinitePlace L, (w.mult : ℝ) * log (⨆ a, w (y a)) +
      ∑ᶠ v : FinitePlace L, log (⨆ a, v (y a)) := by
  have hy0 : y ≠ 0 := fun h => hy a₀ (by simp [h])
  have hinf : ∀ w : InfinitePlace L, 0 < ⨆ a, w (y a) := fun w =>
    lt_of_lt_of_le (InfinitePlace.pos_iff.2 (hy a₀))
      (le_ciSup (f := fun a => w (y a)) (Finite.bddAbove_range _) a₀)
  have hfin : ∀ v : FinitePlace L, 0 < ⨆ a, v (y a) := fun v =>
    lt_of_lt_of_le (FinitePlace.pos_iff.2 (hy a₀))
      (le_ciSup (f := fun a => v (y a)) (Finite.bddAbove_range _) a₀)
  rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hy0,
    Real.log_mul (Finset.prod_ne_zero_iff.2 fun w _ => (pow_pos (hinf w) _).ne')
      (finprod_induction (0 < ·) one_pos (fun _ _ => mul_pos) hfin).ne',
    Real.log_prod fun w _ => (pow_pos (hinf w) _).ne', log_finprod hfin]
  simp only [Real.log_pow]

private lemma w867774 (v : HeightOneSpectrum (𝓞 L)) {z : L} (hz : z ≠ 0) :
    log (FinitePlace.mk v z) = -(w698702 v z : ℝ) * w370835 v := by
  have hinv : FinitePlace.mk v z⁻¹ = (FinitePlace.mk v z)⁻¹ := by
    rw [FinitePlace.coe_apply, map_inv₀]; rfl
  rw [← Real.posLog_sub_posLog_inv, ← hinv, w336708 L v z hz,
    w336708 L v z⁻¹ (inv_ne_zero hz), w249218 L v z]
  push_cast
  rw [neg_neg]
  rcases le_total 0 (w698702 v z : ℝ) with h | h
  · rw [max_eq_left (by linarith), max_eq_right h]; ring
  · rw [max_eq_right (by linarith), max_eq_left h]; ring

private lemma w593259 (v : HeightOneSpectrum (𝓞 L)) : 0 < w370835 v :=
  Real.log_pos (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)

private lemma w978745 (v : HeightOneSpectrum (𝓞 L)) {z : L} (hz : z ≠ 0) (e : ℕ) :
    w698702 v (z ^ e) = e * w698702 v z := by
  induction e with
  | zero => simp [w698702]
  | succ e ih => rw [pow_succ, w633397 L v _ _ (pow_ne_zero _ hz) hz, ih]; push_cast; ring

end w262670

section Local

variable {L : Type} [Field L] [NumberField L] {n : ℕ}

private lemma w175528 [Nonempty (Fin n)] (β : Fin n → L) (hβ : ∀ a, β a ≠ 0) {Q : L} (hQ : Q ≠ 0)
    (w931161 : Q = (∏ a, β a) * ∏ p ∈ w800300 n, (β p.1 - β p.2)) {E : ℕ}
    (hE : E = n + (w800300 n).card) (v : HeightOneSpectrum (𝓞 L)) :
    ∃ a₀, (∀ a, w698702 v (β a₀) ≤ w698702 v (β a)) ∧
      log (⨆ a, FinitePlace.mk v ((Q⁻¹ • β ^ E) a)) =
        ((w698702 v Q - E * w698702 v (β a₀) : ℤ) : ℝ) * w370835 v ∧
      0 ≤ log (⨆ a, FinitePlace.mk v ((Q⁻¹ • β ^ E) a)) := by
  set V := (FinitePlace.mk v).val
  obtain ⟨a₀, ha₀⟩ := Finite.exists_max fun a => V (β a)
  have hsup : ⨆ a, FinitePlace.mk v ((Q⁻¹ • β ^ E) a) = V (Q⁻¹ * β a₀ ^ E) :=
    w636294 V β Q E a₀ ha₀
  have hy : Q⁻¹ * β a₀ ^ E ≠ 0 := mul_ne_zero (inv_ne_zero hQ) (pow_ne_zero _ (hβ a₀))
  refine ⟨a₀, fun a => ?_, ?_, ?_⟩
  · have h := Real.log_le_log (FinitePlace.pos_iff.2 (hβ a)) (ha₀ a)
    change log (FinitePlace.mk v (β a)) ≤ log (FinitePlace.mk v (β a₀)) at h
    rw [w867774 v (hβ a), w867774 v (hβ a₀)] at h
    have h' : (w698702 v (β a₀) : ℝ) ≤ w698702 v (β a) := by nlinarith [w593259 v]
    exact_mod_cast h'
  · rw [hsup]
    change log (FinitePlace.mk v (Q⁻¹ * β a₀ ^ E)) = _
    rw [w867774 v hy, w633397 L v _ _ (inv_ne_zero hQ) (pow_ne_zero _ (hβ a₀)), w249218 L v Q,
      w978745 v (hβ a₀)]
    push_cast
    ring
  · rw [hsup]
    have w573381 : ∀ s t : L, V (s - t) ≤ 1 * max (V s) (V t) := fun s t => by
      rw [one_mul, sub_eq_add_neg]
      have h := FinitePlace.add_le (FinitePlace.mk v) s (-t)
      simpa only [FinitePlace.coe_apply, map_neg_eq_map] using h
    have w227398 := w752105 V zero_le_one w573381 β (V.nonneg _) ha₀
    rw [← w931161, one_pow, one_mul, ← hE] at w227398
    have w332728 : 0 < V Q := V.pos hQ
    apply Real.log_nonneg
    rw [map_mul, map_inv₀, map_pow, inv_mul_eq_div, le_div_iff₀ w332728, one_mul]
    exact w227398

omit [NumberField L] in
private lemma w986449 [Nonempty (Fin n)] (β : Fin n → L) (hβ : ∀ a, β a ≠ 0) {Q : L} (hQ : Q ≠ 0)
    (w931161 : Q = (∏ a, β a) * ∏ p ∈ w800300 n, (β p.1 - β p.2)) {E : ℕ}
    (hE : E = n + (w800300 n).card) (w : InfinitePlace L) :
    -((w800300 n).card * log 2) ≤ log (⨆ a, w ((Q⁻¹ • β ^ E) a)) := by
  set V := w.val
  obtain ⟨a₀, ha₀⟩ := Finite.exists_max fun a => V (β a)
  have hsup : ⨆ a, w ((Q⁻¹ • β ^ E) a) = V (Q⁻¹ * β a₀ ^ E) := w636294 V β Q E a₀ ha₀
  have w573381 : ∀ s t : L, V (s - t) ≤ 2 * max (V s) (V t) := fun s t => by
    rw [sub_eq_add_neg]
    have h := V.add_le s (-t)
    rw [V.map_neg] at h
    linarith [le_max_left (V s) (V t), le_max_right (V s) (V t)]
  have w227398 := w752105 V zero_le_two w573381 β (V.nonneg _) ha₀
  rw [← w931161, ← hE] at w227398
  have w332728 : 0 < V Q := V.pos hQ
  have hM : 0 < V (β a₀) := V.pos (hβ a₀)
  have w463900 := Real.log_le_log w332728 w227398
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at w463900
  rw [hsup, map_mul, map_inv₀, map_pow, Real.log_mul (by positivity) (by positivity), Real.log_inv,
    Real.log_pow]
  linarith

end Local

private lemma w993525 {L : Type} [Field L] {k : ℕ} (ρ : Fin (k + 1) → L) (x : L) :
    w452056 ρ x = (∏ a, (x - v852754 ρ a)⁻¹) *
      ∏ p ∈ w800300 (k + 2), ((x - v852754 ρ p.1)⁻¹ - (x - v852754 ρ p.2)⁻¹) := rfl

private lemma w377979 (k : ℕ) : k + 2 + (w800300 (k + 2)).card = (k + 3).choose 2 := by
  rw [w307855, Nat.choose_succ_succ (k + 2) 1, Nat.choose_one_right]

theorem w109754 : w740857 := by
  intro L _ _ k ρ x T w hρ hx hw
  set β : Fin (k + 2) → L := fun a => (x - v852754 ρ a)⁻¹
  set Q := w452056 ρ x
  set P := (w800300 (k + 2)).card with w799076
  set E := k + 2 + P
  have hβ : ∀ a, β a ≠ 0 := fun a =>
    inv_ne_zero fun h => hx (Finset.prod_eq_zero (Finset.mem_univ a) h)
  have w931161 : Q = (∏ a, β a) * ∏ p ∈ w800300 (k + 2), (β p.1 - β p.2) := w993525 ρ x
  have hQ : Q ≠ 0 := by
    rw [w931161]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun a _ => hβ a)
      (Finset.prod_ne_zero_iff.2 fun p hp => sub_ne_zero.2 fun h => ?_)
    exact (Finset.mem_filter.1 hp).2.ne (hρ.2 (sub_right_injective (inv_injective h)))
  set y : Fin (k + 2) → L := Q⁻¹ • β ^ E with w198322
  have hy : ∀ a, y a ≠ 0 := fun a => by
    simp only [y, Pi.smul_apply, Pi.pow_apply, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero hQ) (pow_ne_zero _ (hβ a))
  set D : HeightOneSpectrum (𝓞 L) → ℝ := fun v => log (⨆ a, FinitePlace.mk v (y a))
  have hH : logHeight y = E * w937487 ρ x := by
    rw [w198322, logHeight_smul_eq_logHeight _ (inv_ne_zero hQ), logHeight_pow]
    rfl
  have hsum : logHeight y = ∑ v : InfinitePlace L, (v.mult : ℝ) * log (⨆ a, v (y a)) + ∑ᶠ v, D v := by
    rw [w142139 y 0 hy]
    congr 1
    exact (finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
      (f := fun v : FinitePlace L => log (⨆ a, v (y a)))).symm
  have w075085 : -(P * log 2) * finrank ℚ L ≤
      ∑ v : InfinitePlace L, (v.mult : ℝ) * log (⨆ a, v (y a)) := by
    rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (w986449 β hβ hQ w931161 rfl v) (Nat.cast_nonneg _)
  have hloc := fun v => w175528 β hβ hQ w931161 (E := E) rfl v
  have hD0 : ∀ v, 0 ≤ D v := fun v => (hloc v).choose_spec.2.2
  have w188873 : ∀ v ∈ T, (w v : ℝ) * w370835 v ≤ D v := by
    intro v w573381
    obtain ⟨a₀, w159613, w107972, -⟩ := hloc v
    have hwv := hw v w573381 (w698702 v (β a₀)) w159613
    rw [← w377979 k] at hwv
    change log (⨆ a, FinitePlace.mk v (y a)) ≥ _
    rw [w107972]
    refine mul_le_mul_of_nonneg_right ?_ (w593259 v).le
    exact_mod_cast hwv
  have w930220 : (Function.support D).Finite := by
    refine ((w445964 L Q hQ).union
      (Set.finite_iUnion fun a => w445964 L (β a) (hβ a))).subset fun v w573381 => ?_
    obtain ⟨a₀, -, w107972, -⟩ := hloc v
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_exists, not_not] at hnot
    apply w573381
    change log (⨆ a, FinitePlace.mk v (y a)) = 0
    rw [w107972, hnot.1, hnot.2 a₀]
    simp
  have hT : ∑ᶠ v ∈ T, (w v : ℝ) * w370835 v ≤ ∑ᶠ v, D v := by
    rw [finsum_mem_def]
    refine finsum_le_finsum (w930220.subset fun v w573381 => ?_) w930220 fun v => ?_
    · by_cases w674706 : v ∈ T
      · rw [Function.mem_support, Set.indicator_of_mem w674706] at w573381
        have h0 : 0 ≤ (w v : ℝ) * w370835 v := mul_nonneg (Nat.cast_nonneg _) (w593259 v).le
        exact ((lt_of_le_of_ne h0 (Ne.symm w573381)).trans_le (w188873 v w674706)).ne'
      · exact absurd (Set.indicator_of_notMem w674706 _) w573381
    · by_cases w674706 : v ∈ T
      · rw [Set.indicator_of_mem w674706]
        exact w188873 v w674706
      · rw [Set.indicator_of_notMem w674706]
        exact hD0 v
  have w795580 : ((k + 3).choose 2 : ℝ) = E := by rw [← w377979 k]
  have hP : ((k + 2).choose 2 : ℝ) = P := by rw [w799076, w307855]
  rw [w795580, hP]
  linarith

end w439130.w642147
