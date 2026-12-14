import P.M74046

open scoped NNReal BigOperators
noncomputable section
namespace w403962.w816080
open w357961 w357961.w075803 w903466 w439130
open w439130.G (w036615 w536022)

section w178761
variable {A : v746865} {d : v622112 A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

omit [Fintype σ] in
private theorem w435107 {κ : ℝ} (hκ : 0 ≤ κ) (x y : σ × Fin n) :
    |v376252 σ n κ x y| ≤ if x.1 = y.1 then (n : ℝ) * κ else 0 := by
  have hm : ((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1 ≤ n := by
    exact_mod_cast (min_le_left _ _).trans_lt x.2.isLt
  unfold v376252
  split_ifs
  · rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by simpa using hm) hκ
  · simp

private theorem w262840 (S : w361980 d n) (v : σ × Fin n → ℝ) :
    w982958.w028521 S v v ≤ n * S.κ * ∑ α, (∑ j, |v (α, j)|) ^ 2 := by
  calc w982958.w028521 S v v = ∑ x, ∑ y, v x * v376252 σ n S.κ x y * v y := rfl
    _ ≤ ∑ x, ∑ y, (if x.1 = y.1 then |v x| * (n * S.κ) * |v y| else 0) := by
        gcongr with x _ y _
        calc v x * v376252 σ n S.κ x y * v y ≤ |v x| * |v376252 σ n S.κ x y| * |v y| := by
              rw [← abs_mul, ← abs_mul]; exact le_abs_self _
          _ ≤ |v x| * (if x.1 = y.1 then (n : ℝ) * S.κ else 0) * |v y| := by
              gcongr; exact w435107 S.w963999 x y
          _ = _ := by split_ifs <;> simp
    _ = ∑ α, ∑ j, ∑ k, |v (α, j)| * (n * S.κ) * |v (α, k)| := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp
    _ = n * S.κ * ∑ α, (∑ j, |v (α, j)|) ^ 2 := by
        simp_rw [Finset.mul_sum, sq, Finset.sum_mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring

private theorem w403157 (S : w361980 d n) (a b : σ × Fin n → ℝ≥0) (B : σ → ℝ) {c : ℝ}
    (hB : ∀ α, ∑ j, |(a (α, j) : ℝ) - b (α, j)| ≤ B α) (hc : 0 ≤ c)
    (h : n * S.κ * ∑ α, B α ^ 2 ≤ c ^ 2) : w982958.w530450 S a b ≤ c := by
  have hsq : ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 ≤ ∑ α, B α ^ 2 := by
    gcongr with α; exact hB α
  have hnk : 0 ≤ (n : ℝ) * S.κ := mul_nonneg n.cast_nonneg S.w963999
  rw [w982958.w530450, ← Real.sqrt_sq hc]
  exact Real.sqrt_le_sqrt ((w262840 S _).trans ((mul_le_mul_of_nonneg_left hsq hnk).trans h))

end w178761

section Weights
variable {n : ℕ}

private theorem w322695 {c : ℝ} (hc : 0 ≤ c) (o : ℕ) :
    ∑ j : Fin n, (if (j : ℕ) = o then c else 0) ≤ c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have h1 : (Finset.univ.filter fun j : Fin n => (j : ℕ) = o).card ≤ 1 :=
    Finset.card_le_one.2 fun a ha b hb => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Fin.ext (ha.trans hb.symm)
  exact mul_le_of_le_one_left hc (by exact_mod_cast h1)

private theorem w286640 {c : ℝ} (hc : 0 ≤ c) (o : ℕ) (f : Fin n → ℝ)
    (hf : ∀ j, f j ≤ (if (j : ℕ) = o then c else 0) + 1) : ∑ j, f j ≤ c + n := by
  calc ∑ j, f j ≤ ∑ j : Fin n, ((if (j : ℕ) = o then c else 0) + 1) := by gcongr with j; exact hf j
    _ = (∑ j : Fin n, if (j : ℕ) = o then c else 0) + n := by rw [Finset.sum_add_distrib]; simp
    _ ≤ c + n := by gcongr; exact w322695 hc o

private theorem w841967 (o i : ℕ) (j : Fin n) :
    (w646265 o i j : ℝ) ≤ (if (j : ℕ) = o then (i : ℝ) else 0) + 1 := by
  unfold w646265
  split_ifs <;> simp

private theorem w310542 (o i : ℕ) : ∑ j : Fin n, (w646265 o i j : ℝ) ≤ i + n :=
  w286640 i.cast_nonneg o _ (w841967 o i)

end Weights

variable {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : w444176 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem w017125 {β : Type} [Fintype β] (M : ℝ) :
    ∑ x : β × Bool, (if x.2 then M else 0) ^ 2 = Fintype.card β * M ^ 2 := by
  simp [Fintype.sum_prod_type]

private theorem w267172 (h : K.w919035) :
    (K.Q : ℝ) ^ 13 + K.Q + 1 ≤ 11 / 10 * (K.Q : ℝ) ^ 13 := by
  have h1 := h.w473987 (i := 1) (j := 13) (by norm_num)
  rw [pow_one] at h1
  linarith [h.w521076]

omit [Fintype ι] [DecidableEq ι] in
private theorem w899580 {s t : w036615 dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) (β : w036615 dep)
    (b : Bool) (j : Fin n) :
    (G.wt dep s t ((β, b), j) : ℝ) ≤ if (j : ℕ) = G.w036615.v879376 β then 1 else 0 := by
  unfold G.wt
  split_ifs <;> simp [(hst β).1, (hst β).2]

theorem w230348 (h : K.w919035) (hs : w554842 K dep τ) :
    w982958.w530450 K.level (w507064 K dep τ) (w717301 K dep τ) ≤
      7 / 10 * (K.Q : ℝ) ^ 2 * K.w014017 := by
  have hc : (Fintype.card (w036615 dep) : ℝ) ≤ K.Q := by exact_mod_cast hs.w345748
  refine w403157 K.level _ _
    (Sum.elim (fun _ => 0) fun x : w536022 dep => if x.2 then 0 else (n : ℝ)) ?_
    (by have := h.w355061; positivity) ?_
  · rintro (x | ⟨β, _ | _⟩)
    · simp [w507064, w717301]
    · calc ∑ j, |(w507064 K dep τ (.inr (β, false), j) : ℝ) -
              w717301 K dep τ (.inr (β, false), j)|
            ≤ ∑ j : Fin n, (1 : ℝ) := by
              gcongr with j
              simpa [w507064, w717301] using w841967 (n := n) (G.w036615.v879376 β) 0 j
        _ = _ := by simp
    · simp [w507064, w717301]
  · have hsum : ∑ α : w028244 K dep,
        (Sum.elim (fun _ => (0 : ℝ)) (fun x : w536022 dep => if x.2 then 0 else (n : ℝ)) α) ^ 2 =
        Fintype.card (w036615 dep) * (n : ℝ) ^ 2 := by
      simp [Fintype.sum_sum_type, Fintype.sum_prod_type]
    rw [hsum]
    have h4 : 0 ≤ (K.Q : ℝ) ^ 4 * K.w014017 ^ 2 := by positivity
    calc n * K.level.κ * (Fintype.card (w036615 dep) * (n : ℝ) ^ 2)
        ≤ (2 / 5 * K.Q * K.w014017 ^ 2) * (K.Q * (K.Q : ℝ) ^ 2) := by
          refine mul_le_mul h.w273181 ?_ (by positivity) (by positivity)
          have := h.w553468
          gcongr
      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 2 * K.w014017) ^ 2 := by nlinarith [h4]

theorem w404939 (h : K.w919035) (hs : w554842 K dep τ) :
    K.w861225 * w982958.w530450 K.level (w507064 K dep τ) 0 ≤ (K.Q : ℝ) ^ 8 *
        K.w014017 * K.J / 2 := by
  have hc : (Fintype.card (w036615 dep) : ℝ) ≤ K.Q := by exact_mod_cast hs.w345748
  have hM := w267172 h
  have w094685 : (K.Q : ℝ) ^ 13 + 1 ≤ 2 * (K.Q : ℝ) ^ 13 := by linarith [h.w429866 13]
  have hgd : w982958.w530450 K.level (w507064 K dep τ) 0 ≤ (K.Q : ℝ) ^ 21 * K.w014017
      / 2 := by
    refine w403157 K.level _ _
      (Sum.elim (fun _ => (K.Q : ℝ) ^ 13 + K.Q + 1) fun _ => 0) ?_
      (by have := h.w355061; positivity) ?_
    · rintro (⟨β, i⟩ | x)
      · have hi : ((i : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 13 := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
        calc ∑ j, |(w507064 K dep τ (.inl (β, i), j) : ℝ) - (0 : ℝ≥0)|
              ≤ ∑ j : Fin n, (w646265 (G.w036615.v879376 β) ((i : ℕ) + 1) j : ℝ) := by
                gcongr with j
                rw [NNReal.coe_zero, sub_zero, NNReal.abs_eq]
                simp only [w507064, w575901]
                split_ifs <;> simp
          _ ≤ (((i : ℕ) + 1 : ℕ) : ℝ) + n := w310542 _ _
          _ ≤ _ := by simp only [Sum.elim_inl]; push_cast; linarith [h.w553468]
      · simp [w507064]
    · have hsum : ∑ α : w028244 K dep,
          (Sum.elim (fun _ => (K.Q : ℝ) ^ 13 + K.Q + 1) (fun _ : w536022 dep => (0 : ℝ)) α) ^ 2 =
          Fintype.card (w036615 dep) * ((K.Q : ℝ) ^ 13 + 1) * ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2 := by
        simp [Fintype.sum_sum_type, Fintype.card_prod]
      rw [hsum]
      have w405886 : 0 ≤ (K.Q : ℝ) ^ 41 * K.w014017 ^ 2 := by positivity
      calc n * K.level.κ * (Fintype.card (w036615 dep) * ((K.Q : ℝ) ^ 13 + 1) *
            ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2)
          ≤ (2 / 5 * K.Q * K.w014017 ^ 2) *
              (K.Q * (2 * (K.Q : ℝ) ^ 13) * (11 / 10 * (K.Q : ℝ) ^ 13) ^ 2) := by
            refine mul_le_mul h.w273181 ?_ (by positivity) (by positivity)
            gcongr
        _ ≤ ((K.Q : ℝ) ^ 21 * K.w014017 / 2) ^ 2 := by
            nlinarith [mul_nonneg (sub_nonneg.2 h.w768790) w405886]
  calc K.w861225 * w982958.w530450 K.level (w507064 K dep τ) 0
      ≤ K.w861225 * ((K.Q : ℝ) ^ 21 * K.w014017 / 2) := by
        gcongr; exact h.w026634.le
    _ = (K.Q : ℝ) ^ 13 * K.w861225 * ((K.Q : ℝ) ^ 8 * K.w014017 / 2) := by ring
    _ = _ := by rw [h.w486559]; ring

theorem w147528 (h : K.w919035) (hs : w554842 K dep τ) (ω : ι → ℝ≥0) :
    w982958.w530450 K.level (w520435 K dep τ ω) 0 ≤ 7 / 10 * (K.Q : ℝ) ^ 14 *
        K.w014017 := by
  have hc : (Fintype.card (w036615 dep) : ℝ) ≤ K.Q := by exact_mod_cast hs.w345748
  have hM := w267172 h
  refine w403157 K.level _ _ (fun x : w536022 dep => if x.2 then (K.Q : ℝ) ^ 13 + K.Q + 1 else 0)
    ?_ (by have := h.w355061; positivity) ?_
  · rintro ⟨β, _ | _⟩
    · simp [w520435]
    · have hr : (w183528 K τ (G.w036615.v153197 β) : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by
        exact_mod_cast (w614258 hs (G.w036615.v153197 β)).2.1
      calc ∑ j, |(w520435 K dep τ ω ((β, true), j) : ℝ) - (0 : ℝ≥0)|
            ≤ ∑ j : Fin n, (w646265 (G.w036615.v879376 β) (w183528 K τ (G.w036615.v153197 β)) j : ℝ) := by
              gcongr with j
              rw [NNReal.coe_zero, sub_zero, NNReal.abs_eq]
              simp only [w520435]
              split_ifs <;> simp
        _ ≤ (w183528 K τ (G.w036615.v153197 β) : ℝ) + n := w310542 _ _
        _ ≤ _ := by simp only [↓reduceIte]; linarith [h.w553468]
  · rw [w017125]
    have w809874 : 0 ≤ (K.Q : ℝ) ^ 28 * K.w014017 ^ 2 := by positivity
    calc n * K.level.κ * (Fintype.card (w036615 dep) * ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2)
        ≤ (2 / 5 * K.Q * K.w014017 ^ 2) * (K.Q * (11 / 10 * (K.Q : ℝ) ^ 13) ^ 2) := by
          refine mul_le_mul h.w273181 ?_ (by positivity) (by positivity)
          gcongr
      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 14 * K.w014017) ^ 2 := by nlinarith [w809874]

theorem w080723 (h : K.w919035) (hs : w554842 K dep τ) (ω : ι → ℝ≥0)
    (hω : ∀ l, ω l = τ l ∨ ω l = 0) :
    w982958.w530450 K.level (w520435 K dep τ ω) (((K.Q ^ 13 : ℕ) : ℝ≥0) • G.wt dep 0
        fun β => ω (G.w036615.v153197 β)) ≤
      7 / 10 * (K.Q : ℝ) ^ 2 * K.w014017 := by
  have hc : (Fintype.card (w036615 dep) : ℝ) ≤ K.Q := by exact_mod_cast hs.w345748
  refine w403157 K.level _ _ (fun x : w536022 dep => if x.2 then 2 + (n : ℝ) else 0) ?_
    (by have := h.w355061; positivity) ?_
  · rintro ⟨β, _ | _⟩
    · simp [w520435, G.wt]
    · refine w286640 (by norm_num) (G.w036615.v879376 β) _ fun j => ?_
      simp only [w520435, G.wt, Pi.smul_apply, smul_eq_mul, ↓reduceIte]
      by_cases hτ : ω (G.w036615.v153197 β) = τ (G.w036615.v153197 β)
      · obtain ⟨-, -, h1, h2⟩ := w614258 hs (G.w036615.v153197 β)
        by_cases hj : (j : ℕ) = G.w036615.v879376 β
        · simp only [hτ, hj, w646265, ↓reduceIte]
          push_cast
          rw [abs_le]
          constructor <;> linarith
        · simp only [hτ, hj, w646265, ↓reduceIte, mul_zero]
          split_ifs <;> simp
      · simp only [hτ, ↓reduceIte]
        rw [(hω _).resolve_left hτ]
        split_ifs <;> norm_num
  · rw [w017125]
    have h4 : 0 ≤ (K.Q : ℝ) ^ 4 * K.w014017 ^ 2 := by positivity
    have hn2 : 2 + (n : ℝ) ≤ 11 / 10 * K.Q := by linarith [h.w553468, h.w768790]
    calc n * K.level.κ * (Fintype.card (w036615 dep) * (2 + (n : ℝ)) ^ 2)
        ≤ (2 / 5 * K.Q * K.w014017 ^ 2) * (K.Q * (11 / 10 * (K.Q : ℝ)) ^ 2) := by
          refine mul_le_mul h.w273181 ?_ (by positivity) (by positivity)
          gcongr
      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 2 * K.w014017) ^ 2 := by nlinarith [h4]

theorem w255425 (h : K.w919035) (hs : w554842 K dep τ) (N : ℕ) (s t : w036615 dep → ℝ≥0)
    (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) :
    w982958.w530450 K.level ((N : ℝ≥0) • G.wt dep s t) 0 ≤ N * (9 / 10 * K.Q * K.w014017)
        ∧
      ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q := by
  have hc : (Fintype.card (w036615 dep) : ℝ) ≤ K.Q := by exact_mod_cast hs.w345748
  have hcard : ∑ _x : w536022 dep, (1 : ℝ) = 2 * Fintype.card (w036615 dep) := by
    simp [Fintype.card_prod]
    ring
  constructor
  · refine w403157 K.level _ _ (fun _ : w536022 dep => (N : ℝ)) ?_
      (by have := h.w355061; positivity) ?_
    · rintro ⟨β, b⟩
      calc ∑ j, |(((N : ℝ≥0) • G.wt dep s t) ((β, b), j) : ℝ) - (0 : ℝ≥0)|
            ≤ ∑ j : Fin n, (N : ℝ) * (if (j : ℕ) = G.w036615.v879376 β then 1 else 0) := by
              gcongr with j
              rw [NNReal.coe_zero, sub_zero, NNReal.abs_eq, Pi.smul_apply, smul_eq_mul,
                NNReal.coe_mul, NNReal.coe_natCast]
              gcongr
              exact w899580 hst β b j
        _ ≤ N := by simpa using w322695 (n := n) N.cast_nonneg (G.w036615.v879376 β)
    · have hsum : ∑ _x : w536022 dep, (N : ℝ) ^ 2 = 2 * Fintype.card (w036615 dep) * (N : ℝ) ^ 2 := by
        rw [← hcard, Finset.sum_mul, one_mul]
      rw [hsum]
      have h2 : 0 ≤ (N : ℝ) ^ 2 * (K.Q : ℝ) ^ 2 * K.w014017 ^ 2 := by positivity
      calc n * K.level.κ * (2 * Fintype.card (w036615 dep) * (N : ℝ) ^ 2)
          ≤ (2 / 5 * K.Q * K.w014017 ^ 2) * (2 * K.Q * (N : ℝ) ^ 2) := by
            refine mul_le_mul h.w273181 ?_ (by positivity) (by positivity)
            gcongr
        _ ≤ ((N : ℝ) * (9 / 10 * K.Q * K.w014017)) ^ 2 := by nlinarith [h2]
  · calc ∑ x, (G.wt (n := n) dep s t x : ℝ)
          = ∑ α : w536022 dep, ∑ j : Fin n, (G.wt dep s t (α, j) : ℝ) := Fintype.sum_prod_type _
      _ ≤ ∑ _α : w536022 dep, (1 : ℝ) := by
          gcongr with α
          exact (Finset.sum_le_sum fun j _ => w899580 hst α.1 α.2 j).trans
            (w322695 zero_le_one _)
      _ = 2 * Fintype.card (w036615 dep) := hcard
      _ ≤ 2 * K.Q := by linarith

end w403962.w816080
