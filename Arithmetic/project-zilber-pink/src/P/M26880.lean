import P.M76023

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w581521.w209888.w297913
open Matrix Finset

variable {n : ℕ}
theorem v034202 (u : ℝ) (R : ℕ) : max u 0 ^ 2 - max (u - R) 0 ^ 2 ≤ 2 * ∑ x ∈ range R, max (u - x) 0 ∧
    2 * ∑ x ∈ range R, max (u - x) 0 ≤ max (u + 1) 0 ^ 2 - max (u - R + 1) 0 ^ 2 := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ, Nat.cast_succ, ← sub_sub, sub_add_cancel]
    obtain ⟨a, b⟩ := ih
    generalize u - R = v at *
    constructor
    · rcases max_cases v 0 with c | c <;> rcases max_cases (v - 1) 0 with d | d <;> rw [c.1] at a ⊢ <;> rw [d.1] <;> nlinarith [c.2, d.2]
    · rcases max_cases v 0 with c | c <;> rcases max_cases (v + 1) 0 with d | d <;> rw [d.1] at b <;> rw [c.1] <;> nlinarith [c.2, d.2]
theorem w755921 {u s : Fin n → ℝ} {C r : ℝ} (c : 0 ≤ C) (w575353 : 0 ≤ r) (hr : ∀ k, s k ≤ r)
    (h : ∀ J : Finset _, ∃ J' : Finset _, J'.card = J.card ∧ ∑ k ∈ J, u k ≤ ∑ k ∈ J', s k + C) :
    ∑ k, max (u k) 0 ^ 2 ≤ ∑ k, max (s k + 1) 0 ^ 2 + 2 * C * (r + C + 1) := by
  have p : ∀ x, ∑ k, max (u k - x) 0 ≤ ∑ k, max (s k - x) 0 + C := fun x => by
    obtain ⟨J, a, b⟩ := h {k | x < u k}
    have e1 : ∑ k, max (u k - x) 0 = ∑ k with x < u k, (u k - x) := by
      rw [sum_filter]; exact sum_congr rfl fun k _ => by split_ifs; exacts [max_eq_left (by linarith), max_eq_right (by linarith)]
    have e2 : ∑ k ∈ J, (s k - x) ≤ ∑ k, max (s k - x) 0 := (sum_le_sum fun k _ => le_max_left _ _).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => le_max_right _ _)
    rw [sum_sub_distrib, sum_const] at e1 e2
    rw [a] at e2; linarith
  have q : ∀ k, max (u k - ⌈r + C⌉₊) 0 = 0 := fun k => max_eq_right (by
    obtain ⟨J, a, b⟩ := h {k}
    obtain ⟨j, rfl⟩ := card_eq_one.1 a
    simp only [sum_singleton] at b
    linarith [hr j, Nat.le_ceil (r + C)])
  have e1 := sum_le_sum fun k (_ : k ∈ univ) => (v034202 (u k) ⌈r + C⌉₊).1
  have e2 := sum_le_sum fun k (_ : k ∈ univ) => (v034202 (s k) ⌈r + C⌉₊).2.trans (sub_le_self _ (sq_nonneg _))
  have w694113 := sum_le_sum fun (x : ℕ) (_ : x ∈ range ⌈r + C⌉₊) => p x
  rw [← mul_sum, sum_comm] at e1 e2
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at w694113
  simp only [q, zero_pow two_ne_zero, sub_zero] at e1
  nlinarith [Nat.ceil_lt_add_one (add_nonneg w575353 c)]
theorem w569409 {u s : Fin n → ℝ} {C r : ℝ} (c : 0 ≤ C) (w575353 : 0 ≤ r) (hr : ∀ k, |s k| ≤ r) (t : ∑ k, s k ≤ ∑ k, u k + C)
    (h : ∀ J : Finset _, ∃ J' : Finset _, J'.card = J.card ∧ ∑ k ∈ J, u k ≤ ∑ k ∈ J', s k + C) :
    ∑ k, u k ^ 2 ≤ ∑ k, s k ^ 2 + (2 * n + 8 * C * (2 * C + 1)) * (r + 1) := by
  have a := w755921 c w575353 (fun k => (abs_le.1 (hr k)).2) h
  have b := w755921 (u := fun k => -u k) (s := fun k => -s k) (C := 2 * C) (by linarith) w575353 (fun k => neg_le.1 (abs_le.1 (hr k)).1) fun J => by
    obtain ⟨J', a, b⟩ := h Jᶜ
    refine ⟨J'ᶜ, by rw [card_compl, a, ← card_compl, compl_compl], ?_⟩
    rw [sum_neg_distrib, sum_neg_distrib]
    linarith [sum_add_sum_compl J u, sum_add_sum_compl J' s]
  have e1 : ∑ k, u k ^ 2 = ∑ k, (max (u k) 0 ^ 2 + max (-u k) 0 ^ 2) := sum_congr rfl fun k _ => by
    rcases le_total (u k) 0 with d | d
    · rw [max_eq_right d, max_eq_left (neg_nonneg.2 d)]; ring
    · rw [max_eq_left d, max_eq_right (neg_nonpos.2 d)]; ring
  have e2 : ∑ k, (max (s k + 1) 0 ^ 2 + max (-s k + 1) 0 ^ 2) ≤ ∑ k, (s k ^ 2 + 2 * (r + 1)) := sum_le_sum fun k _ => by
    have := abs_le.1 (hr k)
    rcases max_cases (s k + 1) 0 with c | c <;> rcases max_cases (-s k + 1) 0 with d | d <;> rw [c.1, d.1] <;> nlinarith [c.2, d.2]
  rw [sum_add_distrib] at e1 e2
  rw [sum_add_distrib, sum_const, card_fin, nsmul_eq_mul] at e2
  nlinarith [mul_nonneg c w575353, mul_nonneg c c, mul_nonneg (mul_nonneg c c) w575353]

variable {K : Type} [NormedField K] [IsUltrametricDist K] {c c' : ℝ} {A B : Matrix (Fin n) (Fin n) K}
theorem w982220 (a : w732326 c A) (b : w732326 c' B) : w732326 (c * c') (A * B) := fun i j => by
  have p := (norm_nonneg _).trans (a i j)
  rw [mul_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg p ((norm_nonneg _).trans (b i j))) fun k _ =>
    (norm_mul_le _ _).trans (mul_le_mul (a i k) (b k j) (norm_nonneg _) p)
theorem v743440 {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι K} (p : 0 ≤ c) (h : ∀ i j, ‖M i j‖ ≤ c) :
    ‖M.det‖ ≤ c ^ Fintype.card ι := by
  rw [det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun σ _ => ?_
  rw [norm_units_zsmul, norm_prod, ← card_univ, ← prod_const]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => h _ _
theorem v891008 {ι : Type} [Fintype ι] [DecidableEq ι] (p : 0 ≤ c) (a : w732326 c A) (b : w732326 c B) (d : Fin n → K) (I J : ι → Fin n)
    (h : ((A * diagonal d * B).submatrix I J).det ≠ 0) : ∃ ρ : ι → Fin n, ρ.Injective ∧
      ‖((A * diagonal d * B).submatrix I J).det‖ ≤ c ^ (2 * Fintype.card ι) * ∏ i, ‖d (ρ i)‖ := by
  have e : ((A * diagonal d * B).submatrix I J).det = ∑ ρ : ι → Fin n, (∏ i, A (I i) (ρ i) * d (ρ i)) * (B.submatrix ρ J).det := by
    rw [show (A * diagonal d * B).submatrix I J = fun i => ∑ r, (A (I i) r * d r) • fun j => B r (J j) by
      ext i j; simp [mul_apply (M := A * diagonal d)]]
    exact ((detRowAlternating (n := ι) (R := K)).toMultilinearMap.map_sum _).trans (sum_congr rfl fun ρ _ =>
      (detRowAlternating (n := ι) (R := K)).toMultilinearMap.map_smul_univ _ _)
  obtain ⟨ρ, -, q⟩ := IsUltrametricDist.exists_norm_finset_sum_le_of_nonempty ⟨I, mem_univ I⟩
    fun ρ : ι → Fin n => (∏ i, A (I i) (ρ i) * d (ρ i)) * (B.submatrix ρ J).det
  rw [← e] at q
  refine ⟨ρ, fun i j r => by_contra fun m => h (norm_le_zero_iff.1 (q.trans_eq ?_)), q.trans ?_⟩
  · rw [det_zero_of_row_eq m (funext fun k => by simp [r]), mul_zero, norm_zero]
  · rw [norm_mul, prod_mul_distrib, norm_mul, norm_prod, norm_prod, two_mul, pow_add, mul_right_comm]
    refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ (v743440 p fun _ _ => b _ _) (norm_nonneg _) (by positivity)) (by positivity)
    rw [← card_univ, ← prod_const]
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => a _ _
def w597595 (c : ℝ) (a : GL (Fin n) K) : Prop := w732326 c a.1 ∧ w732326 c a⁻¹.1
omit [IsUltrametricDist K] in
theorem w597595.v308409 {a : GL (Fin n) K} (h : w597595 c a) : w597595 c a⁻¹ := ⟨h.2, h.1⟩
theorem w597595.mul {a b : GL (Fin n) K} (h : w597595 c a) (h' : w597595 c' b) : w597595 (c * c') (a * b) :=
  ⟨w982220 h.1 h'.1, by rw [_root_.mul_inv_rev, mul_comm c]; exact w982220 h'.2 h.2⟩
theorem w881442 {π : Fin n → Fin n} (h : w732326 1 A) (t : ∀ i j, i ≤ j → A (π i) j = if i = j then 1 else 0) :
    π.Bijective ∧ ∃ U : GL (Fin n) K, U.1 = A ∧ w597595 1 U := by
  have b : π.Bijective := Finite.injective_iff_bijective.1 fun i j e => by
    by_contra m
    wlog l : i ≤ j generalizing i j
    · exact this j i e.symm (Ne.symm m) (le_of_not_ge l)
    have := t i j l
    rw [e, t j j le_rfl, if_pos rfl, if_neg m] at this
    exact one_ne_zero this
  have d := det_permute (Equiv.ofBijective π b) A
  replace d := ((det_of_lowerTriangular (A.submatrix _ id) fun i j (l : i < j) => (t i j l.le).trans (if_neg l.ne)).trans
    (prod_eq_one fun i _ => (t i i le_rfl).trans (if_pos rfl))).symm.trans d
  have u : IsUnit A.det := IsUnit.of_mul_eq_one_right _ d.symm
  refine ⟨b, nonsingInvUnit A u, rfl, h, fun i j => ?_⟩
  change ‖A⁻¹ i j‖ ≤ 1
  rw [Matrix.inv_def, Ring.inverse_eq_inv', ← eq_inv_of_mul_eq_one_left d.symm, Matrix.smul_apply, smul_eq_mul, norm_mul, adjugate_apply]
  refine mul_le_one₀ (IsUltrametricDist.norm_intCast_le_one K _) (norm_nonneg _) ((v743440 zero_le_one fun x y => ?_).trans_eq (one_pow _))
  rw [updateRow_apply]; split_ifs
  · rw [Pi.single_apply]; split_ifs <;> simp
  · exact h _ _
theorem w707136 (g : GL (Fin n) K) : ∃ (d : Fin n → K) (π : Fin n → Fin n) (U V : GL (Fin n) K), (∀ k, d k ≠ 0) ∧ π.Bijective ∧ w597595 1 U ∧
    w597595 1 V ∧ g.1 = U.1 * diagonal d * V.1 ∧ ∀ i j, i ≤ j → U.1 (π i) j = if i = j then 1 else 0 := by
  rcases n.eq_zero_or_pos with rfl | n0
  · exact ⟨1, id, 1, 1, fun i => i.elim0, Function.bijective_id, ⟨fun i => i.elim0, fun i => i.elim0⟩, ⟨fun i => i.elim0, fun i => i.elim0⟩,
      Subsingleton.elim _ _, fun i => i.elim0⟩
  haveI : Nonempty (Fin n) := ⟨⟨0, n0⟩⟩
  choose p hp using fun M : Matrix (Fin n) (Fin n) K => Finite.exists_max fun q : Fin n × Fin n => ‖M q.1 q.2‖
  obtain ⟨G, w586492, w648733⟩ : ∃ G : ℕ → Matrix (Fin n) (Fin n) K, G 0 = g.1 ∧ ∀ k i j, G (k + 1) i j =
      G k i j - G k i (p (G k)).2 * G k (p (G k)).1 j / G k (p (G k)).1 (p (G k)).2 :=
    ⟨fun k => k.rec g.1 fun _ M => of fun i j => M i j - M i (p M).2 * M (p M).1 j / M (p M).1 (p M).2, rfl, fun _ _ _ => rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ → K, ∀ k, G k (p (G k)).1 (p (G k)).2 = d k := ⟨_, fun _ => rfl⟩
  simp only [hd] at w648733
  have le : ∀ k i j, ‖G k i j / d k‖ ≤ 1 := fun k i j => norm_div (G k i j) _ ▸ div_le_one_of_le₀ (hd k ▸ hp (G k) (i, j)) (norm_nonneg _)
  have row : ∀ i k, (∀ j, G k i j = 0) → ∀ k', k ≤ k' → ∀ j, G k' i j = 0 := fun i k h k' l =>
    Nat.le_induction h (fun m _ ih j => by rw [w648733, ih, ih]; simp) k' l
  have col : ∀ j k, (∀ i, G k i j = 0) → ∀ k', k ≤ k' → ∀ i, G k' i j = 0 := fun j k h k' l =>
    Nat.le_induction h (fun m _ ih i => by rw [w648733, ih, ih]; simp) k' l
  have dec : G n = 0 → g.1 = (of fun i (k : Fin n) => G k i (p (G k)).2 / d k) * diagonal (fun k : Fin n => d k) *
      (of fun j (k : Fin n) => G k (p (G k)).1 j / d k)ᵀ := fun z => ext fun i j => by
    have := sum_range_sub' (fun k => G k i j) n
    rw [z, w586492, Matrix.zero_apply, sub_zero, sum_range] at this
    rw [mul_apply, ← this]
    refine sum_congr rfl fun k _ => ?_
    rw [w648733, mul_diagonal, transpose_apply, of_apply, of_apply]
    by_cases e : d k = 0
    · simp [e]
    · field_simp; ring
  have d0 : ∀ k : Fin n, d k ≠ 0 := fun k e => by
    have := dec (ext fun i => row i k (fun j => norm_le_zero_iff.1 ((hp (G k) (i, j)).trans_eq (by rw [hd, e, norm_zero]))) n k.2.le)
    exact g.det_ne_zero (by rw [this, det_mul, det_mul, det_diagonal, prod_eq_zero (mem_univ k) e, mul_zero, zero_mul])
  have r1 := fun k : Fin n => row (p (G k)).1 (k + 1) fun j => by rw [w648733, hd, mul_div_cancel_left₀ _ (d0 k), sub_self]
  have c1 := fun k : Fin n => col (p (G k)).2 (k + 1) fun i => by rw [w648733, hd, mul_div_cancel_right₀ _ (d0 k), sub_self]
  have t1 : ∀ i j : Fin n, i ≤ j → G j (p (G i)).1 (p (G j)).2 / d j = if i = j then 1 else 0 := fun i j l => by
    split_ifs with e
    exacts [by rw [e, hd, div_self (d0 j)], by rw [r1 i j (lt_of_le_of_ne l e), zero_div]]
  obtain ⟨b, U, u1, w780697⟩ := w881442 (A := of fun i (k : Fin n) => G k i (p (G k)).2 / d k) (fun _ _ => le _ _ _) t1
  obtain ⟨-, V, v1, v2⟩ := w881442 (A := of fun j (k : Fin n) => G k (p (G k)).1 j / d k) (π := fun i => (p (G i)).2)
    (fun _ _ => le _ _ _) fun i j l => by
      rw [of_apply]; split_ifs with e
      exacts [by rw [e, hd, div_self (d0 j)], by rw [c1 i j (lt_of_le_of_ne l e), zero_div]]
  refine ⟨fun k => d k, _, U, ⟨V.1ᵀ, V⁻¹.1ᵀ, by rw [← transpose_mul, V.inv_mul, transpose_one], by
    rw [← transpose_mul, V.mul_inv, transpose_one]⟩, d0, b, w780697, ⟨fun i j => v2.1 j i, fun i j => v2.2 j i⟩, ?_, u1 ▸ t1⟩
  rw [u1]; change _ = _ * V.1ᵀ; rw [v1]
  exact dec (ext fun i j => by obtain ⟨k, rfl⟩ := b.2 i; exact r1 k n k.2 j)
theorem v387518 {t d d' : Fin n → K} {π : Fin n → Fin n} {U a b : GL (Fin n) K} {r : ℝ} (c1 : 1 ≤ c) (t0 : ∀ k, t k ≠ 0) (d0 : ∀ k, d k ≠ 0)
    (d1 : ∀ k, d' k ≠ 0) (hπ : π.Bijective) (u : w597595 1 U) (tr : ∀ i j, i ≤ j → U.1 (π i) j = if i = j then 1 else 0) (ha : w597595 c a)
    (hb : w597595 c b) (e : diagonal t * U.1 * diagonal d = a.1 * diagonal d' * b.1) (w575353 : 0 ≤ r) (hr : ∀ k, |Real.log ‖d' k‖| ≤ r) :
    ∑ k, (Real.log ‖d k‖ + Real.log ‖t (π k)‖) ^ 2 ≤ ∑ k, Real.log ‖d' k‖ ^ 2 +
      (2 * n + 8 * (2 * n * Real.log c) * (2 * (2 * n * Real.log c) + 1)) * (r + 1) := by
  have w702372 := Real.log_nonneg c1
  have c0 : 0 < c := by linarith
  have lp : ∀ {ι : Type} (J : Finset ι) (x : ι → K), (∀ k, x k ≠ 0) → Real.log ‖∏ k ∈ J, x k‖ = ∑ k ∈ J, Real.log ‖x k‖ ∧
      0 < ‖∏ k ∈ J, x k‖ := fun J x h => ⟨by rw [norm_prod, Real.log_prod fun k _ => norm_ne_zero_iff.2 (h k)],
        norm_pos_iff.2 (prod_ne_zero_iff.2 fun k _ => h k)⟩
  refine w569409 (by positivity) w575353 hr ?_ fun J => ?_
  · have q : diagonal d' = a⁻¹.1 * (diagonal t * U.1 * diagonal d) * b⁻¹.1 := by rw [e]; simp [mul_assoc]
    have q := congrArg (fun M => ‖det M‖) q
    simp only [det_mul, det_diagonal, norm_mul] at q
    have := Real.log_le_log (lp _ _ d1).2 (q.trans_le (show _ ≤ c ^ n * (‖∏ k, t k‖ * 1 * ‖∏ k, d k‖) * c ^ n by
      gcongr
      exacts [by simpa using v743440 c0.le ha.2, by simpa using v743440 zero_le_one u.1, by simpa using v743440 c0.le hb.2]))
    have p1 := (lp univ _ t0).2
    have p2 := (lp univ _ d0).2
    rw [mul_one, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul p1.ne' p2.ne', (lp _ _ d1).1, (lp _ _ t0).1, (lp _ _ d0).1, Real.log_pow] at this
    rw [sum_add_distrib, hπ.sum_comp fun k => Real.log ‖t k‖]; linarith
  · have q : ((a.1 * diagonal d' * b.1).submatrix (fun i : J => π i) Subtype.val).det = ∏ i : J, d i * t (π i) := by
      rw [← e, det_of_lowerTriangular]
      · exact prod_congr rfl fun i _ => by simp [tr i i le_rfl, mul_comm]
      · intro i j l
        have l : i.1 < j.1 := l
        simp [tr i j l.le, l.ne]
    have z := lp univ _ fun i : J => mul_ne_zero (d0 i) (t0 (π i))
    obtain ⟨ρ, w674330, w399631⟩ := v891008 c0.le ha.1 hb.1 d' _ _ (q ▸ norm_pos_iff.1 z.2)
    refine ⟨univ.map ⟨ρ, w674330⟩, by simp, ?_⟩
    rw [q, ← norm_prod] at w399631
    have y := lp univ _ fun i : J => d1 (ρ i)
    have := Real.log_le_log z.2 w399631
    rw [Real.log_mul (by positivity) y.2.ne', z.1, y.1, Real.log_pow] at this
    rw [sum_map, ← sum_coe_sort J]
    simp only [norm_mul, Real.log_mul (norm_ne_zero_iff.2 (d0 _)) (norm_ne_zero_iff.2 (t0 _))] at this
    have : ((2 * Fintype.card J : ℕ) : ℝ) ≤ 2 * n := by exact_mod_cast Nat.mul_le_mul_left 2 (by simpa using card_le_univ J)
    change _ ≤ ∑ i, Real.log ‖d' (ρ i)‖ + _
    nlinarith

theorem w280832 : w123404 := by
  intro K _ _ n G c₀ w133764
  choose d π U V d0 hπ hU hV dec tr using w707136 (K := K) (n := n)
  obtain ⟨Q, hQ⟩ : ∃ Q : GL (Fin n) K → ℝ, ∀ g, ∑ k, Real.log ‖d g k‖ ^ 2 = Q g := ⟨_, fun _ => rfl⟩
  have w085426 : ∀ g r, 0 ≤ r → Q g ≤ r ^ 2 → ∀ k, |Real.log ‖d g k‖| ≤ r := fun g r w575353 h k => abs_le_of_sq_le_sq
    ((single_le_sum (f := fun k => Real.log ‖d g k‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ k)).trans (hQ g ▸ h)) w575353
  have w097175 : ∀ c (a : GL (Fin n) K), w597595 c a → w597595 (max c 1) a := fun c a h =>
    ⟨fun i j => (h.1 i j).trans (le_max_left _ _), fun i j => (h.2 i j).trans (le_max_left _ _)⟩
  have main : ∀ c, ∃ L, 0 ≤ L ∧ ∀ (g a b : GL (Fin n) K) (t d' : Fin n → K) r, (∀ k, t k ≠ 0) → (∀ k, d' k ≠ 0) → w597595 (max c 1) a →
      w597595 (max c 1) b → diagonal t * g.1 = a.1 * diagonal d' * b.1 → 0 ≤ r → (∀ k, |Real.log ‖d' k‖| ≤ r) →
      ∑ k, (Real.log ‖d g k‖ + Real.log ‖t (π g k)‖) ^ 2 ≤ ∑ k, Real.log ‖d' k‖ ^ 2 + L * (r + 1) := fun c =>
    ⟨_, by have := Real.log_nonneg (le_max_right c 1); positivity, fun g a b t d' r t0 d1 ha hb e =>
      v387518 (le_max_right _ _) t0 (d0 g) d1 (hπ g) (hU g) (tr g) ha (mul_one (max c 1) ▸ hb.mul (hV g).v308409) (by
        rw [Units.val_mul, ← mul_assoc, ← e, dec g]; simp [mul_assoc])⟩
  obtain ⟨L, w702372, hL⟩ := main c₀
  obtain ⟨k, w450000, hk⟩ : ∃ k, 0 ≤ k ∧ ∀ T r, 0 ≤ r → T ≤ 2 + L * (r + 2) → 4 * T + L * (T + 1 + 1) ≤ k * (r + 1) :=
    ⟨(4 + L) * (2 + 2 * L) + 2 * L, by positivity, fun T r w575353 h => by
      nlinarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4 + L), mul_nonneg w702372 w575353, mul_nonneg (mul_nonneg w702372 w702372) w575353]⟩
  refine ⟨Real.exp (k + 3), fun Δ le ⟨R, hR⟩ => ?_⟩
  have desc : ∀ r, 0 ≤ r → ∀ h₀ ∈ G, (∀ δ ∈ Δ, Q (h₀⁻¹ * δ * h₀) ≤ r ^ 2) → ∃ h ∈ G, ∀ δ ∈ Δ, Q (h⁻¹ * δ * h) ≤ k * (r + 1) := by
    intro r w575353 h₀ m₀ b₀
    have w236842 : BddBelow {x | ∃ h ∈ G, ∀ δ ∈ Δ, Q (h⁻¹ * δ * h₀) ≤ x} := ⟨0, fun x ⟨h, _, q⟩ =>
      le_trans (hQ _ ▸ sum_nonneg fun _ _ => sq_nonneg _) (q 1 Δ.one_mem)⟩
    obtain ⟨x, ⟨h, m, q⟩, x1⟩ := Real.lt_sInf_add_pos (s := {x | ∃ h ∈ G, ∀ δ ∈ Δ, Q (h⁻¹ * δ * h₀) ≤ x}) ⟨_, h₀, m₀, b₀⟩ one_pos
    have w838305 := csInf_le w236842 ⟨h₀, m₀, b₀⟩
    refine ⟨h, m, fun δ hδ => ?_⟩
    obtain ⟨a, w845128, t, mt, b, -, dg, e, a1, a2, w747348, w583709⟩ := w133764 _ (mul_mem (mul_mem (inv_mem m) (le hδ)) m)
    obtain ⟨τ, hτ⟩ : ∃ τ, t.1 = diagonal τ := ⟨_, dg.diagonal_diag.symm⟩
    have t0 : ∀ k, τ k ≠ 0 := fun k => prod_ne_zero_iff.1 (det_diagonal (d := τ) ▸ hτ ▸ t.det_ne_zero) k (mem_univ k)
    have w109547 : t⁻¹.1 = diagonal fun k => (τ k)⁻¹ := Units.inv_eq_of_mul_eq_one_right (by
      rw [hτ, diagonal_mul_diagonal, ← diagonal_one]; exact congrArg _ (funext fun k => mul_inv_cancel₀ (t0 k)))
    obtain ⟨δ', m', q'⟩ : ∃ δ' ∈ Δ, x - 2 < Q ((h * a * t)⁻¹ * δ' * h₀) := by_contra fun c => by
      push Not at c
      linarith [csInf_le w236842 ⟨_, mul_mem (mul_mem m w845128) mt, c⟩]
    have one : ∀ (g s a : GL (Fin n) K) (σ : Fin n → K), ∀ ε ∈ Δ, s.1 = diagonal σ → (∀ k, σ k ≠ 0) → w597595 c₀ a →
        s * g = a * (h⁻¹ * ε * h₀) → ∑ k, (Real.log ‖d g k‖ + Real.log ‖σ (π g k)‖) ^ 2 ≤ x + L * (r + 1 + 1) :=
      fun g s a σ ε w470490 e1 s0 ha e2 => by
      have p := q ε w470490
      generalize h⁻¹ * ε * h₀ = g' at e2 p
      exact (hL g (a * U g') (V g') σ (d g') (r + 1) s0 (d0 _) (mul_one (max c₀ 1) ▸ (w097175 _ _ ha).mul (hU _))
        ⟨fun i j => ((hV _).1 i j).trans (le_max_right _ _), fun i j => ((hV _).2 i j).trans (le_max_right _ _)⟩ (by
          rw [← e1, ← Units.val_mul, e2, Units.val_mul, Units.val_mul, mul_assoc a.1, mul_assoc a.1, ← dec g']) (by linarith)
        (w085426 _ _ (by linarith) (p.trans (by nlinarith)))).trans (by rw [hQ]; linarith)
    have s1 := one ((h * a * t)⁻¹ * δ' * h₀) t a⁻¹ _ δ' m' hτ t0 ⟨a2, a1⟩ (by group)
    have s2 := one ((h * a * t)⁻¹ * δ' * h₀) t⁻¹ b _ (δ⁻¹ * δ') (mul_mem (inv_mem hδ) m') w109547 (fun k => inv_ne_zero (t0 k)) ⟨w747348, w583709⟩ (by
      rw [show b = (t * t)⁻¹ * a⁻¹ * (h⁻¹ * δ * h) by rw [e, sq]; group]; group)
    have w624511 := add_le_add s1 s2
    simp only [norm_inv, Real.log_inv, ← sum_add_distrib, show ∀ u v : ℝ, (u + v) ^ 2 + (u + -v) ^ 2 = 2 * (u ^ 2 + v ^ 2) from
      fun _ _ => by ring] at w624511
    rw [← mul_sum, sum_add_distrib, hQ, (hπ _).sum_comp fun k => Real.log ‖τ k‖ ^ 2] at w624511
    have w886459 := hL (h⁻¹ * δ * h) a b 1 (fun k => τ k ^ 2) (∑ k, Real.log ‖τ k‖ ^ 2 + 1) (fun _ => one_ne_zero)
      (fun k => pow_ne_zero _ (t0 k)) (w097175 _ _ ⟨a1, a2⟩) (w097175 _ _ ⟨w747348, w583709⟩) (by
        rw [e, show diagonal (1 : Fin n → K) = 1 from diagonal_one, one_mul, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, hτ,
          diagonal_pow]; rfl) (by positivity) fun k => by
      have := single_le_sum (f := fun k => Real.log ‖τ k‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ k)
      rw [norm_pow, Real.log_pow, abs_le]; push_cast; constructor <;> nlinarith [sq_nonneg (Real.log ‖τ k‖ - 1), sq_nonneg (Real.log ‖τ k‖ + 1)]
    simp only [Pi.one_apply, norm_one, Real.log_one, add_zero, hQ, norm_pow, Real.log_pow, mul_pow, ← mul_sum] at w886459
    refine w886459.trans (le_trans (by norm_num) (hk (∑ k, Real.log ‖τ k‖ ^ 2) r w575353 (by linarith)))
  obtain ⟨L', l1, hL'⟩ := main R
  have w236842 : BddBelow {r | 0 ≤ r ∧ ∃ h ∈ G, ∀ δ ∈ Δ, Q (h⁻¹ * δ * h) ≤ r ^ 2} := ⟨0, fun _ h => h.1⟩
  obtain ⟨r, ⟨w575353, h, m, q⟩, r1⟩ := Real.lt_sInf_add_pos (s := {r | 0 ≤ r ∧ ∃ h ∈ G, ∀ δ ∈ Δ, Q (h⁻¹ * δ * h) ≤ r ^ 2})
    ⟨L' + 1, by linarith, 1, G.one_mem, fun δ m => by
      have := hL' δ δ 1 1 1 0 (fun _ => one_ne_zero) (fun _ => one_ne_zero) (w097175 _ _ ⟨hR δ m, hR _ (inv_mem m)⟩)
        (w097175 _ _ ⟨hR 1 Δ.one_mem, hR _ (inv_mem Δ.one_mem)⟩) (by simp [show diagonal (1 : Fin n → K) = 1 from diagonal_one]) le_rfl
        (fun _ => by simp)
      simp only [Pi.one_apply, norm_one, Real.log_one, add_zero, hQ] at this
      rw [_root_.inv_one, one_mul, mul_one]
      norm_num at this; nlinarith⟩ one_pos
  obtain ⟨h', m', q'⟩ := desc r w575353 h m q
  have s := Real.sq_sqrt (show 0 ≤ k * (r + 1) by positivity)
  have := csInf_le w236842 ⟨Real.sqrt_nonneg _, h', m', fun δ a => (q' δ a).trans_eq s.symm⟩
  have r2 : r ≤ k + 3 := by
    by_contra c
    nlinarith [Real.sqrt_nonneg (k * (r + 1))]
  refine ⟨h, m, fun δ a => ?_⟩
  rw [dec (h⁻¹ * δ * h), ← one_mul (Real.exp _), ← mul_one (1 * _)]
  refine w982220 (w982220 (hU _).1 fun i j => ?_) (hV _).1
  rw [diagonal_apply]; split_ifs
  · exact (Real.le_exp_log _).trans (Real.exp_le_exp.2 ((abs_le.1 (w085426 _ r w575353 (q δ a) i)).2.trans r2))
  · rw [norm_zero]; positivity

end w581521.w209888.w297913
