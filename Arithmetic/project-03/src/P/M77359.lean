import P.M02744
import P.M82744

namespace w595962

open w242173.K Matrix Complex w439130.w611278

private theorem w010636 {g : ℕ} {j k i : Fin g}
    (h : (Pi.single j 1 + Pi.single k 1 : Fin g → ℝ) i ≠ 0) : i = j ∨ i = k := by
  by_contra! n
  simp [n.1, n.2] at h

theorem w447565 (g : ℕ) : (of fun s t : Option (w574215 g) =>
    w825032 t (s.elim 0 fun p => Pi.single p.1.1 1 + Pi.single p.1.2 1)).det ≠ 0 := by
  intro h
  obtain ⟨x, x₀, hx⟩ := exists_mulVec_eq_zero_iff.2 h
  have h₀ : x none = 0 := by simpa [mulVec, dotProduct, w825032] using congrFun hx none
  have key (s : w574215 g) (d : s.1.1 ≠ s.1.2 → ∀ p : w574215 g, p.1.1 = p.1.2 → x (some p) = 0) :
      x (some s) = 0 := by
    have e := congrFun hx (some s)
    simp only [mulVec, dotProduct, of_apply, Fintype.sum_option, h₀, mul_zero, zero_add, w825032,
      Option.elim, Pi.zero_apply] at e
    rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ s) fun p _ ne => ?_] at e
    · refine (mul_eq_zero.1 e).resolve_left
        (mul_ne_zero (ofReal_ne_zero.2 (ne_of_gt ?_)) (ofReal_ne_zero.2 (ne_of_gt ?_))) <;>
        simp only [Pi.add_apply, Pi.single_apply, ite_true] <;> split_ifs <;> norm_num
    · by_contra n
      have a := w010636 (ofReal_ne_zero.1 (left_ne_zero_of_mul (left_ne_zero_of_mul n)))
      have b := w010636 (ofReal_ne_zero.1 (right_ne_zero_of_mul (left_ne_zero_of_mul n)))
      have c : ¬(p.1.1 = s.1.1 ∧ p.1.2 = s.1.2) := fun c => ne (Subtype.ext (Prod.ext c.1 c.2))
      have u := p.2
      have v := s.2
      exact right_ne_zero_of_mul n (d (by omega) p (by omega))
  refine x₀ (funext fun s => ?_)
  obtain _ | s := s
  exacts [h₀, key s fun _ p e => key p fun n => (n e).elim]

private theorem w923457 (g n : ℕ) {C d r : ℝ} (hd : 0 < d) (hr : 0 < r) : ∃ N : ℕ, ∀ M, N ≤ M →
    w493923 g ≤ M ∧ (2 : ℝ) ≤ M ∧ C * Real.exp (-((g + 2) * M)) ≤ d * (1 / M ^ 2) ^ n ∧
      n * (Real.pi * (g ^ 2 * (2 / M) ^ 2)) ≤ r := by
  have h₁ := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * n)).comp tendsto_natCast_atTop_atTop).const_mul |C|
  have h₂ := ((((tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).pow 2).const_mul ((g : ℝ) ^ 2)).const_mul
    Real.pi).const_mul (n : ℝ)
  rw [mul_zero] at h₁
  rw [zero_pow two_ne_zero, mul_zero, mul_zero, mul_zero] at h₂
  refine Filter.eventually_atTop.1 ?_
  filter_upwards [Filter.eventually_ge_atTop (w493923 g), Filter.eventually_ge_atTop 2,
    h₁.eventually (ge_mem_nhds hd), h₂.eventually (ge_mem_nhds hr)] with M a b c e
  have b' : (2 : ℝ) ≤ M := by exact_mod_cast b
  refine ⟨a, b', ?_, e⟩
  rw [one_div, inv_pow, ← pow_mul, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_assoc, mul_comm (Real.exp _)]
  refine le_trans ?_ c
  have : (0 : ℝ) ≤ (g + 1) * M := by positivity
  simp only [Function.comp]
  gcongr
  exacts [le_abs_self C, by linarith]

theorem w973953 (g : ℕ) {r : ℝ} (hr : 0 < r) : ∃ N : ℕ, ∀ M, N ≤ M → ∃ c > (0 : ℝ),
    ∀ Ω : Matrix (Fin g) (Fin g) ℂ, v354052 Ω → ∃ f : Frame g M,
      c * Real.exp (-(r * w090844 Ω)) ≤ ‖w283965 Ω fun i => v749107 (f i)‖ := by
  let y : Option (w574215 g) → Fin g → ℝ := fun s => s.elim 0 fun p => Pi.single p.1.1 1 + Pi.single p.1.2 1
  let m : Option (w574215 g) → Fin g → ℤ := fun s => s.elim 0 fun p => Pi.single p.1.1 1 + Pi.single p.1.2 1
  have hm : ∀ k i, (m k i : ℝ) = y k i ∧ |y k i| ≤ 2 := by
    rintro (_ | k) i
    · simp [m, y]
    · simp only [m, y, Option.elim, Pi.add_apply, Pi.single_apply]
      split_ifs <;> norm_num
  let n := Fintype.card (Option (w574215 g))
  let d := ‖(of fun s t => w825032 t (y s)).det‖
  have hd : 0 < d / 2 := half_pos (norm_pos_iff.2 (w447565 g))
  obtain ⟨N, hN⟩ := w923457 g n (C := n.factorial * (n * 2 ^ n)) hd hr
  refine ⟨N, fun M hM => ?_⟩
  obtain ⟨M₁, M₂, M₃, M₄⟩ := hN M hM
  have M₀ : (0 : ℝ) < M := by linarith
  have := NeZero.mk (Nat.cast_pos.1 M₀).ne'
  refine ⟨d / 2 * (1 / M ^ 2) ^ n, by positivity, fun Ω h => ?_⟩
  let v : Option (w574215 g) → Fin g → ℝ := fun k i => y k i / M
  have w573381 : ∀ k i, |v k i| ≤ 2 / M := fun k i => by
    rw [abs_div, abs_of_pos M₀]
    exact div_le_div_of_nonneg_right (hm k i).2 M₀.le
  choose c hc hc' using fun k => w484776 (NeZero.ne M) 0 (m k)
  simp only [zero_add, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, fun k i => (hm k i).1] at hc'
  let A : Matrix (w529675 (Fin g) M) (Option (w574215 g)) ℂ := of fun b j => w769181 Ω (v749107 b) j
  obtain ⟨I, hI⟩ := Finite.exists_max fun I : Option (w574215 g) → w529675 (Fin g) M => ‖(A.submatrix I id).det‖
  let γ := fun k => w210963 Ω 0 (v k)
  have γ₀ : ∀ k, γ k ≠ 0 := fun k => w384488 _
  let B : Matrix (Option (w574215 g)) (Option (w574215 g)) ℂ := of fun k j => (of c * A) k j / γ k
  let S : Matrix (Option (w574215 g)) (Option (w574215 g)) ℂ := of fun k j => w825032 j (v k)
  have hS : d * (1 / M ^ 2) ^ n ≤ ‖S.det‖ := by
    have e := det_mul_row (fun j : Option (w574215 g) => j.elim (1 : ℂ) fun _ => 1 / M ^ 2)
      (of fun s t => w825032 t (y s))
    rw [show S = _ from ?_, e, norm_mul, mul_comm, norm_prod]
    · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [show n = Finset.univ.card from rfl, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) ?_
      rintro (_ | j) -
      · simpa using inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
      · simp
    · ext k (_ | j)
      · simp [S, w825032]
      · simp only [S, v, w825032, of_apply, Option.elim]
        push_cast
        ring
  have hB := w486749 (A := S) (B := B) (δ := Real.exp (-((g + 2) * M))) (fun k j => by
      obtain _ | j := j
      · simp [S, w825032]
      · have le := fun i => (w573381 k i).trans ((div_le_one M₀).2 M₂)
        simpa [S, w825032] using (mul_le_of_le_one_left (abs_nonneg _) (le j.1.1)).trans (le j.1.2))
    (fun k j => by
      have e := h.w930849 M₁ (w573381 k) (w681752 j) 0
      rw [← hc' k Ω _ _ h.v834982 (w681752 j)] at e
      simp only [B, S, A, of_apply, mul_apply, w769181]
      rwa [div_sub' (γ₀ k), norm_div, div_le_iff₀ (norm_pos_iff.2 (γ₀ k)), mul_comm (γ k)])
    (Real.exp_pos _).le (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
  have hB' : d / 2 * (1 / M ^ 2) ^ n ≤ ‖B.det‖ := by
    have e := norm_sub_norm_le S.det B.det
    rw [norm_sub_rev] at e
    rw [← mul_assoc] at hB
    linarith
  have hγ : Real.exp (-(r * w090844 Ω)) ≤ ‖∏ k, γ k‖ := by
    simp only [norm_prod, γ, w083103, ← Real.exp_sum, Real.exp_le_exp]
    refine le_trans ?_ (Finset.sum_le_sum fun k _ =>
      neg_le_neg (mul_le_mul_of_nonneg_left (h.w822495 (w573381 k)) Real.pi_pos.le))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_neg, neg_le_neg_iff, ← mul_assoc, ← mul_assoc,
      mul_assoc _ Real.pi]
    exact mul_le_mul_of_nonneg_right M₄ (Finset.sum_nonneg fun i _ => le_trans (by norm_num) (h.w524889 i))
  have e : (of c * A).det = (∏ k, γ k) * B.det := by
    rw [← det_mul_column]
    congr 1
    ext k j
    simp only [B, of_apply, mul_div_cancel₀ _ (γ₀ k)]
  have le := w561347 (of c) A hc hI (norm_nonneg _)
  rw [e, norm_mul, mul_comm] at le
  exact ⟨I, (mul_le_mul hB' hγ (Real.exp_pos _).le (norm_nonneg _)).trans le⟩

end w595962
