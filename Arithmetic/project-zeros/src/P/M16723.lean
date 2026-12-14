module

public import P.M53369
public import P.M54098
import P.M18360

@[expose] public section

open Polynomial
open scoped BigOperators NNReal
noncomputable section
namespace w357961.w560388.w956726
open w904492 w322504 w903466 w357961.w080701 w357961.w080701.w072085
variable {K : Type} [Field K] {M : w322504.{0} K} (G : w067741 M)

theorem w070662 {J : Type} (s : Finset J) (a : J → K) (c : J → ℤ → K) :
    G.v688623 (fun H => ∑ j ∈ s, a j * c j H) = ∑ j ∈ s, a j • G.v688623 (c j) :=
  G.w061948 fun i => by
    simp only [G.w984951, Finset.sum_mul, smul_mul_assoc, Finset.sum_smul, smul_smul]
theorem w988492 : G.v688623 (fun _ => 0) = 0 := G.w061948 fun i => by simp [G.w984951]
theorem w895265 {c : ℤ → K} {s : Set ℤ} (h : ∀ H ∉ s, c H = 0) : v825352 (G.v688623 c) ≤ v825352 (G.v780494 s) := by
  rw [w210015 (G.w020030 s), w067741.v780494, ← G.w105532]
  congr 1 with H
  by_cases hH : H ∈ s <;> simp [hH, h]

private theorem w079738 (f : M.tov747052.w775052) (v : M.W) : f.1 v ∈ v602622 (v825352 f) :=
  ⟨fun _ => v, trivial, rfl⟩

theorem w863837 {c : ℤ → K} {i : ℤ} (h : ∀ H < i, c H = 0) (v : M.W) :
    (G.v688623 c).1 v ∈ v602622 (G.v494659 i) :=
  w319274 (G.w390620 i ▸ w895265 G fun H hH => h H (not_le.1 hH)) (w079738 _ v)
theorem w593382 {c : ℤ → K} {i : ℤ} (h : ∀ H ≥ i, c H = 0) (v : M.W) :
    (G.v688623 c).1 v ∈ v602622 (G.v269580 i) :=
  w319274 (G.v255247 i ▸ w895265 G fun H hH => h H (not_lt.1 hH)) (w079738 _ v)
theorem w124276 {s : Set ℤ} {v : M.W} (w573381 : (G.v780494 s).1 v = v) {c c' : ℤ → K}
    (h : ∀ H ∈ s, c H = c' H) : (G.v688623 c).1 v = (G.v688623 c').1 v := by
  have e : c * s.indicator 1 = c' * s.indicator 1 :=
    funext fun H => by by_cases hH : H ∈ s <;> simp [hH, h]
  rw [← w573381]
  change (G.v688623 c * G.v780494 s).1 v = (G.v688623 c' * G.v780494 s).1 v
  rw [w067741.v780494, ← G.w105532, ← G.w105532, e]
theorem w312727 (b : ℤ) (n : ℕ) :
    w615494 K (-1) (b + 1) (n + 1) = w615494 K (-1) b n + w615494 K (-1) b (n + 1) := by
  funext i
  simp only [w615494, Pi.add_apply]
  rw [← Int.cast_add, ← Ring.choose_succ_succ, add_assoc]
theorem w553512 {P : ℤ → M.Sub Unit} (anti : Antitone P)
    (h : ∀ n, w426933 P n (G.v688623 (w615494 K (-1) (-1) n))) (R n : ℕ) :
    w426933 P n (G.v688623 (w615494 K (-1) R n)) := by
  induction R generalizing n with
  | zero => exact w538411 G anti h n
  | succ R ih =>
    rcases n with _ | n
    · rw [w072085.w976682, G.w181547]
      exact w426933.v122109
    · rw [Nat.cast_succ, w956726.w312727, G.w249843]
      exact ((ih n).mono anti n.le_succ).add (ih (n + 1))
def v836415 : M.F := G.v204373.v933416 (-(1 / 2))
def w517423 : M.F := G.w'.v933416 (1 / 2)

theorem w693275 (a : ℝ) : (v836415 G).step a = G.v494659 ⌈a⌉ := by
  rw [v836415, w560912.w328518, G.w453511, sub_neg_eq_add, add_sub_cancel_right]
theorem w450662 (a : ℝ) : (w517423 G).step a = G.v269580 (1 - ⌈a⌉) := by
  rw [w517423, w560912.w328518, G.w290717, sub_sub, add_halves, Int.ceil_sub_one, neg_sub]
theorem w931742 : (v836415 G).v463997 + (w517423 G).v463997 = 0 := by
  rw [v836415, w517423, w560912.w669734, w560912.w669734, G.w431398.v463997]
  ring
theorem w604776 (R : ℕ) (m : ℤ) :
    IsCompl ((w381057 R (v836415 G)).step m) ((w381057 R (w517423 G)).step (1 - m)) := by
  rw [← Int.cast_one, ← Int.cast_sub, w408450, w408450, w693275,
    w450662, Int.ceil_intCast, Int.ceil_intCast, sub_sub_cancel]
  split_ifs <;> first | omega | exact isCompl_top_bot | exact isCompl_bot_top | exact G.v538817 m
def w501155 (b : M.F) (R : ℕ) : w527648 M :=
  ⟨w381057 R (v836415 G), w381057 R (w517423 G), w381057 R b, R, w179018 _ _, w179018 _ _,
    w179018 _ _, w604776 G R⟩

theorem w240096 (T : w527648 M) (e : ℕ) : w380327 T.A T.A' T.P e T.R ≤ T.v319415.w915440 e := by
  refine le_iInf (α := M.Sub (Fin e)) fun v => ?_
  intro f hf
  obtain ⟨h₁, h₂⟩ := w862226.1 hf
  fin_cases v
  · refine ⟨f, (w380618 _ _).2 fun j => (h₁ j).1, ?_⟩
    show v089970 M.W (w741098 1 e) f = f
    rw [w593872, v834731]
  · refine ⟨fun j => f j.rev, (w380618 _ _).2 fun j => ?_,
      funext fun i => (w527648.w426811 e _ i).trans (congrArg f (Fin.rev_rev i))⟩
    have h := (h₁ j.rev).2
    rw [show e - 1 - (j.rev : ℕ) = j by rw [Fin.val_rev]; omega] at h
    exact h
  · refine ⟨v089970 M.W (w786356 K e) f, (w380618 _ _).2 fun j => ?_, ?_⟩
    · have h := h₂ j
      rw [w527648.P, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at h
      exact h
    · show v089970 M.W (w741098 (w527648.v259673 K 2) e) _ = f
      rw [w240270, mul_eq_one_comm.1 (w527648.w512252 e), v834731]
def w455305 (K : Type) [Field K] (R m : ℕ) (H : ℤ) : K[X] :=
  if H ∈ Set.Icc (-R : ℤ) R then (X - C 1) ^ m * X ^ (R - H).toNat else 0

variable {R m : ℕ} {H : ℤ}

private theorem w405602 (z : M.F) (n : ℕ) :
    z.step (R - n : ℤ) ≤ (w381057 R z).step ((R : ℝ) - n) := by
  exact_mod_cast w159932 z (R := R) (m := R - n) (by omega)

theorem w140294 (h : H ∈ Set.Icc (-R : ℤ) R) : w455305 K R m H = (X - C 1) ^ m * X ^ (R - H).toNat :=
  if_pos h
theorem w784071 {i : ℕ} (h : H < R - i) : (w455305 K R m H).coeff i = 0 := by
  unfold w455305
  split_ifs
  · rw [coeff_mul_X_pow', if_neg (by omega)]
  · exact coeff_zero i
theorem w856586 {i : ℕ} (h : (R + m : ℤ) - i < H) : (w455305 K R m H).coeff i = 0 := by
  unfold w455305
  split_ifs with hH
  · refine coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt ?_)
    have := natDegree_pow_le_of_le m (natDegree_X_sub_C_le (1 : K))
    have := hH.2
    rw [natDegree_X_pow]
    omega
  · exact coeff_zero i
theorem w761783 : (w455305 K R m H).degree < (2 * R + m + 1 : ℕ) := by
  refine degree_lt_iff_coeff_zero _ _ |>.2 fun i hi => ?_
  by_cases hH : H ∈ Set.Icc (-R : ℤ) R
  · exact w856586 (by have := hH.1; omega)
  · rw [w455305, if_neg hH, coeff_zero]

private theorem w135554 : (w455305 K R m H).natDegree < 2 * R + m + 1 := by
  by_cases h : w455305 K R m H = 0
  · simp [h]
  · exact (natDegree_lt_iff_degree_lt h).2 w761783

theorem w640365 (h : H ∈ Set.Icc (-R : ℤ) R) (j : ℕ) : (taylor 1 (w455305 K R m H)).coeff j =
    if m ≤ j then w615494 K (-1) R (j - m) H else 0 := by
  have hn : (((R - H).toNat : ℕ) : ℤ) = -1 * H + R := by have := h.2; omega
  rw [w140294 h, taylor_mul, taylor_pow, taylor_pow, map_sub, taylor_X, taylor_C,
    add_sub_cancel_right, coeff_X_pow_mul']
  split_ifs
  · simp only [w615494, C_1, coeff_X_add_one_pow]
    rw [← hn, Ring.choose_natCast, Int.cast_natCast]
  · rfl
theorem w934367 (h : H ∈ Set.Icc (-R : ℤ) R) {t : K} (ht : t ≠ 0) :
    (w455305 K R m H).eval t = (t - 1) ^ m * t ^ R * t⁻¹ ^ H := by
  rw [w140294 h, eval_mul, eval_pow, eval_sub, eval_X, eval_C, eval_pow, eval_X, mul_assoc]
  congr 1
  rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 h.2), zpow_sub₀ ht, zpow_natCast, inv_zpow,
    div_eq_mul_inv]
variable (R m) in
def v762676 (v : M.W) (i : Fin (2 * R + m + 1)) : M.W := (G.v688623 fun H => (w455305 K R m H).coeff i).1 v

theorem w729081 (v : M.W) (T : K[X] →ₗ[K] K[X]) (r : ℕ) :
    ∑ i : Fin (2 * R + m + 1), (T (X ^ (i : ℕ))).coeff r • v762676 G R m v i =
      (G.v688623 fun H => (T (w455305 K R m H)).coeff r).1 v := by
  have e : (fun H => (T (w455305 K R m H)).coeff r) = fun H =>
      ∑ i : Fin (2 * R + m + 1), (T (X ^ (i : ℕ))).coeff r * (w455305 K R m H).coeff i := by
    funext H
    conv_lhs => rw [as_sum_range' _ _ w135554]
    rw [map_sum, finset_sum_coeff, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, coeff_smul, smul_eq_mul, mul_comm]
  rw [e, w070662 G]
  simp [v762676]
variable {b : M.F} {v : M.W}

theorem w516983 (low : ∀ n, w426933 (fun l : ℤ => b.step l) n (G.v688623 (w615494 K (-1) (-1) n)))
    (w573381 : (G.v780494 (Set.Icc (-R : ℤ) R)).1 v = v) (hb : v ∈ v602622 (b.step (R - m : ℤ))) :
    v762676 G R m v ∈ (w380327 (w501155 G b R).A (w501155 G b R).A' (w501155 G b R).P (2 * R + m + 1) R).1 := by
  refine w862226.2 ⟨fun i => ⟨w319274 (w405602 _ _) ?_, w319274 (w405602 _ _) ?_⟩, fun j => ?_⟩
  · rw [w693275, Int.ceil_intCast]
    exact w863837 G (fun H hH => w784071 hH) v
  · rw [w450662, Int.ceil_intCast]
    exact w593382 G (fun H hH => w856586 (by have := i.2; omega)) v
  have h := w729081 G v (taylor 1) j (R := R) (m := m)
  simp only [taylor_X_pow, C_1, coeff_X_add_one_pow,
    w124276 G w573381 fun H hH => w640365 hH j] at h
  refine w319274 (w159932 b (m := R - j) (by omega)) ?_
  rw [co, h]
  by_cases hj : m ≤ j
  · have := w553512 G (fun x y hxy => b.anti (Int.cast_le.2 hxy)) low R (j - m) (R - m)
      ⟨fun _ => v, hb, rfl⟩
    rw [show (R - m : ℤ) - ((j - m : ℕ) : ℤ) = R - j by omega] at this
    simp only [hj]
    exact this
  · simp only [hj, if_false, w988492 G]
    exact zero_mem _
theorem w987839 (w573381 : (G.v780494 (Set.Icc (-R : ℤ) R)).1 v = v) {t : K} (ht : t ≠ 0) :
    v089970 M.W (w781849 (t, 1) _) (v762676 G R m v) () =
      ((t - 1) ^ m * t ^ R) • (G.v688623 fun H => t⁻¹ ^ H).1 v := by
  have h := w729081 G v (taylor t) 0 (R := R) (m := m)
  simp only [taylor_coeff_zero, eval_pow, eval_X] at h
  simp only [w830422, w781849, one_pow, mul_one]
  rw [h, w124276 G w573381 (c' := ((t - 1) ^ m * t ^ R) • fun H : ℤ => t⁻¹ ^ H)
    fun H hH => w934367 hH ht, G.w817256]
  rfl
theorem w122942 [Infinite K]
    (low : ∀ n, w426933 (fun l : ℤ => b.step l) n (G.v688623 (w615494 K (-1) (-1) n)))
    (w573381 : (G.v780494 (Set.Icc (-R : ℤ) R)).1 v = v) {l : ℤ} (hl : l ≤ R) (hb : v ∈ v602622 (b.step l))
    {t : K} (h₀ : t ≠ 0) (h₁ : t ≠ 1) :
    (G.v688623 fun H => t⁻¹ ^ H).1 v ∈ v602622 (((w501155 G b R).v319415.v565840.v892529 (t, 1)).step l) := by
  have hp : (w501155 G b R).v319415.w932892 (t, 1) := ⟨by simp, fun v => by
    fin_cases v <;> simp [v999155.v957874, w527648.v319415, w527648.v259673, h₀, add_neg_eq_zero, h₁]⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, l = R - m := ⟨(R - l).toNat, by omega⟩
  have hidx : (w501155 G b R).v319415.v498322 ↑(R - m : ℤ) = 2 * R + m + 1 := by
    simp [v999155.v498322, w527648.w863486, w501155]
    omega
  rw [v999155.w775319 _ hp, v999155.w542641 _ hp, hidx, ← Submodule.smul_mem_iff _
    (mul_ne_zero (pow_ne_zero m (sub_ne_zero.2 h₁)) (pow_ne_zero R h₀)), ← w987839 G w573381 h₀]
  exact ⟨_, w240096 _ _ (w516983 G low w573381 hb), rfl⟩
end w357961.w560388.w956726
