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
    G.v688623 (fun H => ∑ j ∈ s, a j * c j H) = ∑ j ∈ s, a j • G.v688623 (c j) := G.w061948 fun i => by
  simp only [G.w984951, Finset.sum_mul, smul_mul_assoc, Finset.sum_smul, smul_smul]

theorem w988492 : G.v688623 (fun _ => 0) = 0 := G.w061948 fun i => by rw [G.w984951, zero_smul, zero_mul]

theorem w895265 {c : ℤ → K} {s : Set ℤ} (h : ∀ H ∉ s, c H = 0) : v825352 (G.v688623 c) ≤ v825352 (G.v780494 s) := by
  rw [w210015 (G.w020030 s), w067741.v780494, ← G.w105532]
  congr 1
  funext H
  by_cases hH : H ∈ s
  · simp [hH]
  · simp [h H hH]

theorem w863837 {c : ℤ → K} {i : ℤ} (h : ∀ H < i, c H = 0) (v : M.W) : (G.v688623 c).1 v ∈ v602622 (G.v494659 i) := by
  rw [G.w390620]
  exact w895265 G (fun H hH => h H (by simpa using hH)) ⟨fun _ => v, trivial, rfl⟩

theorem w593382 {c : ℤ → K} {i : ℤ} (h : ∀ H ≥ i, c H = 0) (v : M.W) : (G.v688623 c).1 v ∈ v602622 (G.v269580 i) := by
  rw [G.v255247]
  exact w895265 G (fun H hH => h H (by simpa using hH)) ⟨fun _ => v, trivial, rfl⟩

theorem w124276 {s : Set ℤ} {v : M.W} (w573381 : (G.v780494 s).1 v = v) {c c' : ℤ → K} (h : ∀ H ∈ s, c H = c' H) :
    (G.v688623 c).1 v = (G.v688623 c').1 v := by
  have : G.v688623 c * G.v780494 s = G.v688623 c' * G.v780494 s := by
    rw [w067741.v780494, ← G.w105532, ← G.w105532]
    congr 1
    funext H
    by_cases hH : H ∈ s
    · simp [hH, h H hH]
    · simp [hH]
  have := LinearMap.congr_fun (congrArg Subtype.val this) v
  change (G.v688623 c).1 ((G.v780494 s).1 v) = (G.v688623 c').1 ((G.v780494 s).1 v) at this
  rwa [w573381] at this

theorem w312727 (b : ℤ) (n : ℕ) :
    w615494 K (-1) (b + 1) (n + 1) = w615494 K (-1) b n + w615494 K (-1) b (n + 1) := by
  funext i
  simp only [w615494, Pi.add_apply]
  rw [← Int.cast_add, ← Ring.choose_succ_succ, add_assoc]

theorem w553512 {P : ℤ → M.Sub Unit} (anti : Antitone P)
    (h : ∀ n, w426933 P n (G.v688623 (w615494 K (-1) (-1) n))) (R n : ℕ) : w426933 P n (G.v688623 (w615494 K (-1) R n)) := by
  induction R generalizing n with
  | zero => exact w538411 G anti h n
  | succ R ih =>
    cases n with
    | zero => rw [w976682, G.w181547]; exact w426933.v122109
    | succ n =>
      rw [Nat.cast_succ, w312727, G.w249843]
      exact ((ih n).mono anti n.le_succ).add (ih (n + 1))

def v836415 : M.F := G.v204373.v933416 (-(1 / 2))
def w517423 : M.F := G.w'.v933416 (1 / 2)

theorem w693275 (a : ℝ) : (v836415 G).step a = G.v494659 ⌈a⌉ := by
  rw [v836415, w560912.w328518, G.w453511]
  congr 2
  ring

theorem w450662 (a : ℝ) : (w517423 G).step a = G.v269580 (1 - ⌈a⌉) := by
  rw [w517423, w560912.w328518, G.w290717, show a - 1 / 2 - 1 / 2 = a - 1 by ring, Int.ceil_sub_one, neg_sub]

theorem w931742 : (v836415 G).v463997 + (w517423 G).v463997 = 0 := by
  rw [v836415, w517423, w560912.w669734, w560912.w669734, G.w431398.v463997]
  ring

theorem w604776 (R : ℕ) (m : ℤ) : IsCompl ((w381057 R (v836415 G)).step m) ((w381057 R (w517423 G)).step (1 - m)) := by
  rw [show 1 - (m : ℝ) = (1 - m : ℤ) by push_cast; rfl, w408450, w408450]
  rcases le_or_gt m (-R) with h | h
  · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact isCompl_top_bot
  rcases le_or_gt m R with h' | h'
  · rw [ite_eq_right h.not_ge, ite_eq_left h', ite_eq_right (by omega), ite_eq_left (by omega), w693275, w450662,
      Int.ceil_intCast, Int.ceil_intCast, sub_sub_cancel]
    exact G.v538817 m
  · rw [ite_eq_right h.not_ge, ite_eq_right h'.not_ge, ite_eq_left (by omega)]
    exact isCompl_bot_top

def w501155 (b : M.F) (R : ℕ) : w527648 M :=
  ⟨w381057 R (v836415 G), w381057 R (w517423 G), w381057 R b, R, w179018 _ _, w179018 _ _, w179018 _ _,
    w604776 G R⟩

theorem w240096 (T : w527648 M) (e : ℕ) : w380327 T.A T.A' T.P e T.R ≤ T.v319415.w915440 e := by
  intro f hf
  obtain ⟨h₀, h₁⟩ := w862226.1 hf
  refine w322504.w487361.2 fun v => ?_
  fin_cases v
  · refine ⟨f, (w380618 _ _).2 fun j => (h₀ j).1, ?_⟩
    change v089970 M.W (w741098 1 e) f = f
    rw [w593872, v834731]
  · refine ⟨fun j => f j.rev, (w380618 _ _).2 fun j => ?_, funext fun i => ?_⟩
    · have := (h₀ j.rev).2
      rwa [show e - 1 - j.rev = j by rw [Fin.val_rev]; omega] at this
    · exact (w527648.w426811 e _ i).trans (by rw [Fin.rev_rev])
  · refine ⟨v089970 M.W (w786356 K e) f, (w380618 _ _).2 fun j => ?_, ?_⟩
    · have := h₁ j
      rwa [w527648.P, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this
    · change v089970 M.W (w741098 (w527648.v259673 K 2) e) _ = f
      rw [w240270, mul_eq_one_comm.1 (w527648.w512252 e), v834731]

def w455305 (K : Type) [Field K] (R m : ℕ) (H : ℤ) : K[X] :=
  if H ∈ Set.Icc (-R : ℤ) R then (X - C 1) ^ m * X ^ (R - H).toNat else 0

variable {R m : ℕ} {H : ℤ}

theorem w140294 (h : H ∈ Set.Icc (-R : ℤ) R) : w455305 K R m H = (X - C 1) ^ m * X ^ (R - H).toNat := ite_eq_left h

theorem w784071 {i : ℕ} (h : H < R - i) : (w455305 K R m H).coeff i = 0 := by
  rw [w455305]
  split_ifs with hH
  · rw [coeff_mul_X_pow', ite_eq_right (by omega)]
  · rfl

theorem w856586 {i : ℕ} (h : (R + m : ℤ) - i < H) : (w455305 K R m H).coeff i = 0 := by
  rw [w455305]
  split_ifs with hH
  · refine coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt ?_)
    rw [natDegree_pow, natDegree_X_sub_C, natDegree_X_pow]
    have := hH.2
    omega
  · rfl

theorem w761783 : (w455305 K R m H).degree < (2 * R + m + 1 : ℕ) := by
  refine (degree_lt_iff_coeff_zero _ _).2 fun i hi => ?_
  by_cases hH : H ∈ Set.Icc (-R : ℤ) R
  · exact w856586 (by have := hH.1; omega)
  · rw [w455305, ite_eq_right hH, coeff_zero]

theorem w640365 (h : H ∈ Set.Icc (-R : ℤ) R) (j : ℕ) : (taylor 1 (w455305 K R m H)).coeff j =
    if m ≤ j then w615494 K (-1) R (j - m) H else 0 := by
  rw [w140294 h, taylor_mul, taylor_pow, map_sub, taylor_X, taylor_C, add_sub_cancel_right, taylor_X_pow,
    coeff_X_pow_mul', C_1, coeff_X_add_one_pow, w615494,
    show -1 * H + R = ((R - H).toNat : ℕ) by have := h.2; omega, Ring.choose_natCast, Int.cast_natCast]

theorem w934367 (h : H ∈ Set.Icc (-R : ℤ) R) {t : K} (ht : t ≠ 0) :
    (w455305 K R m H).eval t = (t - 1) ^ m * t ^ R * t⁻¹ ^ H := by
  rw [w140294 h, eval_mul, eval_pow, eval_pow, eval_sub, eval_X, eval_C, mul_assoc, ← zpow_natCast t (R - H).toNat,
    Int.toNat_of_nonneg (by have := h.2; omega), zpow_sub₀ ht, zpow_natCast, inv_zpow, div_eq_mul_inv]

variable (R m) in
def v762676 (v : M.W) (i : Fin (2 * R + m + 1)) : M.W := (G.v688623 fun H => (w455305 K R m H).coeff i).1 v

theorem w729081 (v : M.W) (T : K[X] →ₗ[K] K[X]) (r : ℕ) :
    ∑ i : Fin (2 * R + m + 1), (T (X ^ (i : ℕ))).coeff r • v762676 G R m v i =
      (G.v688623 fun H => (T (w455305 K R m H)).coeff r).1 v := by
  simp only [← v522024.w033844 T w761783 r]
  rw [w070662]
  simp [v762676]

variable {b : M.F} {v : M.W}

theorem w516983 (low : ∀ n, w426933 (fun l : ℤ => b.step l) n (G.v688623 (w615494 K (-1) (-1) n)))
    (w573381 : (G.v780494 (Set.Icc (-R : ℤ) R)).1 v = v) (hb : v ∈ v602622 (b.step (R - m : ℤ))) :
    v762676 G R m v ∈ (w380327 (w501155 G b R).A (w501155 G b R).A' (w501155 G b R).P (2 * R + m + 1) R).1 := by
  refine w862226.2 ⟨fun i => ⟨?_, ?_⟩, fun j => ?_⟩
  · refine w319274 ?_ (w863837 G (i := R - (i : ℕ)) (fun H => w784071) v)
    have := w159932 (R := R) (v836415 G) (m := R - (i : ℕ)) (by omega)
    rwa [w693275, Int.ceil_intCast, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this
  · refine w319274 ?_ (w593382 G (i := 1 - (R - (2 * R + m + 1 - 1 - i : ℕ)))
      (fun H hH => w856586 (by have := i.2; omega)) v)
    have := w159932 (R := R) (w517423 G) (m := R - (2 * R + m + 1 - 1 - i : ℕ)) (by omega)
    rwa [w450662, Int.ceil_intCast, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this
  · have w210605 := w729081 G (R := R) (m := m) v (taylor 1) j
    simp only [taylor_X_pow, C_1, coeff_X_add_one_pow] at w210605
    rw [co, w210605, w124276 G w573381 fun H hH => w640365 hH j]
    refine w319274 (w159932 b (by omega)) ?_
    split_ifs with hj
    · have anti : Antitone fun l : ℤ => b.step l := fun _ _ h => b.anti (Int.cast_le.2 h)
      have := w553512 G anti low R (j - m) (R - m) ⟨fun _ => v, hb, rfl⟩
      rwa [show (R - m - (j - m : ℕ) : ℤ) = R - j by omega] at this
    · rw [w988492]
      exact zero_mem _

theorem w987839 (w573381 : (G.v780494 (Set.Icc (-R : ℤ) R)).1 v = v) {t : K} (ht : t ≠ 0) :
    v089970 M.W (w781849 (t, 1) _) (v762676 G R m v) () = ((t - 1) ^ m * t ^ R) • (G.v688623 fun H => t⁻¹ ^ H).1 v := by
  have := w729081 G (R := R) (m := m) v (taylor t) 0
  simp only [taylor_coeff_zero, eval_pow, eval_X] at this
  simp only [w830422, w781849, one_pow, mul_one]
  rw [this, w124276 G w573381 (c' := ((t - 1) ^ m * t ^ R) • fun H => t⁻¹ ^ H) fun H hH => w934367 hH ht,
    G.w817256]
  rfl

theorem w122942 [Infinite K] (low : ∀ n, w426933 (fun l : ℤ => b.step l) n (G.v688623 (w615494 K (-1) (-1) n)))
    (w573381 : (G.v780494 (Set.Icc (-R : ℤ) R)).1 v = v) {l : ℤ} (hl : l ≤ R) (hb : v ∈ v602622 (b.step l)) {t : K} (h₀ : t ≠ 0)
    (h₁ : t ≠ 1) : (G.v688623 fun H => t⁻¹ ^ H).1 v ∈ v602622 (((w501155 G b R).v319415.v565840.v892529 (t, 1)).step l) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, l = R - m := ⟨(R - l).toNat, by omega⟩
  have off : (w501155 G b R).v319415.w932892 (t, 1) := by
    refine ⟨by simp, fun v => ?_⟩
    fin_cases v <;> simp [v999155.v957874, w527648.v319415, w527648.v259673, h₀, ← sub_eq_add_neg, sub_eq_zero, h₁]
  have idx : (w501155 G b R).v319415.v498322 (R - m : ℤ) = 2 * R + m + 1 := by
    rw [v999155.v498322, w527648.w863486, Int.ceil_intCast, show (w501155 G b R).R = R from rfl]
    omega
  have unit : (t - 1) ^ m * t ^ R ≠ 0 := mul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 h₁)) (pow_ne_zero _ h₀)
  rw [v999155.w775319 _ off, v999155.w542641 _ off, idx, ← Submodule.smul_mem_iff _ unit, ← w987839 G w573381 h₀]
  exact ⟨_, w240096 (w501155 G b R) _ (w516983 G low w573381 hb), rfl⟩

end w357961.w560388.w956726
