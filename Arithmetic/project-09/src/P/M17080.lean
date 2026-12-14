module

public import P.M07097
public import P.M39329
public import P.M56262

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace w357961.w080701.w072085
open w904492 w322504 w903466
variable {K : Type} [Field K] {M : w322504.{0} K}

theorem v720589 {c : ℕ → ℕ → ℝ} (hc : ∀ s d, 0 ≤ c s d) {T s₀ W : ℕ} (hW : 0 < W) (hT : s₀ + 2 * W ≤ T)
    {S : ℝ} (hS : ∑ t ∈ Finset.range T, ∑ s ∈ Finset.range (t + 1), c s (t + 1 - s) ≤ S) :
    ∃ a < W, ∃ u < W, (W : ℝ) ^ 2 * c (s₀ + a) (u + 1) ≤ S := by
  by_contra hcon
  push Not at hcon
  have ne : (Finset.range W).Nonempty := Finset.nonempty_range_iff.2 hW.ne'
  have h₁ : ∑ _a ∈ Finset.range W, ∑ _u ∈ Finset.range W, S <
      ∑ a ∈ Finset.range W, ∑ u ∈ Finset.range W, (W : ℝ) ^ 2 * c (s₀ + a) (u + 1) :=
    Finset.sum_lt_sum_of_nonempty ne fun a ha => Finset.sum_lt_sum_of_nonempty ne fun u hu =>
      hcon a (Finset.mem_range.1 ha) u (Finset.mem_range.1 hu)
  have h₂ : ∑ a ∈ Finset.range W, ∑ u ∈ Finset.range W, c (s₀ + a) (u + 1) ≤ S := by
    refine le_trans ?_ hS
    simp only [Finset.range_eq_Ico]
    rw [← Finset.sum_Ico_Ico_comm]
    calc ∑ a ∈ Finset.Ico 0 W, ∑ u ∈ Finset.Ico 0 W, c (s₀ + a) (u + 1)
        = ∑ s ∈ Finset.Ico s₀ (W + s₀), ∑ u ∈ Finset.range W, c s (u + 1) := by
          rw [← Finset.range_eq_Ico, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      _ ≤ ∑ s ∈ Finset.Ico s₀ (W + s₀), ∑ t ∈ Finset.Ico s T, c s (t + 1 - s) := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hs := Finset.mem_Ico.1 hs
          rw [Finset.sum_Ico_eq_sum_range]
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega : W ≤ T - s))
            fun u _ _ => hc _ _).trans_eq (Finset.sum_congr rfl fun u _ => ?_)
          rw [show s + u + 1 - s = u + 1 by omega]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (by omega) (by omega))
          fun s _ _ => Finset.sum_nonneg fun t _ => hc _ _
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at h₁
  nlinarith [sq_nonneg (W : ℝ)]

structure w527648 (M : w322504.{0} K) where
  x₀ : M.F
  x' : M.F
  x₁ : M.F
  R : ℕ
  w472858 : w327685 x₀ R
  w318804 : w327685 x' R
  w212942 : w327685 x₁ R
  compl : ∀ m : ℤ, IsCompl (x₀.step m) (x'.step (1 - m))

namespace w527648
variable (T : w527648 M)

def v259673 (K : Type) [Field K] : Fin 3 → Matrix (Fin 2) (Fin 2) K := ![1, !![0, 1; 1, 0], !![1, -1; 0, 1]]

theorem w496228 (v : Fin 3) : (v259673 K v).det ≠ 0 := by fin_cases v <;> simp [v259673, Matrix.det_fin_two]

theorem w248646 : Pairwise fun v w => v259673 K v 0 0 * v259673 K w 0 1 ≠ v259673 K v 0 1 * v259673 K w 0 0 := by
  intro v w h
  fin_cases v <;> fin_cases w <;> simp_all [v259673]

theorem w706488 (v : Fin 3) : w327685 (![T.x₀, T.x', T.x₁] v) T.R := by
  fin_cases v
  exacts [T.w472858, T.w318804, T.w212942]

def v319415 : v999155 M 3 := ⟨v259673 K, w496228, w248646, ![T.x₀, T.x', T.x₁], fun _ => T.R, T.w706488⟩
def A (i : ℕ) : M.Sub Unit := T.x₀.step (T.R - i)
def A' (i : ℕ) : M.Sub Unit := T.x'.step (T.R - i)
def P (l : ℤ) : M.Sub Unit := T.x₁.step l

theorem w894628 : Monotone T.A := fun i j h => T.x₀.anti (by gcongr)
theorem w145614 : Monotone T.A' := fun i j h => T.x'.anti (by gcongr)
theorem w863486 : T.v319415.w492462 = 3 * T.R := by simp [v999155.w492462, v319415]

theorem w960625 {e i : ℕ} (he : e ≤ 2 * T.R) (hi : i < e) : T.A i ⊓ T.A' (e - 1 - i) = ⊥ := by
  have h := (T.compl (T.R - i)).inf_eq_bot
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at h
  refine le_bot_iff.1 ((inf_le_inf_left _ (T.x'.anti ?_)).trans h.le)
  have : e - 1 - i + i + 1 ≤ 2 * T.R := by omega
  have : ((e - 1 - i : ℕ) : ℝ) + i + 1 ≤ 2 * T.R := by exact_mod_cast this
  linarith

theorem w575831 : T.x₀.v463997 + T.x'.v463997 = 0 := by
  have h₀ := T.w472858.w499633
  have h' := T.w318804.w499633
  rw [← Finset.sum_range_reflect] at h'
  have sum : ∑ i ∈ Finset.range (2 * T.R), w553964 (T.x₀.step (T.R - i)) +
      ∑ i ∈ Finset.range (2 * T.R), w553964 (T.x'.step (T.R - (2 * T.R - 1 - i : ℕ))) = 2 * T.R * M.v296260 := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (g := fun _ => M.v296260) fun i hi => ?_]
    · simp
    · have hi := Finset.mem_range.1 hi
      have h := T.compl (T.R - i)
      have e : ((2 * T.R - 1 - i : ℕ) : ℝ) = 2 * T.R - 1 - i := by
        rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
        show 1 - ((T.R : ℝ) - i) = T.R - (2 * T.R - 1 - i) by ring, ← e] at h
      rw [← w863387, h.sup_eq_top, h.inf_eq_bot, w629957, add_zero, w322504.v296260]
  linarith

theorem w426811 (e : ℕ) (y : Fin e → M.W) (i : Fin e) : v089970 M.W (w741098 (v259673 K 1) e) y i = y i.rev := by
  rw [w830422, Finset.sum_eq_single i.rev (fun j _ hj => ?_) (by simp)]
  · have : e - 1 - (e - (i + 1)) = i := by have := i.2; omega
    simp [w741098, w881701, v259673, this]
  · have : (i : ℕ) ≠ e - 1 - j := fun h => hj (Fin.ext (by have := j.2; rw [Fin.val_rev]; omega))
    simp [w741098, w881701, v259673, coeff_X_pow, this]

theorem w512252 (e : ℕ) : w786356 K e * w741098 (v259673 K 2) e = 1 := by
  ext j k
  have bas : v522024.v072991 (v259673 K 2) e k = (X - C 1) ^ (k : ℕ) := by simp [v522024.v072991, w881701, v259673, sub_eq_add_neg]
  have h := v522024.w033844 (taylor (1 : K)) (v522024.w186917 (v259673 K 2) k.2) j
  have w706191 : taylor (1 : K) (v522024.v072991 (v259673 K 2) e k) = X ^ (k : ℕ) := by
    rw [bas, taylor_pow, map_sub, taylor_X, taylor_C, add_sub_cancel_right]
  simp only [w706191, taylor_X_pow, C_1, coeff_X_add_one_pow] at h
  refine h.trans ?_
  simp [coeff_X_pow, Matrix.one_apply, Fin.val_inj]

theorem w580239 (e : ℕ) : T.v319415.w915440 e ≤ w380327 T.A T.A' T.P e T.R := by
  intro f hf
  have mem : ∀ v, ∃ y : Fin e → M.W, (∀ j : Fin e, y j ∈ v602622 ((T.v319415.z v).step (T.R - j))) ∧
      v089970 M.W (w741098 (v259673 K v) e) y = f := fun v => by
    obtain ⟨y, hy, h⟩ := iInf_le (fun v => (w264436 fun j : Fin e =>
      (T.v319415.z v).step (T.v319415.R v - j)).map (w741098 (T.v319415.g v) e)) v hf
    exact ⟨y, (w380618 _ _).1 hy, h⟩
  refine ⟨(w380618 _ _).2 fun i => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := mem 0
    rw [show v259673 K 0 = 1 from rfl, w593872, v834731]
    exact hy i
  · obtain ⟨y, hy, rfl⟩ := mem 1
    rw [w426811, show e - 1 - i = i.rev by rw [Fin.val_rev]; omega]
    exact hy i.rev
  · obtain ⟨y, hy, rfl⟩ := mem 2
    rw [v747052.Sub.w790898, SetLike.mem_coe, Submodule.mem_comap, w240270, w512252, v834731]
    refine (w380618 _ _).2 fun j => ?_
    rw [P, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    exact hy j

def v345744 (s d : ℕ) : ℝ := w553964 (T.P (T.R - s)) - w553964 (Val T.A T.A' T.P (2 * T.R + d) (T.R - s))

theorem w643934 (s d : ℕ) : 0 ≤ T.v345744 s d := sub_nonneg.2 (w168669 (w589963 _ _))

def w673381 (e : ℕ) : ℝ := ∑ j ∈ Finset.range e, w553964 (T.x₁.step ((3 * T.R : ℕ) - j)) - w553964 (T.v319415.w915440 e)

theorem w314788 {e : ℕ} (he : e ≤ 2 * T.R) : 0 ≤ T.w673381 e := by
  have := w168669 (T.w580239 e)
  rw [w503750 fun i hi => T.w960625 he hi, w629957] at this
  exact sub_nonneg.2 (this.trans (Finset.sum_nonneg fun _ _ => w847496 _))

theorem w445333 (t : ℕ) : ∑ s ∈ Finset.range t, T.v345744 s (t - s) ≤ T.w673381 (2 * T.R + t) := by
  have h := (w168669 (T.w580239 (2 * T.R + t))).trans
    (w705260 T.w894628 T.w145614 (fun i hi => T.w960625 le_rfl hi) t T.R)
  simp only [v345744, Finset.sum_sub_distrib, w673381, Finset.sum_range_add]
  refine sub_le_sub (le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => w847496 _) (le_of_eq ?_)) h
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [P]
  congr 2
  push_cast
  ring

variable [Infinite K]

theorem w815246 {z : M.F} {ρ : ℕ} (hz : w327685 z ρ) :
    ∑ e ∈ Finset.range (2 * ρ), ∑ j ∈ Finset.range (e + 1), w553964 (z.step (ρ - j)) =
      (w225675 z ^ 2 + (2 * ρ + 1) * z.v463997 + ρ * (ρ + 1) * M.v296260) / 2 := by
  let D : v999155 M 1 := ⟨fun _ => 1, fun _ => by simp, Subsingleton.pairwise, fun _ => z, fun _ => ρ, fun _ => hz⟩
  have hp : ((1, 1) : K × K) ≠ 0 := by simp
  have hR : D.w492462 = ρ := by simp [v999155.w492462, D]
  have h := D.w584842 hp
  simp only [D.w933723 hp, w781495 D _ hp, hR, Fin.sum_univ_one] at h
  exact h

theorem w021743 {q : K × K} (hq : q ≠ 0) :
    ∑ e ∈ Finset.range (2 * (3 * T.R)), T.w673381 (e + 1) = (w225675 T.x₁ ^ 2 - w225675 (T.v319415.v565840.v892529 q) ^ 2) / 2 := by
  have h := T.v319415.w584842 hq
  have hm : ∑ v, (T.v319415.z v).v463997 = T.x₁.v463997 := by
    rw [Fin.sum_univ_three]
    exact (congrArg (· + T.x₁.v463997) T.w575831).trans (zero_add _)
  rw [T.w863486, hm] at h
  simp only [w673381, Finset.sum_sub_distrib]
  rw [h, w815246 (T.w212942.mono (by omega : T.R ≤ 3 * T.R))]
  ring

theorem w610321 {q : K × K} (hq : q ≠ 0) {s₀ W : ℕ} (hW : 0 < W) (hT : s₀ + 2 * W ≤ 4 * T.R) :
    ∃ a < W, ∃ u < W, (W : ℝ) ^ 2 * T.v345744 (s₀ + a) (u + 1) ≤ (w225675 T.x₁ ^ 2 - w225675 (T.v319415.v565840.v892529 q) ^ 2) / 2 := by
  refine v720589 T.w643934 hW hT ?_
  rw [← T.w021743 hq, show 2 * (3 * T.R) = 2 * T.R + 4 * T.R by ring, Finset.sum_range_add]
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun e he => T.w314788 (Finset.mem_range.1 he)) ?_
  exact Finset.sum_le_sum fun t _ => T.w445333 (t + 1)

end w527648
end w357961.w080701.w072085
