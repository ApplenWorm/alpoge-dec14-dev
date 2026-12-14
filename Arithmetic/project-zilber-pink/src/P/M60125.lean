module
public import P.M34102
public import P.M34001
import P.M17767

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w243668
open v746865
variable {A : v746865} {σ : w584766}

theorem w840092 {x : ℚ} (hx : x ≠ 0) (i : ℤ) :
    |((x ^ i : ℚ) : ℝ)| = Real.exp (i * Real.log |(x : ℝ)|) := by
  have hx' : 0 < |(x : ℝ)| := abs_pos.2 (Rat.cast_ne_zero.2 hx)
  rw [Rat.cast_zpow, abs_zpow, ← Real.log_zpow, Real.exp_log (zpow_pos hx' i)]

def w616958 (x : ℚ) (r : ℕ) (a : ℝ) (N : ℚ) : Matrix (Fin (2 * r + 1)) Unit ℚ :=
  .of fun i _ => if ((i : ℕ) : ℤ) - r = max ⌈a⌉ (-r) then N * x ^ (-(((i : ℕ) : ℤ) - r)) else 0

theorem w672618 {x : ℚ} (hx : 1 ≤ |x|) (r : ℕ) (a : ℝ) {N : ℚ} (hN : 0 < N) :
    w027489 (w616958 x r a N) (Real.exp (Real.log N - a * Real.log |(x : ℝ)|)) := fun k _ => by
  have hx₀ : x ≠ 0 := abs_pos.1 (one_pos.trans_le hx)
  have hL : 0 ≤ Real.log |(x : ℝ)| := Real.log_nonneg (by exact_mod_cast hx)
  simp only [w616958, Matrix.of_apply]
  split_ifs with h
  · have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [Rat.cast_mul, abs_mul, w840092 hx₀, abs_of_pos hN',
      show Real.log N - a * Real.log |(x : ℝ)| = Real.log N + -a * Real.log |(x : ℝ)| by ring,
      Real.exp_add, Real.exp_log hN']
    gcongr
    have ha : a ≤ ((((k : ℕ) : ℤ) - r : ℤ) : ℝ) := by
      rw [h]
      exact (Int.le_ceil a).trans (by exact_mod_cast le_max_left _ _)
    have := mul_le_mul_of_nonneg_right ha hL
    push_cast at this ha ⊢
    linarith
  · rw [Rat.cast_zero, abs_zero]
    positivity

theorem w831631 {z : A.M.F} {r : ℕ} (hz : w904492.w327685 z r) {x : ℚ} (hx : x ≠ 0) (a : ℝ) (N : ℚ)
    {S : A.M.Sub Unit} (hS : S ≤ z.step a) :
    w891620 (w616958 x r a N) S (N • 1) (w258429 z r) (w872344 x r) := by
  rcases le_or_gt ⌈a⌉ (r : ℤ) with ha | ha
  swap
  ·
    have hbot : S ≤ ⊥ := by
      refine hS.trans (le_of_eq ?_)
      rw [hz.1 a]
      refine le_bot_iff.1 ((z.anti ?_).trans hz.2.2.le)
      exact_mod_cast Int.add_one_le_iff.2 ha
    exact w175631.2 ⟨v747052.Sub.w122697.2 (hbot.trans bot_le), hbot.trans bot_le⟩
  refine w175631.2 ⟨?_, ?_⟩
  · rw [w258429, w904492.w264436]
    refine le_iInf fun j => ?_
    rw [v747052.Sub.w122697]
    erw [v747052.Sub.v915491]
    have e : @HMul.hMul (Matrix Unit (Fin (2 * r + 1)) ℚ) (Matrix (Fin (2 * r + 1)) Unit ℚ) (Matrix Unit Unit ℚ) _
        (fun _ i => @ite ℚ (i = j) (Classical.propDecidable _) 1 0) (w616958 x r a N) =
        (if ((j : ℕ) : ℤ) - r = max ⌈a⌉ (-(r : ℤ)) then N * x ^ (-(((j : ℕ) : ℤ) - r)) else 0) • 1 := by
      ext u v
      erw [Matrix.mul_apply, Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
      simp [w616958]
    rw [e]
    split_ifs with hj
    ·
      have hle : z.step a ≤ z.step (((j : ℕ) : ℝ) - r) := by
        have key : ((j : ℕ) : ℝ) - r = ((max ⌈a⌉ (-(r : ℤ)) : ℤ) : ℝ) := by exact_mod_cast hj
        rcases le_total (-(r : ℤ)) ⌈a⌉ with h1 | h1
        · rw [key, max_eq_left h1, ← hz.1 a]
        · rw [key, max_eq_right h1, Int.cast_neg, Int.cast_natCast, hz.2.1]
          exact le_top
      refine v747052.Sub.w432579.2 fun y hy => ?_
      rw [v747052.Sub.v205885, w744018, v834731]
      exact (z.step _).1.smul_mem _ (v747052.Sub.w432579.1 (hS.trans hle) y hy)
    · rw [zero_smul, v747052.Sub.v306500]
      exact le_top
  · have e : w872344 x r * w616958 x r a N = N • 1 := by
      ext u v
      have hi : (((max ⌈a⌉ (-(r : ℤ)) + r).toNat : ℕ) : ℤ) - r = max ⌈a⌉ (-(r : ℤ)) := by omega
      rw [Matrix.mul_apply, Finset.sum_eq_single ⟨(max ⌈a⌉ (-(r : ℤ)) + r).toNat, by omega⟩]
      · simp only [w872344, w616958, Matrix.of_apply, hi, ite_true, Matrix.smul_apply, Matrix.one_apply_eq,
          smul_eq_mul, mul_one]
        rw [zpow_neg, mul_left_comm, mul_inv_cancel₀ (zpow_ne_zero _ hx), mul_one]
      · intro i _ w713276
        simp only [w616958, Matrix.of_apply]
        rw [ite_eq_right fun h => w713276 (Fin.ext (by simp only; omega)), mul_zero]
      · simp
    rw [e, sub_self, v747052.Sub.v306500]
    exact le_top

variable {lam r : ℕ → ℕ} {c : ℕ} {z : ℕ → A.M.F} {x : ℕ → ℚ} {ξ : ℝ}

theorem w222736 (hl : σ.v718277 lam) (hr : ∀ J, r J ≤ c * lam J) : σ.v718277 fun J => 2 * r J + 1 :=
  (((hl.v305283 c).v305283 2).add (w584766.w879936 σ)).mono fun J => by
    have := hr J
    omega

theorem w838852 (hr : ∀ J, r J ≤ c * lam J) (h₁ : ∀ J, 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    ∃ C : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), w027489 (w872344 (x J) (r J)) (Real.exp (C * σ.u J)) := by
  refine ⟨c * (|ξ| + 1), ?_⟩
  filter_upwards [hx.eventually (gt_mem_nhds (lt_add_one ξ)), σ.v543941] with J w513829 hu _ i
  have hL : 0 ≤ Real.log |(x J : ℝ)| := Real.log_nonneg (by exact_mod_cast h₁ J)
  rw [div_lt_iff₀ hu] at w513829
  show |((x J ^ (((i : ℕ) : ℤ) - r J) : ℚ) : ℝ)| ≤ _
  rw [w840092 (abs_pos.1 (one_pos.trans_le (h₁ J)))]
  refine Real.exp_le_exp.2 ?_
  have hi : (((i : ℕ) : ℤ) - r J : ℝ) ≤ r J := by
    have : ((i : ℕ) : ℝ) ≤ 2 * r J := by exact_mod_cast Nat.lt_succ_iff.1 i.2
    push_cast
    linarith
  have hrc : (r J : ℝ) ≤ c * lam J := by exact_mod_cast hr J
  have hξ : ξ + 1 ≤ |ξ| + 1 := by linarith [le_abs_self ξ]
  push_cast
  calc (((i : ℕ) : ℝ) - r J) * Real.log |(x J : ℝ)| ≤ r J * Real.log |(x J : ℝ)| :=
        mul_le_mul_of_nonneg_right hi hL
    _ ≤ c * (lam J * Real.log |(x J : ℝ)|) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hrc hL
    _ ≤ c * ((|ξ| + 1) * σ.u J) :=
        mul_le_mul_of_nonneg_left (w513829.le.trans (mul_le_mul_of_nonneg_right hξ hu.le)) c.cast_nonneg
    _ = c * (|ξ| + 1) * σ.u J := by ring

structure w999881 (σ : w584766) (lam : ℕ → ℕ) (c : ℕ) (z : ℕ → A.M.F) (r : ℕ → ℕ) (x : ℕ → ℚ) (ξ : ℝ) : Prop where
  w686491 : σ.v718277 lam
  fin : ∀ J, A.w152852 (z J)
  int : ∀ J, w904492.w327685 (z J) (r J)
  range : ∀ J, r J ≤ c * lam J
  one_le : ∀ J, 1 ≤ |x J|
  lim : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)

namespace w999881
variable (h : w999881 σ lam c z r x ξ)
def v079104 : w243668 A σ :=
  ⟨fun J => 2 * r J + 1, fun J => w258429 (z J) (r J), fun J => w872344 (x J) (r J),
    fun J => w627020 (h.fin J) _, w222736 h.w686491 h.range, w838852 h.range h.one_le h.lim⟩

theorem w236275 (b : ℝ) {S : ℕ → A.M.Sub Unit} (hS : ∀ J, A.v968609 (S J))
    (le : ∀ J, S J ≤ (z J).step (b * lam J)) : v156606 (ξ * b) (v121055 S hS) ≤ h.v079104 := by
  rw [w954813]
  refine ⟨fun J => w616958 (x J) (r J) (b * lam J) (w990057 (σ.u J) (ξ * b)), fun ε hε => ?_,
    .of_forall fun J => w831631 (h.int J) (abs_pos.1 (one_pos.trans_le (h.one_le J))) _ _ (le J)⟩
  have lim : Tendsto (fun J => Real.log 2 / σ.u J + b * (ξ - lam J * Real.log |(x J : ℝ)| / σ.u J))
      σ.𝒰 (𝓝 0) := by
    have := ((tendsto_const_nhds (x := Real.log 2)).div_atTop σ.w578772).add
      (((tendsto_const_nhds (x := ξ)).sub h.lim).const_mul b)
    rwa [sub_self, mul_zero, add_zero] at this
  filter_upwards [lim.eventually (gt_mem_nhds hε), σ.v543941] with J w513829 hu k i
  refine (w672618 (h.one_le J) _ _ (w997806 _ _) k i).trans (Real.exp_le_exp.2 ?_)
  have hN := (abs_le.1 (w409156 hu.le (ξ * b))).2
  have e : (Real.log 2 / σ.u J + b * (ξ - lam J * Real.log |(x J : ℝ)| / σ.u J)) * σ.u J =
      Real.log 2 + b * (ξ * σ.u J - lam J * Real.log |(x J : ℝ)|) := by
    field_simp
  have key := mul_lt_mul_of_pos_right w513829 hu
  rw [e] at key
  linarith

theorem w410084 : v156606 (ξ * -c) o ≤ h.v079104 :=
  h.w236275 (-c) (fun _ => w515103) fun J => by
    rw [← (h.int J).2.1]
    refine (z J).anti ?_
    have : (r J : ℝ) ≤ c * lam J := by exact_mod_cast h.range J
    linarith

theorem w853486 : h.v079104.w909248 := ⟨ξ * c, by rw [← mul_neg]; exact h.w410084⟩

theorem w204477 {d : v622112 A} (R : (v956908 d σ).Real) {μ : ℝ}
    (hμ : Tendsto (fun J => (z J).v463997 * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 μ)) :
    R.C.tow738040.w907786 (R.U h.v079104) ≤ μ := by
  obtain ⟨C, C0, hC⟩ := d.w224457
  have bound : ∀ J, |C * (r J : ℝ) ^ 2 * Real.log (2 * r J)| ≤
      C * (((2 * r J + 1 : ℕ) : ℝ) * w894435 (2 * r J + 1)) := fun J => by
    have l₀ : 0 ≤ Real.log (2 * (r J : ℝ)) := by exact_mod_cast Real.log_natCast_nonneg (2 * r J)
    have hm : (r J : ℝ) ≤ ((2 * r J + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [(r J).cast_nonneg (α := ℝ)]
    have l₁ : Real.log (2 * (r J : ℝ)) ≤ Real.log (2 * ((2 * r J + 1 : ℕ) : ℝ)) := by
      rcases Nat.eq_zero_or_pos (r J) with e | e
      · rw [e, Nat.cast_zero, mul_zero, Real.log_zero]
        exact Real.log_nonneg (by push_cast; linarith)
      · exact Real.log_le_log (by positivity) (by linarith)
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg C0 (sq_nonneg _)) l₀), mul_assoc, w894435]
    refine mul_le_mul_of_nonneg_left ?_ C0
    calc (r J : ℝ) ^ 2 * Real.log (2 * r J)
        ≤ ((2 * r J + 1 : ℕ) : ℝ) ^ 2 * Real.log (2 * ((2 * r J + 1 : ℕ) : ℝ)) := by gcongr
      _ = _ := by ring
  have lim := hμ.add ((w222736 h.w686491 h.range).v951855 (.of_forall bound))
  rw [add_zero] at lim
  refine le_of_tendsto_of_tendsto ((h.w853486.U R).2.2) lim ?_
  filter_upwards [σ.v543941] with J hu
  rw [← add_div]
  exact div_le_div_of_nonneg_right (hC _ _ _ (h.fin J) (h.int J) (h.one_le J)) hu.le
end w999881

end w243668
end w357961
