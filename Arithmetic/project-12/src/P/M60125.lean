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
  rw [← Real.log_zpow, Real.exp_log (zpow_pos (by positivity) i), Rat.cast_zpow, abs_zpow]

def w616958 (x : ℚ) (r : ℕ) (a : ℝ) (N : ℚ) : Matrix (Fin (2 * r + 1)) Unit ℚ :=
  .of fun i _ => if ((i : ℕ) : ℤ) - r = max ⌈a⌉ (-r) then N * x ^ (-(((i : ℕ) : ℤ) - r)) else 0

theorem w672618 {x : ℚ} (hx : 1 ≤ |x|) (r : ℕ) (a : ℝ) {N : ℚ} (hN : 0 < N) :
    w027489 (w616958 x r a N) (Real.exp (Real.log N - a * Real.log |(x : ℝ)|)) := fun i _ => by
  have hx' : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast hx
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [w616958, Matrix.of_apply]
  split_ifs with h
  · rw [Rat.cast_mul, abs_mul, w840092 (abs_pos.1 (one_pos.trans_le hx)), abs_of_pos hN',
      sub_eq_add_neg (Real.log N), Real.exp_add, Real.exp_log hN', ← neg_mul]
    gcongr
    · exact Real.log_nonneg hx'
    · rw [h, Int.cast_neg, neg_le_neg_iff]
      exact (Int.le_ceil a).trans (Int.cast_le.2 (le_max_left _ _))
  · simpa using (Real.exp_pos _).le

theorem w831631 {z : A.M.F} {r : ℕ} (hz : w904492.w327685 z r) {x : ℚ} (hx : x ≠ 0) (a : ℝ) (N : ℚ)
    {S : A.M.Sub Unit} (hS : S ≤ z.step a) :
    w891620 (w616958 x r a N) S (N • 1) (w258429 z r) (w872344 x r) := fun w hw => by
  have col : ∀ i, v089970 A.M.W (w616958 x r a N) w i = w616958 x r a N i () • w () := fun i => by simp [w830422]
  constructor
  · refine w901829.w380618.2 fun i => ?_
    rw [col, w616958, Matrix.of_apply]
    split_ifs with h
    · have le : z.step a ≤ z.step (((i : ℕ) : ℝ) - r) := by
        have e : ((i : ℕ) : ℝ) - r = (max ⌈a⌉ (-r) : ℤ) := by exact_mod_cast h
        rcases max_choice ⌈a⌉ (-r) with h' | h' <;> rw [e, h']
        · exact (hz.1 a).le
        · exact_mod_cast hz.2.1.ge.trans' le_top
      exact Submodule.smul_mem _ _ (le (hS hw))
    · rw [zero_smul]
      exact Submodule.zero_mem _
  · rcases le_or_gt a r with h | h
    · have h' : ⌈a⌉ ≤ r := Int.ceil_le.2 (by exact_mod_cast h)
      let j : Fin (2 * r + 1) := ⟨(max ⌈a⌉ (-r) + r).toNat, by omega⟩
      have hj : ((j : ℕ) : ℤ) - r = max ⌈a⌉ (-r) := by simp only [j]; omega
      funext u
      rw [w744018, v834731, w830422, Finset.sum_eq_single j (fun i _ hi => ?_) (by simp), col, smul_smul, w616958,
        Matrix.of_apply, ite_eq_left hj, w872344, mul_left_comm, ← zpow_add₀ hx, add_neg_cancel, zpow_zero, mul_one]
      · rfl
      · rw [col, w616958, Matrix.of_apply, ite_eq_right fun e => hi (Fin.ext (by omega)), zero_smul, _root_.smul_zero]
    · rw [w901829.v860310.1 ((hz.w694196.high a h).le (hS hw)), map_zero, map_zero, map_zero]

variable {lam r : ℕ → ℕ} {c : ℕ} {z : ℕ → A.M.F} {x : ℕ → ℚ} {ξ : ℝ}

theorem w222736 (hl : σ.v718277 lam) (hr : ∀ J, r J ≤ c * lam J) : σ.v718277 fun J => 2 * r J + 1 :=
  (((hl.v305283 c).mono hr).v305283 2).add σ.w879936

theorem w838852 (hr : ∀ J, r J ≤ c * lam J) (h₁ : ∀ J, 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    ∃ C : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), w027489 (w872344 (x J) (r J)) (Real.exp (C * σ.u J)) := by
  refine ⟨c * (ξ + 1), ?_⟩
  filter_upwards [hx.eventually_le_const (lt_add_one ξ), σ.v543941] with J w513829 hu k i
  have log : 0 ≤ Real.log |(x J : ℝ)| := Real.log_nonneg (by exact_mod_cast h₁ J)
  have le : ((((i : ℕ) : ℤ) - r J : ℤ) : ℝ) ≤ c * lam J := by
    have := i.2
    have := hr J
    exact_mod_cast (by omega : ((i : ℕ) : ℤ) - r J ≤ (c * lam J : ℕ))
  rw [w872344, w840092 (abs_pos.1 (one_pos.trans_le (h₁ J))), Real.exp_le_exp]
  rw [div_le_iff₀ hu] at w513829
  refine (mul_le_mul_of_nonneg_right le log).trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left w513829 c.cast_nonneg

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
  refine w954813.2 ⟨fun J => w616958 (x J) (r J) (b * lam J) (w990057 (σ.u J) (ξ * b)), fun ε hε => ?_,
    .of_forall fun J => w831631 (h.int J) (abs_pos.1 (one_pos.trans_le (h.one_le J))) _ _ (le J)⟩
  have lim := (σ.w456953 (ξ * b)).sub (h.lim.const_mul b)
  rw [mul_comm b ξ, sub_self] at lim
  filter_upwards [lim.eventually_le_const hε, σ.v543941] with J w513829 hu k i
  refine (w672618 (h.one_le J) _ _ (w997806 _ _) k i).trans (Real.exp_le_exp.2 ?_)
  rwa [← mul_div_assoc, ← sub_div, div_le_iff₀ hu, ← mul_assoc] at w513829

theorem w410084 : v156606 (ξ * -c) o ≤ h.v079104 :=
  h.w236275 (-c) _ fun J => ((h.int J).w694196.low _ (by
    rw [neg_mul, neg_le_neg_iff]
    exact_mod_cast h.range J)).ge

theorem w853486 : h.v079104.w909248 := ⟨ξ * c, by simpa only [mul_neg] using h.w410084⟩

theorem w204477 {d : v622112 A} (R : (v956908 d σ).Real) {μ : ℝ}
    (hμ : Tendsto (fun J => (z J).v463997 * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 μ)) :
    R.C.tow738040.w907786 (R.U h.v079104) ≤ μ := by
  obtain ⟨C, hC, w495872⟩ := d.w224457
  have err : Tendsto (fun J => C * (r J : ℝ) ^ 2 * Real.log (2 * r J) / σ.u J) σ.𝒰 (𝓝 0) := by
    refine ((h.w686491.v305283 c).mono h.range).v951855 (C := C) (.of_forall fun J => le_of_eq ?_)
    rw [show C * (r J : ℝ) ^ 2 * Real.log (2 * r J) = C * (r J * w894435 (r J)) by rw [w894435]; ring]
    exact abs_of_nonneg (mul_nonneg hC (mul_nonneg (r J).cast_nonneg (w075866 _)))
  refine le_of_tendsto_of_tendsto (h.w853486.U R).2.2 (add_zero μ ▸ hμ.add err) ?_
  filter_upwards [σ.v543941] with J hu
  rw [← add_div]
  gcongr
  exact w495872 _ _ _ (h.fin J) (h.int J) (h.one_le J)
end w999881

end w243668
end w357961
