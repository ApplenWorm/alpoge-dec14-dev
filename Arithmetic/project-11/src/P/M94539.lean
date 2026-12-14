module

public import P.M59858
public import P.M27901
import P.M99299
import P.M88122
import P.M07387
import P.M11041
import P.M96899

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803
namespace w275980

theorem w734311 {A : v746865} {d : v622112 A} {C : ℝ} (hG : d.w002778 C) {k : ℕ} (hk : 2 ≤ k) (E : v746865.w494126 A k)
    (off : E.w932892 (0, 1)) : ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
    (∀ s : Finset Nat.Primes, ∑ ℓ ∈ s, τ₀ ℓ * Real.log ℓ ≤
      ∑ v, d.D (E.z v) + C * E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462)) ∧
    ∀ (ℓ : Nat.Primes) (z' : A.M.F) (ρ : ℕ), E.w932892 (v385319 (ℓ, 1)) → A.w152852 z' → w904492.w327685 z' ρ →
      w903466.w225675 (E.v892529 (v385319 (0, 1))).w219048 ^ 2 / k -
        dist z' ((k : ℝ≥0)⁻¹ • E.v892529 (v385319 (0, 1))) * w903466.w225675 (E.v892529 (v385319 (0, 1))).w219048 - 2 * ρ * τ₀ ℓ ≤
      (A.pl ℓ).b (E.v892529 (v385319 (ℓ, 1))) ((A.pl ℓ).v885041 z') := by
  obtain ⟨τ₀, nonneg, sum, law⟩ := hG E off
  refine ⟨τ₀, nonneg, sum, fun ℓ z' ρ w498160 fin int => ?_⟩
  simp only [v385319, Int.cast_zero, Int.cast_one] at w498160 ⊢
  have G := law ℓ ℓ z' ρ (by exact_mod_cast ℓ.2.ne_zero) w498160 fin int
  have w130284 := w904492.w130284 A.mass E.tov999155 hk 1 (by simp) (by simpa using off) k (by simp) (by positivity) z' ρ int
  have short := w560912.w473092 (A.pl ℓ).w136977 z' ((k : ℝ≥0)⁻¹ • E.v892529 (0, 1))
  rw [w560912.w500733] at short
  rw [padicValInt.self ℓ.2.one_lt, Nat.cast_one, Nat.cast_one, one_mul, one_smul] at G
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, neg_zero,
    NNReal.coe_natCast] at w130284
  linarith [mul_le_mul_of_nonneg_right short (w903466.w603083 (E.v892529 (0, 1)).w219048)]

variable {R : w913560} {S : v232698 R} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → w453644} {α γ : σ}
  {w : σ × Fin R.n → ℝ≥0} {k : ℕ} {N : Fin k → ℤ} {a : ℝ≥0} (F : S.w556291 Z α γ w k N a)

theorem w114461 {s : ℤ} (hs : ∀ v, s ≠ N v) (i : ℕ) : (F.E i).w932892 (v385319 (s, 1)) := by
  refine ⟨fun e => by simpa [v385319] using congrArg Prod.snd e, fun v => ?_⟩
  have : (F.E i).v957874 v (v385319 (s, 1)) = (s - N v : ℤ) := by
    simp [w904492.v999155.v957874, (F.E i).cast, F.w858857, w837720, v385319, sub_eq_add_neg]
  rw [this]
  exact_mod_cast sub_ne_zero.2 (hs v)

theorem w344771 : ∀ᶠ i in (R.U : Filter ℕ), ∑ v, S.d.D ((F.E i).z v) +
    S.c₀ * (F.E i).w492462 ^ 2 * Real.log (2 * (F.E i).H * (F.E i).w492462) ≤ R.J i ^ 4 := by
  have up : (fun i => R.J i ^ 2) =O[(R.U : Filter ℕ)] fun i => R.J i ^ 3 :=
    ((isLittleO_pow_pow_atTop_of_lt (by norm_num)).comp_tendsto w913560.w508728).isBigO
  have height : (fun i => ∑ v, S.d.D ((F.E i).z v)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ 3 :=
    IsBigO.fun_sum fun v _ => ((w182507 F.rep.1).trans up).congr_left fun i => by
      rw [F.z]
      exact (S.d.w316874 _ (F.rep.1.fin i)).symm
  have range : (fun i => ((F.E i).w492462 : ℝ)) =O[(R.U : Filter ℕ)] R.J := by
    have one := w352097.w235287 (f := fun i => ((2 * a : ℝ≥0) : ℝ) * S.lam i) (fun i => by positivity)
      ((w352097.w503979 S).const_mul_left _) 0
    refine .of_bound' ((v351515 (one.const_mul_left k)).mono fun i hi => ?_)
    rw [Real.norm_natCast]
    refine le_trans (le_of_eq ?_) (hi.trans (le_abs_self _))
    simp [w904492.v999155.w492462, F.range]
  have log : (fun i => Real.log (2 * (F.E i).H * (F.E i).w492462)) =O[(R.U : Filter ℕ)] R.J := by
    refine IsBigO.trans (.of_bound' (.of_forall fun i => ?_)) (range.const_mul_left (2 * F.H))
    have cast : (2 * F.H * (F.E i).w492462 : ℝ) = (2 * F.H * (F.E i).w492462 : ℕ) := by norm_cast
    rw [F.w634693, cast, Real.norm_natCast, Real.norm_of_nonneg (Real.log_natCast_nonneg _)]
    exact Real.log_le_self (Nat.cast_nonneg _)
  refine w015675 (height.add ?_)
  simpa only [mul_assoc, ← pow_succ] using ((range.pow 2).mul log).const_mul_left S.c₀

theorem w852436 (hk : 2 ≤ k) (hN : ∀ v, N v < 0) {x₀ : S.X} {y₀ : ℕ → S.A.M.F} (hy₀ : S.v208099 y₀ x₀.1)
    (e₀ : ∀ᶠ i in (R.U : Filter ℕ), y₀ i = (F.E i).v892529 (v385319 (0, 1))) : R.w597018 fun P =>
    ∀ (x : S.X) (y : ℕ → S.A.M.F), S.v208099 y x.1 → (∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).v892529 (v385319 (P i, 1))) →
      w225675 x₀ ^ 2 / k - dist (S.v311397 a (S.K Z w)) ((k : ℝ≥0)⁻¹ • x₀) * w225675 x₀ ≤
        (S.v485645 (.fin P)).w427330 x ((S.v485645 (.fin P)).ν (S.v311397 a (S.K Z w))) := by
  choose τ₀ nonneg sum law using fun i =>
    w734311 S.hA.w161648 hk (F.E i) (by simpa [v385319] using w114461 F (fun v => (hN v).ne') i)
  have small := R.w077154 τ₀ (.of_forall nonneg) ((w344771 F).mono fun i hi s => (sum i s).trans hi)
  refine ((w913560.w240990 small).v873474 w913560.w650190).mono fun P ⟨⟨ℓ, hℓ⟩, hP⟩ x y hy e => ?_
  obtain ⟨ρ, int, hρ⟩ := F.rep.1.range
  obtain ⟨y', hy', -, w305471, -⟩ := hy₀.smul (k : ℝ≥0)⁻¹
  have norm : Tendsto _ _ (𝓝 (w225675 x₀)) := hy₀.w795797.2.1
  have w938749 := (v232698.v208099.w470667 (z := (k : ℝ≥0)⁻¹ • x₀) F.rep hy').add
    (tendsto_const_nhds (x := (2 : ℝ)).div_atTop (w352097.w838450 S))
  have left := (((norm.pow 2).div_const k).sub (w938749.mul norm)).sub (w576315 S 2)
  rw [add_zero, sub_zero] at left
  refine le_of_tendsto_of_tendsto left (w711910 hP (hℓ.mono fun _ => And.left) hy F.rep) ?_
  filter_upwards [hℓ, e, e₀, v351515 hρ, w352097.w388164 R] with i ⟨eq, hτ⟩ e e₀ h₁ w513829
  have main := law i (ℓ i) (F.w882505 i) (ρ i) (w114461 F (fun v => by linarith [hN v, (ℓ i : ℕ).cast_nonneg (α := ℤ)]) i)
    (F.rep.1.fin i) (int i)
  rw [← eq, ← e, ← e₀] at main
  have err : ρ i * τ₀ i (ℓ i) ≤ 1 := by
    refine (mul_le_mul h₁ hτ (nonneg i _) (by linarith)).trans ?_
    rw [mul_one_div, div_le_one (by positivity)]
    exact le_self_pow₀ w513829 two_ne_zero
  have w881442 := mul_le_mul_of_nonneg_right ((dist_triangle (F.w882505 i) (y' i) _).trans (add_le_add le_rfl (w305471 i)))
    (w903466.w603083 (y₀ i).w219048)
  refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right (a := w903466.w225675 (y₀ i).w219048 ^ 2 / k -
    (dist (F.w882505 i) (y' i) + 2) * w903466.w225675 (y₀ i).w219048 - 2) (by linarith) (by positivity))
  ring

end w275980
end w357961.w075803
