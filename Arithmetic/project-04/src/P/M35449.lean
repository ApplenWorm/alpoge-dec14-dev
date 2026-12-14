module

public import P.M10802
import P.M46329
import P.M43079
import P.M11041
import P.M07387

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w357961.w877358
variable {𝔏 : Type} [w694147 𝔏] (v : w877358 𝔏)

theorem w879141 {y y' : w560912 𝔏} (hy : (Set.range y.step).Finite) (hy' : (Set.range y'.step).Finite)
    {q : ℝ≥0} (hq : q ≠ 0) (a : ℝ) {g : ℝ} (hg : 0 ≤ g) :
    (v.T.rel (v.w199037 (y.step a)) (v.T.w247121 (g * q) (v.w199037 (y'.step (a - g))))).toReal ≤
      dist (v.w893878 (q • y)) (v.w893878 (q • y')) := by
  have hq' : (q : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hq
  have key := w706244.w879141 v (w560912.w534226 hy q) (w560912.w534226 hy' q) (a * q)
    (mul_nonneg hg q.coe_nonneg)
  rwa [w560912.w927538 hq, w560912.w927538 hq, ← sub_mul, mul_div_cancel_right₀ _ hq', mul_div_cancel_right₀ _ hq'] at key

end w357961.w877358

namespace w357961.w075803
open w903466 w919496

namespace v232698
variable {R : w913560} {S : v232698 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.w599178}

private theorem w728708 {m : ℕ} (hm : 2 ≤ m) (d : Nat.Primes → ℝ) : ∑ ℓ ∈ v928440 m, Real.log ℓ * d ℓ ≤
    Real.log m * √((∑ ℓ ∈ v928440 m, Real.log ℓ / m.factorization ℓ * d ℓ ^ 2) / Real.log m) := by
  have pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  have cs : (∑ ℓ : v928440 m, v996350.w021575 m ℓ.1 * d ℓ.1) ^ 2 ≤ (∑ ℓ : v928440 m, v996350.w021575 m ℓ.1 * m.factorization ℓ.1) *
      ∑ ℓ : v928440 m, v996350.w021575 m ℓ.1 / m.factorization ℓ.1 * d ℓ.1 ^ 2 := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun ℓ _ => (mul_pos (v996350.w197251 ℓ) (v996350.w987527 ℓ)).le)
      (fun ℓ _ => mul_nonneg (div_pos (v996350.w197251 ℓ) (v996350.w987527 ℓ)).le (sq_nonneg _)) fun ℓ _ => le_of_eq ?_
    field_simp [(v996350.w987527 ℓ).ne']
  rw [v996350.w296429 hm, one_mul, Finset.sum_coe_sort (v928440 m) fun ℓ => v996350.w021575 m ℓ * d ℓ,
    Finset.sum_coe_sort (v928440 m) fun ℓ => v996350.w021575 m ℓ / m.factorization ℓ * d ℓ ^ 2] at cs
  rw [← div_le_iff₀' pos, Finset.sum_div, Finset.sum_div]
  refine Real.le_sqrt_of_sq_le ?_
  convert cs using 2
  · exact Finset.sum_congr rfl fun ℓ _ => by rw [v996350.w021575, div_mul_eq_mul_div]
  · rw [v996350.w021575]
    ring

private theorem w719118 (m : ℕ) {w w' : S.A.M.F} (hw : (Set.range w.step).Finite)
    (hw' : (Set.range w'.step).Finite) (a : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    S.w862484 m φ (w.w219048.step a) (w'.w219048.step (a - φ)) ≤ ∑ ℓ ∈ v928440 m, Real.log ℓ *
      dist ((S.A.pl ℓ).v885041 ((m.factorization ℓ : ℝ≥0) • w)) ((S.A.pl ℓ).v885041 ((m.factorization ℓ : ℝ≥0) • w')) := by
  refine Finset.sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _)
  have hq : (m.factorization ℓ : ℝ≥0) ≠ 0 := by exact_mod_cast (v996350.w987527 ⟨ℓ, hℓ⟩).ne'
  rw [w877358.v885041, w877358.v885041, w560912.w500733, w560912.w500733, S.A.w922226, S.A.w922226]
  exact (S.A.pl ℓ).w879141 (w560912.w083121 hw _) (w560912.w083121 hw' _) hq a hφ

private theorem v208099.w142834 {u : ℕ → ℕ} (hu : (v921748.fin u).v364617 R) {g : ℝ} (hg : 0 ≤ g)
    (e : S.v319415.ν (.fin u) x = S.v319415.ν (.fin u) x') (h : S.v208099 y x.1) (h' : S.v208099 y' x'.1) (b : ℝ) :
    S.v725453 u g (fun i => (y i).w219048.step (b * S.lam i)) (fun i => (y' i).w219048.step (b * S.lam i - g * S.lam i)) ≤ 0 := by
  obtain ⟨w236842, pt⟩ := (S.w797018 hu).w284144 x y h
  obtain ⟨w612395, w189535⟩ := (S.w797018 hu).w284144 x' y' h'
  have small := (S.w797018 hu).w832431 _ _ w236842 w612395
  rw [← pt, ← w189535, show (S.v485645 (.fin u)).ν x = (S.v485645 (.fin u)).ν x' from e, dist_self] at small
  have lim := hu.2.1.w457222.1.mul small.sqrt
  rw [zero_pow two_ne_zero, Real.sqrt_zero, mul_zero] at lim
  refine le_of_tendsto_of_tendsto (w666804 hu hg _ _) lim ?_
  filter_upwards [hu.1, w352097.w582702 S, w352097.w388164 R] with i hm hl w513829
  have hl' : (0 : ℝ) < S.lam i := one_pos.trans_le hl
  have le := (w719118 (u i) (h.1.fin i).1 (h'.1.fin i).1 (b * S.lam i) (mul_nonneg hg hl'.le)).trans
    (w728708 hm _)
  refine (div_le_div_of_nonneg_right le (by positivity)).trans_eq ?_
  rw [w506045, ← div_div _ _ ((S.lam i : ℝ) ^ 2), Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hl'.le, div_mul_div_comm,
    mul_comm (R.J i)]
  rfl

private theorem v208099.w213975 (h : S.v208099 y x.1) (b : ℝ) :
    Tendsto (fun i => (b * S.lam i - -(y i).v463997) / S.lam i) (R.U : Filter ℕ) (𝓝 b) := by
  have lim := h.1.mean.tendsto_div_nhds_zero.const_add b
  rw [add_zero] at lim
  refine lim.congr' ((w352097.w582702 S).mono fun i hl => ?_)
  have hl' : (S.lam i : ℝ) ≠ 0 := (one_pos.trans_le hl).ne'
  field_simp
  ring

theorem w723408 {u : ℕ → ℕ} (hu : (v921748.fin u).v364617 R) {g β : ℝ} (hg : 0 ≤ g)
    (e : S.v319415.ν (.fin u) x = S.v319415.ν (.fin u) x') (h : S.v500975 T ≤ (S.v602423 x).step β)
    (h' : (S.v602423 x').step (β - g) ≤ S.v500975 T') : S.v725453 u g T T' ≤ 0 := by
  have bound : ∀ b < β - g, S.v725453 u g T T' ≤
      (v921748.fin u).depth R * g * (val ((S.v602423 x').step b) - val ((S.v602423 x').step (β - g))) := fun b hb => by
    have rep := S.w851747 x
    have w177215 := S.w851747 x'
    have mid := rep.w142834 hu hg e w177215 (b + g)
    simp only [← sub_mul, add_sub_cancel_right] at mid
    set U : S.w599178 := fun i => (S.rep x i).w219048.step ((b + g) * S.lam i)
    set U' : S.w599178 := fun i => (S.rep x' i).w219048.step (b * S.lam i)
    have low : S.v500975 T ≤ S.v500975 U := h.trans (rep.w641944 (rep.w213975 (b + g)) (by linarith))
    have high : S.v500975 U' ≤ (S.v602423 x').step b := w177215.w239747 (w177215.w213975 b) le_rfl
    have first := w417895 hu hg T U
    rw [w644840 low, mul_zero] at first
    have tail : rel (S.v500975 U') (S.v500975 T') ≤ val ((S.v602423 x').step b) - val ((S.v602423 x').step (β - g)) := by
      refine ((w473026 high _).trans (w895721 _ h')).trans_eq ?_
      rw [rel, inf_eq_right.2 ((S.v602423 x').anti hb.le)]
    have last := (w417895 hu hg U' T').trans
      (mul_le_mul_of_nonneg_left tail (mul_nonneg hu.2.1.w457222.2 hg))
    linarith [w770105 hu hg T U T', w770105 hu hg U U' T']
  have lim := ((w560912.w945007 (S.v602423 x') (β - g)).sub_const (val ((S.v602423 x').step (β - g)))).const_mul
    ((v921748.fin u).depth R * g)
  rw [sub_self, mul_zero] at lim
  exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall bound)

end v232698
end w357961.w075803
