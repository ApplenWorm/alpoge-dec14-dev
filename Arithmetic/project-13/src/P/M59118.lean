import P.M63122

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w237942
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

namespace w443116
variable {A : v166225} {k : ℕ} (E : A.B.w494126 k)

theorem w346928 (e : ℕ) : A.B.tow058570.v968609 (E.w915440 e) :=
  (E.w686196 (fun v => (E.fin v).2) e e).2

theorem w893040 {q : A.F × A.F} (hq : E.w932892 q) : A.w152852 (E.v892529 q) := by
  rw [← E.w775319 hq]
  refine ⟨(E.w677824.image (·.v892529 q)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩),
      fun a => ?_⟩
  rw [w904492.v999155.w567093, E.w515711 _ hq.1]
  exact v747052.v968609.map _ (E.w686196 (fun v => (E.fin v).2) _ _).1

theorem w093978 {q : A.F × A.F} (hq : E.w932892 q) : w904492.w327685 (E.v892529 q) E.w492462 :=
  E.w775319 hq ▸ E.w093978 hq.1

theorem w740316 (ℓ : Nat.Primes) (n : A.X ℓ) : A.B.w689796 ℓ (⊥ : A.M.Sub Unit) n = 0 := by
  rw [w585747.w689796, A.B.w922226, (A.v132842 ℓ).w422231, v556251.w753899 n.pt.2]

theorem w349116 (ℓ : Nat.Primes) {n : A.X ℓ} (hn : (A.v132842 ℓ).w907786 n = 0) :
    A.B.w689796 ℓ (⊤ : A.M.Sub Unit) n = 0 := by
  have top := v556251.w034898 (ι := Unit) n.pt.2
  rw [v556251.w972527] at top
  rw [w585747.w689796, A.B.w922226, (A.v132842 ℓ).w557385, top]
  exact mul_eq_zero_of_right _ hn

theorem w308600 (ℓ : Nat.Primes) {y : A.M.F} {R : ℕ} (hy : w904492.w327685 y R) {n : A.X ℓ}
    (hn : (A.v132842 ℓ).w907786 n = 0) :
    (A.v132842 ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.B.w689796 ℓ (y.step i) n := by
  have hy' := w438137.2 hy
  have integral : (A.v132842 ℓ).b y n = ∫ c, A.B.w689796 ℓ (y.step c) n := by
    simp only [(A.v132842 ℓ).w832949 y (hy'.v328050 one_pos) n hn, w585747.w689796,
        A.B.w922226]
  rw [integral, hy'.w266065 one_pos (fun S => A.B.w689796 ℓ S n) (w740316 ℓ n) (w349116 ℓ hn)
      (mul_one _).ge]
  simp

theorem w954041 (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f (R - j) := by
  refine Finset.sum_nbij' (fun i => (R - i).toNat) (fun j => R - j) (fun i hi => ?_)
      (fun j hj => ?_)
    (fun i hi => ?_) (fun j _ => by simp) fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range] at *
  · omega
  · omega
  · omega
  · rw [← Int.cast_natCast (R - i : ℤ).toNat, Int.toNat_of_nonneg (by omega)]
    simp

theorem w545664 {y : A.M.F} {R : ℕ} (hy : w904492.w327685 y R) :
    ∑ j ∈ Finset.range (2 * R), w322504.w553964 (y.step (R - j)) = R + y.v463997 := by
  rw [← hy.w499633, A.v296260, mul_one, add_comm]

theorem w747182 (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i = ∑ i ∈ Finset.range n, (n - 1 - i) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ← Finset.sum_add_distrib]
    push_cast
    rw [show (n + 1 - 1 - n : ℝ) = 0 by ring, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem w562135 {q : A.F × A.F} (hq : E.w932892 q) :
    ∑ j ∈ Finset.range (2 * E.w492462), (w322504.w553964 (E.w915440 j) - j * w322504.w553964 ((E.v892529 q).step (E.w492462 - j))) =
      w225675 (E.v892529 q) ^ 2 - E.w492462 ^ 2 := by
  simp only [E.w933723 hq.1, E.w775319 hq]
  rw [(w093978 E hq).w803044, A.v296260, mul_one, add_sub_cancel_left, Finset.sum_sub_distrib,
      w747182,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by push_cast; ring

theorem w716618 (R : ℕ) : (2 * R : ℕ) * (5 * w894435 (4 * R + 1)) ≤
    200 * (R : ℝ) ^ 2 * Real.log (2 * R) := by
  rcases R.eq_zero_or_pos with rfl | hR
  · simp
  have h : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h₁ : Real.log (2 * (4 * R + 1)) ≤ 4 * Real.log (2 * R) := by
    have : (R : ℝ) ≤ R ^ 4 := le_self_pow₀ h (by norm_num)
    calc Real.log (2 * (4 * R + 1)) ≤ Real.log ((2 * R) ^ 4) :=
          Real.log_le_log (by positivity) (by linarith)
      _ = 4 * Real.log (2 * R) := by rw [Real.log_pow]; norm_num
  have h₂ : w894435 (4 * R + 1) ≤ 5 * R * (4 * Real.log (2 * R)) := by
    rw [w894435, show ((4 * R + 1 : ℕ) : ℝ) = 4 * R + 1 by push_cast; ring]
    exact mul_le_mul (by linarith) h₁ (Real.log_nonneg (by linarith)) (by positivity)
  push_cast
  nlinarith

end w443116

open w443116 in
theorem w218254 (w878374 : w895838) (w858821 : w219998) (w105017 : w809431) :
    w443116 := by
  intro A k E p 𝔓 hc hp hd
  have int := w093978 E hp
  have fin := w893040 E hp
  have w263283 := w562135 E hp
  have w868153 := A.dg.nonpos _ (w346928 E 0)
  set y := E.v892529 ((p.1 : A.F), (p.2 : A.F))
  set L := ∑ v, (E.R v - (E.z v).v463997) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (w615795 E v p) * Real.log ℓ
  set b := fun j : ℕ => ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.B.w689796 ℓ (y.step ((E.w492462 : ℝ) - j))
    ((A.v132842 ℓ).v885041 ((padicValInt ℓ (w615795 E v p) : ℝ≥0) • E.z v)) with hb
  have steps : ∑ j ∈ Finset.range (2 * E.w492462), ((A.dg.deg (E.w915440 (j + 1)) - A.dg.deg (E.w915440 j)) +
      ht p * (w322504.w553964 (E.w915440 j) - j * w322504.w553964 (y.step ((E.w492462 : ℝ) - j))) + w322504.w553964
          (y.step ((E.w492462 : ℝ) - j)) * L -
      5 * w894435 (4 * E.w492462 + 1)) ≤ ∑ j ∈ Finset.range (2 * E.w492462),
          (b j + A.v957260 (y.step ((E.w492462 : ℝ) - j))) :=
    Finset.sum_le_sum fun j hj => by
      have hj := Finset.mem_range.1 hj
      linarith [w878374 A E p 𝔓 j hc hp hd, w858821 A E p j hc hp hj,
        w818903 (show 2 * j + 1 ≤ 4 * E.w492462 + 1 by omega)]
  have w607123 : ∑ j ∈ Finset.range (2 * E.w492462), b j = ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * (A.v132842 ℓ).b y
      ((A.v132842 ℓ).v885041 ((padicValInt ℓ (w615795 E v p) : ℝ≥0) • E.z v)) := by
    rw [hb, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ =>
        Finset.sum_comm.trans (Finset.sum_congr rfl fun ℓ _ => ?_)
    rw [w308600 ℓ int ((A.v132842 ℓ).w453492 _ 0).2.1, ← Finset.mul_sum,
      w954041 _ fun a => A.B.w689796 ℓ (y.step a) _]
  have height : ∑ j ∈ Finset.range (2 * E.w492462), A.v957260 (y.step ((E.w492462 : ℝ) - j)) = -A.D y := by
    rw [w105017 A y E.w492462 fin int, neg_neg, w954041 _ fun a => A.v957260 (y.step a)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib _ fun _ => 5 * w894435 _, ← Finset.mul_sum,
    ← Finset.sum_mul] at steps
  rw [Finset.sum_range_sub fun j => A.dg.deg (E.w915440 j), w263283, w545664 int, w607123, height,
      Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at steps
  linarith [w716618 E.w492462]

end w439130.w906888.v602443.w237942
