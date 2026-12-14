import P.M98263
import P.M65838
import P.M34102

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w237942
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013 w357961.w904492

namespace w733280

variable (A : v166225) {k : ℕ} (E : A.B.w494126 k)

theorem w740316 (ℓ : Nat.Primes) (n : A.X ℓ) : A.B.w689796 ℓ (⊥ : A.M.Sub Unit) n = 0 := by
  rw [w585747.w689796, A.B.w922226, (A.v132842 ℓ).w422231, v556251.w753899 n.pt.2]

theorem w349116 (ℓ : Nat.Primes) {n : A.X ℓ} (hn : (A.v132842 ℓ).w907786 n = 0) :
    A.B.w689796 ℓ (⊤ : A.M.Sub Unit) n = 0 := by
  have top := v556251.w034898 (ι := Unit) n.pt.2
  rw [v556251.w972527] at top
  rw [w585747.w689796, A.B.w922226, (A.v132842 ℓ).w557385, top]
  exact mul_eq_zero_of_right _ hn

theorem w308600 (ℓ : Nat.Primes) {y : A.M.F} {R : ℕ} (hy : w327685 y R) {n : A.X ℓ} (hn : (A.v132842 ℓ).w907786 n = 0) :
    (A.v132842 ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.B.w689796 ℓ (y.step i) n := by
  rw [(A.v132842 ℓ).w832949 y ((w438137.2 hy).v328050 one_pos) n hn]
  simp only [← A.B.w922226]
  exact hy.w266065 (fun S => A.B.w689796 ℓ S n) (w740316 A ℓ n) (w349116 A ℓ hn)

theorem w627213 (u : ℤ) (e : ℕ) : w837720 A.F (w645948.ev u e) = w781849 ((u : A.F), 1) e := by
  ext r i
  simp [w781849]

theorem w104825 (f : ℕ → ℝ) : ∑ i ∈ Finset.Ioc (-(E.w492462 : ℤ)) E.w492462, f (E.v498322 i) =
    ∑ e ∈ Finset.range (2 * E.w492462), f (e + 1) := by
  refine Finset.sum_nbij' (fun i => (E.w492462 - i).toNat) (fun e => E.w492462 - e) ?_ ?_ ?_ ?_ fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range, v999155.v498322, Int.ceil_intCast] at *
  all_goals first | (intros; omega) | (congr 1; omega)

theorem w772897 : ∑ e ∈ Finset.range (2 * E.w492462), E.w687699 (e + 1) = E.w492462 + ∑ v, (E.z v).v463997 := by
  have w865349 := E.w872725 0
  have zero : w322504.w553964 (E.w915440 0) = 0 := by rw [v747052.Sub.w791961 (E.w915440 0) ⊥, w322504.w629957]
  rw [zero_add (2 * E.w492462)] at w865349
  refine (Finset.sum_range_sub (fun e => w322504.w553964 (E.w915440 e)) _).trans ?_
  rw [zero, w865349, A.v296260, Finset.sum_add_distrib]
  simp [v999155.w492462, add_comm]

theorem w207766 (z : A.M.F) (R : ℕ) : (E.w629235 0).w625229 1 z R = 0 := by
  have e : E.w629235 0 = w657597.const ⊥ := w657597.ext (funext fun e' => (E.w561718 e').trans (w657597.w068711 e').symm)
  rw [e, w657597.w625229, w657597.w494597 _ (by simp), w657597.w729159, w738055, bot_inf_eq, w322504.w629957, w322504.w629957,
    mul_zero, sub_zero]

theorem w745154 {z : A.M.F} {R : ℕ} (hz : w327685 z R) {e : ℕ} (he : 2 * E.w492462 < e) :
    (E.w629235 e).w625229 1 z R = z.v463997 := by
  have top : E.w629235 e = w657597.const ⊤ := w657597.ext (funext fun e' => (E.w421981 he e').trans (w657597.w951173 e').symm)
  rw [top, w657597.w625229, w657597.w494597 _ (by simp), w657597.w729159, w800802, top_inf_eq, w022620, w918782,
    Fin.sum_univ_eq_sum_range fun i => w322504.w553964 (z.step (R - i)), ← hz.w499633, w322504.v296260, add_sub_cancel_right]

theorem w903050 {z : A.M.F} {R : ℕ} (hz : w327685 z R) : (E.h A.v296260).w625229 1 z R =
    ∑ e ∈ Finset.range (2 * E.w492462), (E.w629235 (e + 1)).w625229 1 z R - E.w492462 * z.v463997 := by
  have ae : (fun a : ℝ => (E.w629235 (E.v498322 a)).w625229 1 z R - if a < 0 then z.v463997 else 0) =ᵐ[volume]
      fun a => (E.w629235 (E.v498322 a)).w625229 1 z R - if a ≤ 0 then z.v463997 else 0 := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a (ha : a ≠ 0)
    simp only [le_iff_lt_or_eq, ha, or_false]
  have count : ∑ i ∈ Finset.Ioc (-(E.w492462 : ℤ)) E.w492462, (if (i : ℝ) ≤ 0 then z.v463997 else 0) = E.w492462 * z.v463997 := by
    have : (Finset.Ioc (-(E.w492462 : ℤ)) E.w492462).filter (fun i : ℤ => (i : ℝ) ≤ 0) = Finset.Ioc (-(E.w492462 : ℤ)) 0 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ioc, Int.cast_nonpos]
      omega
    rw [← Finset.sum_filter, this]
    simp
  refine (integral_congr_ae ae).trans ?_
  rw [w095602 one_pos (r := E.w492462) (fun a => ?_) (fun a ha => ?_) fun a ha => ?_]
  · simp only [mul_one, one_mul]
    rw [Finset.sum_sub_distrib, count, w104825 A E fun e => (E.w629235 e).w625229 1 z R]
  · simp only [div_one, one_mul, v999155.v498322, Int.ceil_intCast, Int.cast_nonpos, Int.ceil_nonpos]
  · have : ⌈a⌉ ≤ -(E.w492462 : ℤ) := Int.ceil_le.2 (by simpa using ha)
    rw [w745154 A E hz (by rw [v999155.v498322]; omega), ite_eq_left (ha.trans (by simp)), sub_self]
  · have : (E.w492462 : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by simpa using ha)
    rw [show E.v498322 a = 0 by rw [v999155.v498322]; omega, w207766,
      ite_eq_right (not_le.2 (lt_of_le_of_lt (by positivity) ha)), sub_self]

end w733280

open w733280 in
theorem w050896 (h : w860690) : w733280 := by
  intro A k E ℓ u z R h₀ hu hoff fin hz
  have w501155 := E.w093978 hoff.1
  rw [E.w775319 hoff] at w501155
  have steps := Finset.sum_le_sum fun e (_ : e ∈ Finset.range (2 * E.w492462)) =>
    h A E ℓ h₀ hu hoff fin hz (e + 1)
  rw [w308600 A ℓ w501155 ((A.v132842 ℓ).w453492 _ 0).2.1]
  simp only [E.w542641 hoff, ← w627213]
  rw [w104825 A E fun e => A.B.w689796 ℓ ((E.w915440 e).map (w837720 A.F (w645948.ev u e))) _, w903050 A E hz, w574944]
  refine le_trans (le_of_eq ?_) steps
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
    w772897 A E]
  ring

end w439130.w906888.v602443.w237942
