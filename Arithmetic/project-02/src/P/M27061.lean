import P.M89658
import P.M43902
import P.M11882
import P.M55885

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 v767560
open w439130.w906888.w682013.w597945 NumberField v896959

namespace w638772
section Pair
variable {A : v166225} {P : A.w682678} {K : ℕ} {N : Fin (K + 2) → ℤ} {t : v608917 P.1} {u y z : Fin (K + 2) → (A.v163401 P).M.F}
  {x z' : (A.v163401 P).M.F} {e : ℝ} (hd : ∀ v, dist (y v) (z v) ≤ e) (hu : ∀ v, dist (u v) (v467792 v • y v) ≤ 2)
  (hx : dist x (v568159 P.1 (fun v => w910115 (N v : ZMod P.1)) u (w356867 t)) ≤ 1)
include hd hu hx

theorem w800610 {b : ℝ} (inj : Function.Injective fun v => (N v : ZMod P.1))
    (exact : dist (v568159 P.1 (fun v => w910115 (N v : ZMod P.1)) (fun v => v467792 v • z v) (w356867 t))
      ((∑ v : Fin (K + 2), v467792 v) • z') ≤ b) :
    dist x ((∑ v : Fin (K + 2), v467792 v) • z') ≤ (2 + K / 2) * e + (1 + 2 * (K + 2) + b) := by
  have w994276 := (w603710 (A.v163401 P).mass P.1 (N := fun v => w910115 (N v : ZMod P.1)) (w353126.w001125.comp inj) u
    (fun v => v467792 v • z v) (w356867 t)).1
  have sum : ∑ v, dist (u v) (v467792 v • z v) ≤ (2 + K / 2) * e + 2 * (K + 2) := by
    refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (v467792 v : ℝ) * e + 2) fun v _ => ?_).trans_eq ?_
    · have w881442 := dist_triangle (u v) (v467792 v • y v) (v467792 v • z v)
      rw [w903466.v039638] at w881442
      linarith [hu v, mul_le_mul_of_nonneg_left (hd v) (v467792 v).coe_nonneg]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, w887932]
      simp
      ring
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add hx (w994276.trans sum)) exact).trans_eq (by ring))

theorem w698669 (w755921 : w312431) {r ρ μ : ℝ} (w575353 : 0 < r) (he : 2 * e ≤ r) (hy : ∀ v, w225675 (y v) = ρ)
    (hz : ∀ v, w225675 (z v) = r) (hr : w225675 z' = r) (mean : z'.v463997 = 0)
    (w482450 : ∑ v, r * (r - dist (u v) (z v)) - μ ≤ w530770 (v568159 P.1 (fun v => w910115 (N v : ZMod P.1)) u (w356867 t)) z') :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e - 1) - K * e ^ 2 - μ ≤ w225675 x.w219048 * r := by
  have hm : w357961.v296260 ((A.v163401 P).M.Sub Unit) = 1 := (A.v163401 P).mass
  have w351979 := w274152 w755921 w575353 he hz hy hd hu
  have w305471 := w000746 z' (v568159 P.1 (fun v => w910115 (N v : ZMod P.1)) u (w356867 t)) x
  have cs := (abs_le.1 (w248048 x.w219048 z'.w219048)).2
  have c₂ := mul_le_mul_of_nonneg_left ((w560912.w257955 hm _).trans_eq hr) (w603083 x.w219048)
  rw [w560912.w401340 hm, mean, mul_zero, sub_zero, w044525] at cs
  rw [hr, dist_comm, w044525] at w305471
  linarith [mul_le_mul_of_nonneg_left hx w575353.le]
end Pair

variable {A : v166225}
theorem w767305 (P : A.w682678) (y : A.M.F) : A.w420401 P y.w219048 = (A.w420401 P y).w219048 := by
  rw [w560912.w219048, w560912.w219048, v166225.w194888, v166225.w997375]

theorem w182498 (P : A.w682678) {y y' : A.M.F} {z z' : (A.v163401 P).M.F} {e : ℝ} (h : dist (A.w420401 P y) z ≤ e)
    (h' : dist (A.w420401 P y') z' ≤ e) (mean : z.v463997 = 0) : w530770 y.w219048 y'.w219048 ≤ w530770 z' z + (w225675 y.w219048 + w225675 z') * e := by
  have hm : w357961.v296260 ((A.v163401 P).M.Sub Unit) = 1 := (A.v163401 P).mass
  have red := v166225.w191662 P y.w219048 y'.w219048
  have a := w000746 (A.w420401 P y.w219048) (A.w420401 P y'.w219048) z'.w219048
  have b := w000746 z'.w219048 (A.w420401 P y.w219048) z.w219048
  rw [v166225.w466093, w044525 _ z'.w219048] at a
  rw [w560912.w401340 hm z' z, mean, mul_zero, sub_zero] at b
  have a' := mul_le_mul_of_nonneg_left ((w560912.w473092 hm _ _).trans h') (w603083 y.w219048)
  have b' := mul_le_mul (w560912.w257955 hm z') ((w560912.w473092 hm _ _).trans h) dist_nonneg (w603083 z')
  rw [← w767305] at a' b'
  linarith

theorem w302418 {y : A.M.F} {ρ : ℕ} (fin : A.w152852 y) (w501155 : w904492.w327685 y ρ) (hρ : 4 ≤ ρ) {K : ℕ} (v : Fin (K + 2)) :
    ∃ y', A.v011500 ρ (v467792 v * A.D y) y' ∧ dist y' (v467792 v • y) ≤ 2 := by
  unfold v467792
  split_ifs
  · exact ⟨y, ⟨fin, w501155, by simp⟩, by simp⟩
  · obtain ⟨y', f, l, d, w305471⟩ := A.w665973 fin w501155.w694196 2⁻¹
    refine ⟨y', ⟨f, l.mono (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.ceil_le.2 ?_) (Nat.sub_one_lt (n := ρ) (by omega)))),
      d⟩, w305471⟩
    have : (4 : ℝ) ≤ ρ := by exact_mod_cast hρ
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith

theorem w027893 {q a b : ℝ} (hq : 1 < q) (hab : a ≤ b) (hb : 1 ≤ b) :
    ∃ m : ℕ, 0 < m ∧ 2 * a ≤ q ^ m ∧ q ^ m ≤ 2 * (q * b) := by
  obtain ⟨m, lo, hi⟩ := exists_nat_pow_near (show 1 ≤ 2 * b by linarith) hq
  refine ⟨m + 1, m.succ_pos, by linarith, ?_⟩
  rw [pow_succ]
  linarith [mul_le_mul_of_nonneg_right lo (zero_le_one.trans hq.le)]

theorem w877747 {k p : ℕ} (h : k < p) : Function.Injective fun v : Fin k => ((-(((v : ℕ) : ℤ) + 1) : ℤ) : ZMod p) :=
  fun v v' e => by
  have dvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  have h₁ := v.2
  have h₂ := v'.2
  have := Int.eq_zero_of_abs_lt_dvd dvd (abs_lt.2 ⟨by omega, by omega⟩)
  exact Fin.ext (by omega)

theorem w403986 {s : A.v129527} {Q : ℕ} {N : ℤ} (hQ : 0 < Q) (hN : N ≠ 0) (h : 2 * house (s : A.F) ≤ Q) : s ≠ N * Q := by
  rintro rfl
  have e : (((N : A.v129527) * (Q : A.v129527) : A.v129527) : A.F) = ((N * Q : ℤ) : A.F) := by push_cast; rfl
  rw [e, house_intCast] at h
  have h' : 2 * |N * Q| ≤ Q := by exact_mod_cast h
  rw [abs_mul, Nat.abs_cast] at h'
  nlinarith [Int.one_le_abs hN]
end w638772

end w439130.w906888.w682013.v992012
