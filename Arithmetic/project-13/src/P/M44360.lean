import P.M89280
import P.M96186
import P.M11882
import P.M55885

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013
open w357961 w357961.w075803 w903466 v767560

namespace w597945
variable {A : v166225} {n : ℕ} {L : w140411 A n}
structure v502187 (L : w140411 A n) (K : ℕ) : Prop where
  range : (K + 2) * L.ρ ≤ L.S.w392597 ∧ 2 * (K + 2) < L.S.pmin ∧ ((K + 2 : ℕ) : ℝ) ≤
      Real.exp L.x ∧ 4 ≤ L.ρ
  w987722 : 2 * L.N * Real.exp (n * L.S.w794754 - L.x) ≤ L.π ∧ 2 * L.N * Real.exp (-L.x) ≤ L.π
  height : 0 ≤ L.h ∧ L.U * L.h ≤ L.top / 2 ∧
      (((K + 2 : ℕ) : ℝ) + 1) * w023137 L.S.c₀ (K + 2) L.ρ (K + 2) ≤ L.h ∧
    (2 + K / 2) * L.top + w993491 L.S.c₀ (K + 2) L.ρ (K + 2) ≤ (L.U : ℝ) ^ 14 * L.top
  w456622 : 4 * ((K + 2 : ℕ) * L.ρ) * ((L.U : ℝ) ^ 14 * L.top) / L.S.η + 2 * (K + 2 : ℕ) *
      (2 * L.J) ≤ L.μ₁ ∧
    ((K + 2 : ℕ) : ℝ) + 1 ≤ L.J ∧ (L.U + 1) * L.μ₁ < L.S.card ∧ 0 ≤ L.μ₁
  w286316 : 0 < L.ε ∧ √(4 * ((K + 2 : ℕ) * L.ρ) * L.S.η) ≤ 1 ∧ 1 + 2 * (K + 2) + √(2 * L.S.κ) ≤
      (2 + K / 2) * (L.ε / 2)
  w464261 : ∀ r e : ℝ, 0 ≤ r → 0 ≤ e → e ≤ L.U * L.ε → L.S.κ ≤ r ^ 2 → r ^ 2 ≤
      n * L.S.κ * (L.U : ℝ) ^ 2 →
    (0 : ℝ) < L.S.lam ∧ L.S.lam / 2 ≤ r ∧ 2 * e ≤ r ∧
    L.S.κ + K * e ^ 2 + r * (4 * e + 4 * (K + 2) + 1) ≤ (L.S.lam : ℝ) ^ 2 / 2 ∧
    L.S.κ + K * e ^ 2 + r * (4 * e + 4 * (K + 2) + 1) + (e + L.ε / 2) * L.S.lam ≤ L.κ₁

end w597945

end w439130.w906888.w682013

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013
open w357961 w357961.w075803 w903466 v767560
open w439130.E (v936915 w931289 w932892 w060389 w395727)
open w439130.E.w816080 (v987712)

namespace w597945
variable {A : v166225} {n : ℕ} {S : v501792 A n} {P : A.w682678} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜]
  {w : 𝒜 → A.v129527} {j : Fin n}
  {K : ℕ} {N : Fin (K + 2) → ℤ} {s : A.v129527} {E : w648824 A n P (𝒜 ⊕ 𝒜)}
  {u y : Fin (K + 2) → (A.v163401 P).M.F} {x : (A.v163401 P).M.F}
  {e : ℝ} (hP : P ∈ S.W) (w405995 : w369767 fun ω α => E α ω) (frame : w999350 P (w284285 w 0))
  (inj : Function.Injective fun v => (N v : ZMod P.1))
  (unit : ∀ v, IsUnit (P.2 s - (N v : v608917 P.1)))
  (hd : ∀ v, dist (y v) (S.v749107 (w284285 w (N v)) (w685963 j) P E) ≤ e)
  (hu : ∀ v, dist (u v) (v467792 v • y v) ≤ 2)
  (hx : dist x (v568159 P.1 (fun v => w910115 (N v : ZMod P.1)) u (w356867 (P.2 s))) ≤ 1)
include hP w405995 frame inj unit hd hu hx

theorem w504365 : dist x ((∑ v : Fin (K + 2), v467792 v) • S.v749107 (w284285 w s)
    (w685963 j) P E) ≤
    (2 + K / 2) * e + (1 + 2 * (K + 2) + √(2 * S.κ)) := by
  have exact := (S.cont P hP).fibre E _ j K N v467792 (P.2 s) w405995 frame inj unit (if_pos (by simp))
      (if_pos (by simp))
    fun v => by unfold v467792; split_ifs <;> norm_num
  simp only [← map_intCast P.2, ← w162352] at exact
  have w994276 := (w603710 (A.v163401 P).mass P.1 (N := fun v => w910115 (N v : ZMod P.1))
      (w353126.w001125.comp inj) u
    (fun v => v467792 v • S.v749107 (w284285 w (N v)) (w685963 j) P E) (w356867 (P.2 s))).1
  have sum : ∑ v, dist (u v) (v467792 v • S.v749107 (w284285 w (N v)) (w685963 j) P E) ≤
      (2 + K / 2) * e + 2 * (K + 2) := by
    refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (v467792 v : ℝ) * e + 2) fun v _ =>
        ?_).trans_eq ?_
    · have w881442 := dist_triangle (u v) (v467792 v • y v)
          (v467792 v • S.v749107 (w284285 w (N v)) (w685963 j) P E)
      rw [w903466.v039638] at w881442
      linarith [hu v, mul_le_mul_of_nonneg_left (hd v) (v467792 v).coe_nonneg]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, w887932]
      simp
      ring
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add hx (w994276.trans sum)) exact).trans_eq
      (by ring))

theorem w909724 (w755921 : w312431) {r ρ : ℝ} (w575353 : 0 < r) (he : 2 * e ≤ r)
    (hy : ∀ v, w225675 (y v) = ρ)
    (hr : ∀ t, w225675 (S.v749107 (w284285 w t) (w685963 j) P E) = r ∧
        (S.v749107 (w284285 w t) (w685963 j) P E).v463997 = 0) :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e - 1) - K * e ^ 2 - S.κ ≤ w225675 x.w219048 * r := by
  have hm : w357961.v296260 ((A.v163401 P).M.Sub Unit) = 1 := (A.v163401 P).mass
  have w482450 := (S.cont P hP).w482450 E _ (w685963 j) (fun _ : Unit => false) (fun _ => true)
      (K + 2) N u (P.2 s) w405995 frame
    (by rintro (_ | _) (_ | _) h <;> simp_all) (fun _ => w903596 j) inj unit
  simp only [← map_intCast P.2, ← w162352, w414012, Finset.univ_unique,
      Finset.sum_singleton] at w482450
  have w838100 : ∑ v, r * (r - dist (u v) (S.v749107 (w284285 w (N v)) (w685963 j) P E)) - S.κ ≤
      w530770 (v568159 P.1 (fun v => w910115 (N v : ZMod P.1)) u (w356867 (P.2 s)))
               (S.v749107 (w284285 w s) (w685963 j) P E) :=
    (hr 0).1 ▸ w482450
  have w351979 := w274152 w755921 w575353 he (fun v => (hr (N v)).1) hy hd hu
  have w305471 := w000746 (S.v749107 (w284285 w s) (w685963 j) P E)
    (v568159 P.1 (fun v => w910115 (N v : ZMod P.1)) u (w356867 (P.2 s))) x
  have cs := (abs_le.1 (w248048 x.w219048 (S.v749107 (w284285 w s) (w685963 j) P E).w219048)).2
  have c₂ := mul_le_mul_of_nonneg_left ((w560912.w257955 hm _).trans_eq (hr s).1) (w603083 x.w219048)
  rw [w560912.w401340 hm, (hr s).2, mul_zero, sub_zero, w044525] at cs
  rw [(hr s).1, dist_comm, w044525] at w305471
  linarith [mul_le_mul_of_nonneg_left hx w575353.le]
end w597945
open w597945

end w439130.w906888.w682013

end

end
