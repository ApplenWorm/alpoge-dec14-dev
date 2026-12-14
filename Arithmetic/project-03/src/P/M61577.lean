module

public import P.M45441
public import P.M11882

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803.w700974
open w903466

variable {A : v746865} (d : v622112 A) {y z : A.M.F}

theorem w665973 (w971534 : A.w152852 y) {r : ℝ} (hy : y.v804745 r) (t : ℝ≥0) :
    ∃ y', A.w152852 y' ∧ w904492.w327685 y' (⌈(t : ℝ) * r⌉₊ + 1) ∧ d.D y' ≤ t * d.D y ∧ dist y' (t • y) ≤ 2 := by
  obtain ⟨θ, hθ, hD⟩ := d.w277124 (w971534.smul t) one_pos
  refine ⟨((t • y).v189190 1 θ one_pos).v933416 (-θ), ((w971534.smul t).v189190 θ one_pos).v933416 _,
    w352097.w948806 (hy.smul t) hθ, ?_, ?_⟩
  · rw [w352097.w577488, ← d.w179796 t 0 y, w560912.w352774]
    exact hD
  · have shift := w560912.w287306 (w352097.w136977 A) ((t • y).v189190 1 θ one_pos) (-θ)
    have round := w560912.w756577 (θ := θ) one_pos (t • y)
    rw [w352097.w136977, Real.sqrt_one, dist_comm] at round
    rw [abs_neg, abs_of_nonneg hθ.1] at shift
    linarith [dist_triangle (((t • y).v189190 1 θ one_pos).v933416 (-θ)) ((t • y).v189190 1 θ one_pos) (t • y), hθ.2]

theorem w347046 {C : ℝ} (hA : d.w339979 C) {r : ℕ} (hr : 1 ≤ r) (w971534 : A.w152852 y) (w001209 : A.w152852 z)
    (hy : w904492.w327685 y r) (hz : w904492.w327685 z r) (T : Finset Nat.Primes) :
    d.D (y ⊞₂ z) + ∑ P ∈ T, A.v345744 P y z * Real.log P ≤ d.D y + d.D z + 2 * C * (r : ℝ) ^ 2 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have my := w438137.2 hy
  have w646542 := w438137.2 hz
  have box := hA.box y z 1 r one_pos hr' w971534 w001209 my w646542
  have part := (d.w729384 one_pos w971534 w001209 my w646542).sum_le_tsum T fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (v746865.w643934 ℓ y z)
  have log : Real.log (2 * r) ≤ 2 * r := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have w194281 := mul_le_mul_of_nonneg_left log (mul_nonneg hA.nonneg (by linarith : (0 : ℝ) ≤ r))
  simp only [v622112.w354763, div_one] at box
  simp only [mul_comm (A.v345744 _ y z)]
  linarith

variable {ι : Type} (y : ι → A.M.F)

structure w499469 (C : ℝ) (ρ : ℕ) (s : Finset ι) (Y : A.M.F) (err : Nat.Primes → ℝ) : Prop where
  fin : A.w152852 Y
  mean : Y.v463997 = ∑ l ∈ s, (y l).v463997
  w354834 : ∀ P, 0 ≤ err P
  height : ∀ T : Finset Nat.Primes,
    d.D Y + ∑ P ∈ T, err P * Real.log P ≤ ∑ l ∈ s, d.D (y l) + s.card * (2 * C * (ρ : ℝ) ^ 2)
  red : ∀ (P : Nat.Primes) {W : Type} [AddCommMonoid W] (f : W → (A.res P).M.F) (a : ι → W), f 0 = 0 →
    (∀ u v, f (u + v) = f u ⊞₂ f v) →
    dist (A.w420401 P Y) (f (∑ l ∈ s, a l)) ≤ ∑ l ∈ s, dist (A.w420401 P (y l)) (f (a l)) + s.card * √(8 * ρ * err P)

theorem w495990 {C : ℝ} (hA : d.w339979 C) {r ρ : ℕ} (hρ : 1 ≤ ρ) (fin : ∀ l, A.w152852 (y l))
    (w501155 : ∀ l, w904492.w327685 (y l) r) (s : Finset ι) (hs : s.card * r ≤ ρ) :
    ∃ Y err, w904492.w327685 Y (s.card * r) ∧ w499469 d y C ρ s Y err := by
  induction s using Finset.cons_induction with
  | empty =>
    refine ⟨0, 0, w904492.w327685.v665726.v558824 (Nat.zero_le _), .v665726, by simp [w560912.w745794], fun _ => le_rfl,
      fun T => by simp [d.w379477], fun P W _ f a f₀ _ => ?_⟩
    have : A.w420401 P 0 = 0 := by simpa using v746865.w817772 P 0 (0 : A.M.F)
    simp [this, f₀]
  | cons l s hl ih =>
    rw [Finset.card_cons, add_one_mul] at hs
    obtain ⟨Y, err, w061016, h⟩ := ih (by omega)
    have w330244 : w904492.w327685 (y l) ρ := (w501155 l).v558824 (by omega)
    have w453416 : w904492.w327685 Y ρ := w061016.v558824 (by omega)
    have col := fun P => v746865.w643934 P (y l) Y
    refine ⟨y l ⊞₂ Y, fun P => A.v345744 P (y l) Y + err P, ((w501155 l).w789712 w061016).v558824 ?_, (fin l).box h.fin, ?_,
      fun P => add_nonneg (col P) (h.w354834 P), fun T => ?_, fun P W _ f a f₀ add => ?_⟩
    · rw [Finset.card_cons, add_one_mul, add_comm]
    · rw [w560912.w115079, h.mean, Finset.sum_cons]
    · have step := w347046 d hA hρ (fin l) h.fin w330244 w453416 T
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_cons, Finset.card_cons, Nat.cast_add, Nat.cast_one]
      linarith [h.height T]
    · have step := (d.w462413 one_pos (fin l) h.fin (w438137.2 w330244) (w438137.2 w453416) P).1
      have mono : ∀ {e : ℝ}, e ≤ A.v345744 P (y l) Y + err P → √(8 * ρ * e) ≤ √(8 * ρ * (A.v345744 P (y l) Y + err P)) :=
        fun he => Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left he (by positivity))
      have new := (Real.le_sqrt_of_sq_le step).trans (mono (le_add_of_nonneg_right (h.w354834 P)))
      have w570199 := mul_le_mul_of_nonneg_left (mono (le_add_of_nonneg_left (col P))) (Nat.cast_nonneg (α := ℝ) s.card)
      have both := w933315 (A.w420401 P (y l)) (A.w420401 P Y) (f (a l)) (f (∑ l ∈ s, a l))
      have w881442 := dist_triangle (A.w420401 P (y l ⊞₂ Y)) (A.w420401 P (y l) ⊞₂ A.w420401 P Y) (f (a l) ⊞₂ f (∑ l ∈ s, a l))
      simp only [Finset.sum_cons, Finset.card_cons, Nat.cast_add, Nat.cast_one, add]
      linarith [h.red P f a f₀ add]

end w357961.w075803.w700974
