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
    ∃ y', A.w152852 y' ∧ w904492.w327685 y' (⌈(t : ℝ) * r⌉₊ + 1) ∧ d.D y' ≤ t * d.D y ∧
      dist y' (t • y) ≤ 2 := by
  obtain ⟨θ, hθ, hD⟩ := d.w277124 (w971534.smul t) one_pos
  set w := (t • y).v189190 1 θ one_pos
  refine ⟨w.v933416 (-θ), ((w971534.smul t).v189190 θ one_pos).v933416 _,
    w352097.w948806 (hy.smul t) hθ, ?_, ?_⟩
  · rw [w352097.w577488, ← d.w179796 t 0 y, w560912.w352774]
    exact hD
  · have hm := w352097.w136977 A
    have e₁ : dist (w.v933416 (-θ)) w ≤ 1 := by
      rw [w560912.w287306 hm, abs_neg, abs_of_nonneg hθ.1]
      exact hθ.2.le
    have e₂ : dist w (t • y) ≤ 1 := by
      simpa [hm, dist_comm] using w560912.w756577 (θ := θ) one_pos (t • y)
    linarith [dist_triangle (w.v933416 (-θ)) w (t • y)]

theorem w347046 {C : ℝ} (hA : d.w339979 C) {r : ℕ} (hr : 1 ≤ r) (w971534 : A.w152852 y)
    (w001209 : A.w152852 z) (hy : w904492.w327685 y r) (hz : w904492.w327685 z r) (T : Finset Nat.Primes) :
    d.D (y ⊞₂ z) + ∑ P ∈ T, A.v345744 P y z * Real.log P ≤
      d.D y + d.D z + 2 * C * (r : ℝ) ^ 2 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have my := w438137.2 hy
  have w646542 := w438137.2 hz
  have box := hA.box y z 1 r one_pos hr' w971534 w001209 my w646542
  have part := (d.w729384 one_pos w971534 w001209 my w646542).sum_le_tsum T fun P _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (v746865.w643934 P y z)
  have w463900 : Real.log (2 * r / 1) ≤ 2 * r := by
    rw [div_one]
    exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hC := mul_le_mul_of_nonneg_left w463900 (mul_nonneg hA.nonneg (by linarith : (0 : ℝ) ≤ r))
  simp only [v622112.w354763] at box
  simp only [mul_comm (A.v345744 _ y z)]
  linarith

variable {ι : Type} (y : ι → A.M.F)

structure w499469 (C : ℝ) (ρ : ℕ) (s : Finset ι) (Y : A.M.F) (err : Nat.Primes → ℝ) : Prop where
  fin : A.w152852 Y
  mean : Y.v463997 = ∑ l ∈ s, (y l).v463997
  w354834 : ∀ P, 0 ≤ err P
  height : ∀ T : Finset Nat.Primes,
    d.D Y + ∑ P ∈ T, err P * Real.log P ≤
      ∑ l ∈ s, d.D (y l) + s.card * (2 * C * (ρ : ℝ) ^ 2)
  red : ∀ (P : Nat.Primes) {W : Type} [AddCommMonoid W] (f : W → (A.res P).M.F) (a : ι → W),
    f 0 = 0 →
    (∀ u v, f (u + v) = f u ⊞₂ f v) →
    dist (A.w420401 P Y) (f (∑ l ∈ s, a l)) ≤
      ∑ l ∈ s, dist (A.w420401 P (y l)) (f (a l)) + s.card * √(8 * ρ * err P)

theorem w495990 {C : ℝ} (hA : d.w339979 C) {r ρ : ℕ} (hρ : 1 ≤ ρ)
    (fin : ∀ l, A.w152852 (y l)) (w501155 : ∀ l, w904492.w327685 (y l) r) (s : Finset ι)
    (hs : s.card * r ≤ ρ) :
    ∃ Y err, w904492.w327685 Y (s.card * r) ∧ w499469 d y C ρ s Y err := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, 0, by simpa using w904492.w327685.v665726,
      ⟨v746865.w152852.v665726, by simp [w560912.w745794], fun _ => le_rfl, fun T => by simp [d.w379477], ?_⟩⟩
    intro P W _ f a h0 _
    have h : A.w420401 P 0 = 0 := w560912.w200962 _ _ _
    simp [h, h0]
  | @insert l s hl ih =>
    rw [Finset.card_insert_of_notMem hl] at hs ⊢
    have hs' : s.card * r ≤ ρ := le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) hs
    obtain ⟨Y, err, w369714, hY⟩ := ih hs'
    have ly : w904492.w327685 (y l) ρ := (w501155 l).mono (le_trans (by nlinarith) hs)
    have w380130 : w904492.w327685 Y ρ := w369714.mono hs'
    refine ⟨y l ⊞₂ Y, fun P => A.v345744 P (y l) Y + err P, ?_,
      ⟨(fin l).box hY.fin, ?_, fun P => add_nonneg (v746865.w643934 P _ _) (hY.w354834 P),
        ?_, ?_⟩⟩
    · simpa [add_mul, add_comm] using (w501155 l).box w369714
    · rw [w560912.w115079, hY.mean, Finset.sum_insert hl]
    · intro T
      have k := w347046 d hA hρ (fin l) hY.fin ly w380130 T
      have h := hY.height T
      rw [Finset.sum_insert hl, Finset.card_insert_of_notMem hl]
      push_cast
      simp only [add_mul, one_mul, Finset.sum_add_distrib]
      linarith
    · intro P W _ f a h0 hf
      simp only [Finset.sum_insert hl, Finset.card_insert_of_notMem hl]
      rw [hf]
      have c0 := v746865.w643934 P (y l) Y
      have e0 := hY.w354834 P
      have s1 := Real.abs_le_sqrt ((d.w462413 one_pos (fin l) hY.fin (w438137.2 ly)
        (w438137.2 w380130) P).1.trans
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity) :
            _ ≤ 8 * (ρ : ℝ) * (A.v345744 P (y l) Y + err P)))
      have s2 := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) (by positivity) :
        8 * (ρ : ℝ) * err P ≤ 8 * ρ * (A.v345744 P (y l) Y + err P))
      rw [abs_of_nonneg dist_nonneg] at s1
      have := mul_le_mul_of_nonneg_left s2 s.card.cast_nonneg
      push_cast
      linarith [hY.red P f a h0 hf,
        w933315 (A.w420401 P (y l)) (A.w420401 P Y) (f (a l)) (f (∑ l ∈ s, a l)),
        dist_triangle (A.w420401 P (y l ⊞₂ Y)) (A.w420401 P (y l) ⊞₂ A.w420401 P Y)
          (f (a l) ⊞₂ f (∑ l ∈ s, a l))]
end w357961.w075803.w700974
