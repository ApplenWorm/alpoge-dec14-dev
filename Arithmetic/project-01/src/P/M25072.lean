import P.M89658
import P.M40766

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466

namespace w188647

theorem w209821 (A : v166225) (T : A.M.Sub Unit) : w225675 (w560912.v777704 T).w219048 ≤ 1 := by
  have hm : w357961.v296260 (A.M.Sub Unit) = 1 := A.v296260
  have h₁ := w560912.w257955 hm (w560912.v777704 T)
  have h₂ : w225675 (w560912.v777704 T) ^ 2 ≤ 1 := (w560912.w626534 T).trans_le ((w560912.w021539 T).trans_eq hm)
  exact h₁.trans ((sq_le_one_iff₀ (w603083 _)).1 h₂)

theorem w253673 {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : v479324 A n}
    {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : v235887 K dep τ) {z : ι → K.C → ℤ} (hz : a.w668408 z) :
    w878527 K a.q a.w892880 2 z := fun l I =>
  (hz l I).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

end w188647

open w188647

theorem w235320 : w602359 := by
  intro w566272 w223887 w889512 w907312 A n ι _ _ K dep τ a hK hS V z x hz hx w240261
  have w727006 := w223887 K hK
  have w988505 := w566272 K.S a.F
  obtain ⟨w601594, w795580, w305054⟩ := w907312 a hK hS V x hx w240261
  have w356087 : K.w698470 (((1 : ℕ) : ℝ≥0) • w560912.v777704 (x.eval V.val)) :=
    (w727006.ind 1 _ 0 w601594 w795580 hK.w886673 (w727006.mono 0 1 0 w727006.zero zero_le_one)).1
  have w495259 := w727006.mv (a.mv z)⁻¹ _ w356087.1
  have hmid := w495259.2.2.2.2 w356087
  have hinv := ((w889512 K).2 dep z 0).2.2.1
  have w018716 := ((w889512 K).2 dep (-z) 0).2.2.2.1.1
  have w524750 : K.S.w836350 a.F (((1 : ℕ) : ℝ≥0) • w560912.v777704 (x.eval V.val))
      (((1 : ℕ) : ℝ) / (K.Q : ℝ) ^ 15) (10 * K.π + K.π) ((K.Q : ℝ) ^ 10 * K.μ) :=
    w988505.mono _ _ _ _ _ _ _ (w305054 1) le_rfl (by linarith [hK.w987722.1])
      (mul_le_mul_of_nonneg_right (hK.v321964 (by norm_num)) hK.w837146)
  have w800729 := w988505.move (w093002 K dep z) (w093002 K dep (-z)) (a.mv z) _ _ _ _ _ a.w024166.1
    (a.w616100 z (w253673 a hz)) w018716 hinv w524750
  have htop := a.top _ _ hmid (by positivity) w800729
  have hvol : (A.v132842 a.q).w907786 (a.mv z • a.Λ) = 0 := (A.w713460 a.q (a.mv z) a.Λ).1.trans a.w907786
  have h₃ := K.S.w727006.twist.ind a.q (a.mv z • a.Λ) (x.eval V.val) ((1 : ℕ) : ℝ≥0) hvol
  have h₁ := (K.S.w727006.twist.inv a.q (a.mv z) a.Λ).2 _ hmid.1
  rw [smul_inv_smul, h₃] at h₁
  have hΨ : a.v494687 z (x.eval V.val) =
      -A.w781854 a.q a.Λ ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • w560912.v777704 (x.eval V.val)) := by
    rw [← h₁]
    simp [v235887.v494687]
  have hn : w225675 ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • w560912.v777704 (x.eval V.val)).w219048 ≤ 1 := by
    rw [w495259.2.1, w560912.w500733, w889675]
    simpa using w209821 A (x.eval V.val)
  have w513829 := hK.w705503
  have e₁ : K.w485201 10 * K.J * w225675 ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • w560912.v777704 (x.eval V.val)).w219048 ≤
      K.w485201 10 * K.J := mul_le_of_le_one_right (mul_nonneg (hK.w317451 10).le w513829.le) hn
  have e₂ : (K.Q : ℝ) ^ 11 * K.lam * K.J * (((1 : ℕ) : ℝ) / (K.Q : ℝ) ^ 15) = K.w485201 4 * K.J := by
    have := hK.w654653 15
    have := hK.w654653 4
    simp only [v479324.w485201, v479324.lam, Nat.cast_one]
    field_simp
  have e₃ : K.w485201 10 + K.w485201 4 + K.w485201 40 ≤ K.w485201 2 := by
    linarith [hK.w841343 (i := 3) (j := 10) (by norm_num), hK.w841343 (i := 3) (j := 4) (by norm_num),
      hK.w841343 (i := 3) (j := 40) (by norm_num), hK.w059576 (i := 2) (j := 3) (by norm_num),
      hK.w317451 3]
  have e₄ := mul_le_mul_of_nonneg_right e₃ w513829.le
  rw [hΨ]
  linarith

end w439130.w906888.w682013.v992012
