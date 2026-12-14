import P.M32672
set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w023594
open Matrix Finset Polynomial

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {T T' B d : ℕ} {a π ψ e e' : Matrix n n ℚ} {Q j : Matrix n n ℝ}
theorem v252668 {p p' : Matrix n n ℝ} (h : w544874 Q) (s : w325014 Q p p) (s' : w325014 Q p' p') (i : p * p = p) (i' : p' * p' = p') :
    (p * p').trace ≤ Fintype.card n ∧ ((1 - p + p') * (1 - p + p')).trace ≤ 4 * Fintype.card n := by
  have a := (h.v840495 (w325014.v122109.v121055 s)).1
  have b := (h.v840495 (w325014.v122109.v121055 s')).1
  have c := (h.v840495 (s.v121055 s')).1
  have d := (h.v840495 ((w325014.v122109.v121055 s).v121055 s')).1
  have f := (h.v840495 s).1
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, i, i', trace_sub, trace_add, trace_one, trace_mul_comm p' p] at *
  constructor <;> linarith
structure v413950 (ψ a : Matrix n n ℚ) (Q j : Matrix n n ℝ) (B : ℕ) (e : Matrix n n ℚ) : Prop where
  i : e * e = e
  s : w325014 ψ e e
  c : a * e = e * a
  d : w806956 B e
  w391106 : j * R e = R e * j
  w403562 : j ^ 2 * R e = -R e
  w868977 : Q * R e = R ψ * j * R e
theorem v413950.v728589 (x : v413950 ψ a Q j B e) (h : w544874 Q) (k : ψᵀ = -ψ) (s : w325014 (R ψ) j (-j)) : w325014 Q (R e) (R e) := by
  have := congrArg transpose x.w868977
  rw [transpose_mul, h.1, transpose_mul, transpose_mul, ← w667923 (A := ψ), k, w063463, mul_neg, s, mul_neg (R ψ), neg_neg, ← mul_assoc, x.s.R,
    mul_assoc, ← x.w391106, ← mul_assoc, ← x.w868977] at this
  exact this
theorem v780494 (h : w544874 Q) (k : ψᵀ = -ψ) (u : IsUnit ψ) (s : w325014 (R ψ) j (-j)) (x : v413950 ψ a Q j B e) (x' : v413950 ψ a Q j B e') (T1 : 1 ≤ T)
    (l : 4 * Fintype.card n ≤ T) (l' : B * B ≤ T) : ∃ π s, v413950 ψ a Q j ((T ^ 2 * 2) ^ Fintype.card n) π ∧ e * π = π ∧ π * e = π ∧ e' * π = 0 ∧
      π * e' = 0 ∧ s * (e' * e) = e - π ∧ e * e' * s = e - π ∧ π.rank + (e' * e).rank = e.rank ∧ π.rank + (e * e').rank = e.rank := by
  obtain ⟨q, q0, w147868, d⟩ := ((w918407.add x.d.v480196).add x'.d).w443571
  rw [← sub_eq_add_neg] at d
  have i : R e * R e = R e := v808235.symm.trans (congrArg R x.i)
  have i' : R e' * R e' = R e' := v808235.symm.trans (congrArg R x'.i)
  have t := x.v728589 h k s
  have t' := x'.v728589 h k s
  obtain ⟨p, p1, p2⟩ := w962033 (T := T ^ 2) h (by simpa using ((w325014.v122109.v121055 t).add t').smul (q : ℝ)) d (one_le_pow₀ T1) (by
    have a : (q : ℝ) ≤ T := by exact_mod_cast w147868.trans (by rwa [one_mul])
    have b : (4 * Fintype.card n : ℝ) ≤ T * T := by exact_mod_cast l.trans (Nat.le_mul_self T)
    simp only [w736930, w665101, w687684, w218859, smul_mul_smul_comm, trace_smul, smul_eq_mul, Rat.cast_natCast]
    calc _ ≤ (q * q : ℝ) * (T * T) := by gcongr; exact (v252668 h t t' i i').2.trans b
      _ ≤ T * T * (T * T) := by gcongr
      _ = _ := by push_cast; ring)
  have H1 := ((w325014.v122109.v121055 x.s).add x'.s).smul (q : ℚ)
  have H2 : Commute a ((q : ℚ) • (1 - e + e')) := (((Commute.one_right a).sub_right x.c).add_right x'.c).smul_right _
  have w478572 : Commute j (R ((q : ℚ) • (1 - e + e'))) := by
    simpa using (((Commute.one_right j).sub_right x.w391106).add_right x'.w391106).smul_right (q : ℝ)
  have w836303 : (q : ℚ) • (1 - e + e') * e = (q : ℚ) • (e' * e) := by simp [add_mul, sub_mul, x.i]
  have w678560 : e * (q : ℚ) • (1 - e + e') = (q : ℚ) • (e * e') := by simp [mul_add, mul_sub, x.i]
  have z : (1 - R e + R e') * R (1 - aeval ((q : ℚ) • (1 - e + e')) p * (q : ℚ) • (1 - e + e')) = 0 := by
    rw [smul_mul_assoc, smul_eq_zero_iff_right (by positivity)] at p1
    simpa only [w665101, w687684, w218859, w779143, v808235] using congrArg R p1
  generalize (q : ℚ) • (1 - e + e') = H at *
  have c : aeval H p * H = H * aeval H p := w144029 rfl p
  have c2 : Commute a (aeval H p) := (w144029 H2.symm p).symm
  have w915672 : Commute j (R (aeval H p)) := by rw [w685235]; exact (w144029 w478572.symm _).symm
  have s1 := w325014.v122109.v121055 ((H1.w455305 p).mul H1)
  rw [← c] at s1
  have w905775 := (Commute.one_right a).sub_right (c2.mul_right H2)
  have w383179 : Commute j (R (1 - aeval H p * H)) := by simpa using (Commute.one_right j).sub_right (w915672.mul_right w478572)
  have f1 : (q : ℚ) • aeval H p * (e' * e) = e - (1 - aeval H p * H) * e := by simp [sub_mul, mul_assoc, w836303]
  have f2 : e * e' * (q : ℚ) • aeval H p = e - e * (1 - aeval H p * H) := by simp [mul_sub, c, ← mul_assoc, w678560]
  have ii : (1 - aeval H p * H) * (1 - aeval H p * H) = 1 - aeval H p * H := by rw [sub_mul, mul_assoc, p1]; simp
  generalize 1 - aeval H p * H = π, (q : ℚ) • aeval H p = σ at *
  have i0 : (1 - R e) * (1 - R e) = 1 - R e := by simp [mul_sub, sub_mul, i]
  have e1 : e * π = π := w069859 (Eq.symm (by simpa [sub_mul, sub_eq_zero] using h.v224196 (w325014.v122109.v121055 t) t' i0 i' z))
  have e2 : e' * π = 0 := w069859 (by simpa using h.v224196 t' (w325014.v122109.v121055 t) i' i0 (add_comm _ (R e') ▸ z))
  have w694113 : π * e = π := u.mul_left_cancel ((Eq.symm (x.s.mul s1)).trans (e1.symm ▸ s1))
  have w033666 : π * e' = 0 := u.mul_left_cancel ((Eq.symm (x'.s.mul s1)).trans (by simp [e2]))
  have r1 : R e * R π = R π := v808235.symm.trans (congrArg R e1)
  rw [w694113] at f1
  rw [e1] at f2
  have r : π.rank + (e - π).rank = e.rank := by
    have := v857391 (π := e - π) (by simp [mul_sub, sub_mul, x.i, e1, w694113, ii])
    rw [trace_sub, v857391 ii, v857391 x.i, sub_eq_iff_eq_add'] at this
    exact_mod_cast this.symm
  refine ⟨π, σ, ⟨ii, s1, w905775, p2, w383179, by rw [← r1, ← mul_assoc, x.w403562, neg_mul], by rw [← r1, ← mul_assoc, x.w868977, mul_assoc]⟩, e1, w694113, e2, w033666,
    f1, f2, r ▸ congrArg _ (le_antisymm ?_ (f1 ▸ rank_mul_le_right _ _)), r ▸ congrArg _ (le_antisymm ?_ (f2 ▸ rank_mul_le_left _ _))⟩
  · simpa [mul_sub, e2] using rank_mul_le_right e' (e - π)
  · simpa [sub_mul, w033666] using rank_mul_le_left (e - π) e'

structure w433119 (T : ℕ) (ψ π : Matrix n n ℚ) (K : Matrix n (Fin d) ℚ) (Y : Matrix (Fin d) n ℚ) : Prop where
  w641847 : Y * K = 1
  w983981 : K * Y = π
  w614456 : w806956 T K
  w738747 : w806956 T Y
  g : ∀ i j, |(Kᵀ * ψ * K) i j| ≤ T
  g' : ∀ i j, |(Y * ψ⁻¹ * Yᵀ) i j| ≤ T
variable {K : Matrix n (Fin d) ℚ} {Y : Matrix (Fin d) n ℚ}
theorem w433119.mono (x : w433119 T ψ π K Y) (l : T ≤ T') : w433119 T' ψ π K Y :=
  ⟨x.w641847, x.w983981, x.w614456.mono l, x.w738747.mono l, fun i j => (x.g i j).trans (Nat.cast_le.2 l), fun i j => (x.g' i j).trans (Nat.cast_le.2 l)⟩
theorem w571692 (u : IsUnit ψ) (s : w325014 ψ π π) (w641847 : Y * K = 1) (w983981 : K * Y = π) (w655906 : w806956 T ψ) (w614456 : w806956 T K) (g : ∀ i j, |(Kᵀ * ψ * K) i j| ≤ T)
    (f : d.factorial ≤ T) : w433119 (T ^ (6 * d + 8)) ψ π K Y := by
  have T1 : 1 ≤ T := d.factorial_pos.trans_le f
  have l : T ≤ T * T * T := (Nat.le_mul_self T).trans (Nat.le_mul_of_pos_right _ T1)
  have a : Kᵀ * ψ * K * Y = Kᵀ * ψ := by
    rw [Matrix.mul_assoc, w983981, Matrix.mul_assoc, ← s, ← Matrix.mul_assoc, ← transpose_mul, ← w983981, Matrix.mul_assoc K, w641847, Matrix.mul_one]
  have b : Kᵀ * ψ * K * (Y * ψ⁻¹ * Yᵀ) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, a, mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det ψ).1 u), ← transpose_mul, w641847, transpose_one]
  obtain ⟨c, c'⟩ := ((w614456.w504903.mul w655906).mul w614456).v308409 b (fun i j => (g i j).trans (Nat.cast_le.2 l)) (by simpa using f.trans l)
  have e : (T * T * T) ^ (2 * Fintype.card (Fin d) + 2) * (T * T) = T ^ (6 * d + 8) := by rw [Fintype.card_fin]; ring
  have l' : T ≤ T ^ (6 * d + 8) := Nat.le_self_pow (by omega) T
  refine ⟨w641847, w983981, w614456.mono l', ?_, fun i j => (g i j).trans (Nat.cast_le.2 l'), fun i j => (c' i j).trans (Nat.cast_le.2
    (e ▸ Nat.le_mul_of_pos_right _ (mul_pos T1 T1)))⟩
  have := c.mul (w614456.w504903.mul w655906)
  rwa [← a, ← Matrix.mul_assoc, mul_eq_one_comm.1 b, Matrix.one_mul, e] at this
theorem w433119.w576462 {ψ' π' : Matrix n' n' ℚ} {K' : Matrix n' (Fin d) ℚ} {Y'} (x : w433119 T ψ π K Y) (x' : w433119 T ψ' π' K' Y') :
    (ψ⁻¹ * (K' * Y)ᵀ * ψ' * (K' * Y)).trace ≤ d * (d * (T * T)) := by
  rw [← Matrix.mul_assoc, trace_mul_comm, show Y * (ψ⁻¹ * (K' * Y)ᵀ * ψ' * K') = Y * ψ⁻¹ * Yᵀ * (K'ᵀ * ψ' * K') by
    simp only [transpose_mul, Matrix.mul_assoc]]
  simp only [trace, diag_apply, mul_apply (M := Y * ψ⁻¹ * Yᵀ)]
  refine le_trans (sum_le_card_nsmul _ _ (d * (T * T) : ℚ) fun i _ => le_trans (sum_le_card_nsmul _ _ (T * T : ℚ) fun l _ =>
    (le_abs_self _).trans ?_) (by simp)) (by simp)
  rw [abs_mul]
  exact mul_le_mul (x.g' _ _) (x'.g _ _) (abs_nonneg _) T.cast_nonneg
theorem v413950.v163401 (x : v413950 ψ a Q j B π) {K : Matrix n n' ℚ} {Y : Matrix n' n ℚ} (w641847 : Y * K = 1) (w983981 : K * Y = π) :
    ∃ t : Matrix n' n' ℝ, t * t = -1 ∧ (R K)ᵀ * Q * R K = R (Kᵀ * ψ * K) * t ∧ j * R K = R K * t ∧ R Y * j = t * R Y := by
  obtain ⟨-, -, -, -, a, b, c⟩ := x
  replace w641847 := congrArg R w641847
  simp only [← w983981, v808235, w218859, w667923] at *
  generalize R K = K, R Y = Y at *
  have k : K * Y * K = K := by rw [Matrix.mul_assoc, w641847, Matrix.mul_one]
  have e : j * K = K * (Y * j * K) := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← a, Matrix.mul_assoc j, k]
  refine ⟨Y * j * K, ?_, ?_, e, ?_⟩
  · rw [Matrix.mul_assoc, ← e, Matrix.mul_assoc, ← Matrix.mul_assoc j, ← _root_.sq, ← k, ← Matrix.mul_assoc (j ^ 2), b, Matrix.neg_mul, k,
      Matrix.mul_neg, w641847]
  · rw [Matrix.mul_assoc _ K, ← e, Matrix.mul_assoc, Matrix.mul_assoc, ← k, ← Matrix.mul_assoc Q, c, k, Matrix.mul_assoc, k, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, a, ← Matrix.mul_assoc, ← Matrix.mul_assoc, w641847, Matrix.one_mul]
end w581521.w569026.w023594
