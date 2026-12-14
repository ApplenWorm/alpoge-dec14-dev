import P.M15701
import P.M81299

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w299695.w061498
open w810138 Finset Matrix Complex Metric
open w810138.w468798 (w541248 w612121 sym w074208)
open scoped ContDiff
variable {g : ℕ}

def w206978 (τ : w300491 g) : Prop := τ.IsSymm ∧ (∀ i j, |(τ i j).re| ≤ 3 / 4) ∧
  ∃ (ν : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ), (∀ i, ν i i = 1) ∧ (∀ i j, j < i → ν i j = 0) ∧
    (∀ i j, i < j → |ν i j| ≤ 3 / 4) ∧ (∀ i, 0 < d i) ∧ (∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 3 * d j) ∧
    (∀ i : Fin g, (i : ℕ) = 0 → 1 / 3 ≤ d i) ∧ τ.map im = νᵀ * diagonal d * ν

variable {ψ : w541248 g → w541248 g} {T : (w632472 g → ℝ) → w541248 g}

theorem w793274 (hs : ∀ p, w193074 (fun _ => 1 / (o153732 g : ℝ) ^ 4) fun v => ψ v p) {v : w541248 g} (w573381 : v ∈ w583508 g) :
    AnalyticAt ℂ ψ v ∧ ‖ψ v‖ ≤ 1 / (o153732 g : ℝ) ^ 4 ∧ ∀ Δ, ‖fderiv ℂ ψ v Δ‖ ≤ 1 / 2 * ‖Δ‖ :=
  ⟨AnalyticAt.pi fun p => (hs p v w573381).1, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => (hs p v w573381).2.1,
    fun Δ => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => by
      rw [show fderiv ℂ ψ v = _ from fderiv_pi fun p => (hs p v w573381).1.differentiableAt]
      exact ((hs p v w573381).2.2 Δ).trans (w854405 w573381 (norm_nonneg _) (norm_le_pi_norm Δ))⟩

theorem w209499 (hs : ∀ p, w193074 (fun _ => 1 / (o153732 g : ℝ) ^ 4) fun v => ψ v p) {t : w632472 g → ℝ} {u v : w541248 g} (hu : u ∈ w583508 g)
    (w573381 : v ∈ w583508 g) (h1 : u + ψ u = v458770 t) (h2 : v + ψ v = v458770 t) : u = v := by
  have w809400 := (w031431 g).2.2.2
  have w314287 : (0 : ℝ) < o153732 g := by linarith
  have e0 : 0 < 1 / (o153732 g : ℝ) ^ 4 := by positivity
  have e1 : 1 / (o153732 g : ℝ) ^ 3 = o153732 g * (1 / (o153732 g : ℝ) ^ 4) := by field_simp
  obtain ⟨τ, hτ⟩ := v308409 (R := w583508 g) (ψ := ψ) (ρ := 1 / (o153732 g : ℝ) ^ 3) (by positivity) fun v w573381 =>
    ⟨(w793274 hs w573381).1, (w793274 hs w573381).2.1.trans (by rw [e1]; nlinarith), (w793274 hs w573381).2.2⟩
  have k := (hτ (v458770 t) fun v w573381 => (w058890 w573381).1).2.2.2
  exact (k u hu h1).symm.trans (k v w573381 h2)

theorem w911277 (hs : ∀ p, w193074 (fun _ => 1 / (o153732 g : ℝ) ^ 4) fun v => ψ v p)
    (w975152 : ∀ t, T t ∈ w583508 g ∧ T t + ψ (T t) = v458770 t) {p : w300491 g} (hp : w206978 p) : ∃ t, sym (T t) = p := by
  obtain ⟨-, w570428, w074350, w809400⟩ := w031431 g
  have w314287 : (0 : ℝ) < o153732 g := by linarith
  have c1 : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have w586492 : (0 : ℝ) ≤ g := g.cast_nonneg
  have cN : 4 * (4 : ℝ) ^ g ≤ o153732 g := by nlinarith
  have e0 : 0 < 1 / (o153732 g : ℝ) ^ 4 := by positivity
  have e2 : (o153732 g : ℝ) ^ 2 * ((o153732 g : ℝ) ^ 2 * (1 / (o153732 g : ℝ) ^ 4)) = 1 := by field_simp
  obtain ⟨s1, s2, ν, d, a1, a2, a3, w560602, w531508, w142267, a7⟩ := hp
  have sp : sym (w074208 p) = p := Matrix.ext fun i j => (le_total i j).elim (fun h => w576719 _ h) fun h =>
    (w437025 _ i j).trans ((w576719 _ h).trans (s1.apply i j))
  have u : w055914 ν := ⟨a1, a2, fun i j => by
    rcases lt_trichotomy i j with h | rfl | h
    exacts [(a3 i j h).trans (by norm_num), by simp [a1], by simp [a2 i j h]]⟩
  have w253539 : ∀ i j, w580876 (w074208 p) i j = w639108 ν d i j := fun i j => by
    rw [w580876, sp, ← w587114, ← a7]; rfl
  have w702372 := w792595 u w560602 fun i j _ => w253539 i j
  obtain ⟨t0, w747348, w583709, w462446⟩ := w765139 (Y := w580876 (w074208 p)) (η := 0) (fun q => (w074208 p q).re)
    (fun q => (s2 _ _).trans_lt (by norm_num)) a1 a3 w560602 w531508 w142267 (fun i => by linarith [w560602 i]) fun i j h => by simp [w702372 i j h]
  have e := w782370 w747348 w462446
  have w909415 : w074208 p ∈ w583508 g := (w058890 (t := t0) (by rw [e]; exact mem_closedBall_self (by positivity))).1
  have w942729 := (w793274 hs w909415).2.1
  have nb : w074208 p + ψ (w074208 p) ∈ closedBall (v458770 t0) (1 / (o153732 g : ℝ) ^ 4) := by
    rw [e, mem_closedBall, dist_self_add_left]; exact w942729
  have dl : ∀ i, 16 * (o153732 g * (1 / (o153732 g : ℝ) ^ 4)) ≤ d i := fun i => by
    have := (w972652 t0).one i
    simp only [w583709, w702372 i i le_rfl, a1, mul_one] at this
    refine le_of_mul_le_mul_left ?_ w314287
    have k : 0 < (o153732 g : ℝ) ^ 2 * (1 / (o153732 g : ℝ) ^ 4) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right cN (w560602 i).le, mul_le_mul_of_nonneg_right (show 4 ≤ (o153732 g : ℝ) ^ 2 by nlinarith) k.le]
  have η := mul_le_mul_of_nonneg_right w570428 e0.le
  obtain ⟨t, c1, -, w915672⟩ := w765139 (Y := w580876 (w074208 p + ψ (w074208 p))) (fun q => ((w074208 p + ψ (w074208 p)) q).re) (fun q => by
      have w456038 := (abs_re_le_norm _).trans ((norm_le_pi_norm _ q).trans w942729)
      have w475049 : 1 / (o153732 g : ℝ) ^ 4 < 1 / 4 := one_div_lt_one_div_of_lt four_pos
        (lt_of_lt_of_le (by linarith) (le_self_pow₀ (by linarith) four_ne_zero))
      rw [Pi.add_apply, add_re]
      exact (abs_add_le _ _).trans_lt (by linarith [show |(w074208 p q).re| ≤ 3 / 4 from s2 _ _])) a1 a3 w560602 w531508 w142267 dl
    fun i j h => (w070292 u dl (by positivity) e0.le (fun i j h => by rw [← w253539, ← w462446 i j h]; exact w283988 nb i j)
      (η.trans (by linarith [mul_pos w314287 e0])) i j h).trans η
  exact ⟨t, (congrArg sym (w209499 hs (w975152 t).1 w909415 (w975152 t).2 (w782370 c1 w915672).symm)).trans sp⟩

theorem w022491 (hs : ∀ p, w193074 (fun _ => 1 / (o153732 g : ℝ) ^ 4) fun v => ψ v p) (w255866 : ContDiff ℝ ω T)
    (w975152 : ∀ t, T t ∈ w583508 g ∧ T t + ψ (T t) = v458770 t) (t : w632472 g → ℝ) : Function.Injective (fderiv ℝ T t) := by
  refine (injective_iff_map_eq_zero _).2 fun ξ h => w790798 (t := t) fun p => ?_
  have d := w255866.differentiable (by simp) t
  have c := w247764 (w793274 hs (w975152 t).1).1.differentiableAt d ξ
  have k := (d.hasFDerivAt.fun_add c.1.hasFDerivAt).hasLineDerivAt ξ
  rw [ContinuousLinearMap.add_apply, c.2, h, map_zero, add_zero, funext fun t => (w975152 t).2] at k
  exact hasDerivAt_pi.1 k p

theorem w973498 {δ : w612121 g → w541248 g → w541248 g} (hs : ∀ p, w193074 (fun _ => 1 / (o153732 g : ℝ) ^ 4) fun v => ψ v p)
    (hd : ∀ k, ∀ v ∈ w583508 g, δ k v + fderiv ℂ ψ v (δ k v) = Pi.single k 1) :
    ∃ T : (w632472 g → ℝ) → w541248 g, ContDiff ℝ ω T ∧ (∀ t, T t ∈ w583508 g ∧ T t + ψ (T t) = v458770 t) ∧
      (∀ p, w206978 p → ∃ t, sym (T t) = p) ∧ (∀ t, Function.Injective (fderiv ℝ T t)) ∧
      (∀ t ξ, fderiv ℝ T t ξ = ∑ k, fderiv ℝ (fun t => v458770 t k) t ξ • δ k (T t)) ∧
      ∀ t ξ Λ, 0 ≤ Λ → (∀ p, |fderiv ℝ (w351761 p) t ξ| ≤ Λ) → (∀ i j, |fderiv ℝ (v885041 i j) t ξ| ≤ Λ) →
        (∀ k : Fin g, |fderiv ℝ (w221971 (k + 1)) t ξ| ≤ Λ) → w851052 (T t) (fderiv ℝ T t ξ) ≤ (o153732 g : ℝ) ^ 7 * Λ :=
  let ⟨T, w255866, w975152, _, w842519, w599387⟩ := v807956 hs hd
  ⟨T, w255866, w975152, fun _ => w911277 hs w975152, w022491 hs w255866 w975152, w842519, w599387⟩

end w299695.w061498
