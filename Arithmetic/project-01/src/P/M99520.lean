module
public import P.M37473
import P.M73340
import P.M88122
public import P.M06503
public import P.M97765
public import P.M98400

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.Lift
variable [w439130.v113175.v080436]
open w903466
section Data
variable {K : Type} [Field K] {M : w322504.{0} K}
variable {hc : Function.Injective fun i => ((w074350 i : ℤ) : K)} {z : Fin 3 → M.F} {ρ : ℕ} {h : ∀ v, w904492.w327685 (z v) ρ}
end Data
variable {A : v746865} {d : v622112 A} {C : ℝ} {C₀ : ℕ}
section Exact
variable {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, w904492.w327685 (z v) ρ) (fin : ∀ v, A.w152852 (z v))
end Exact
theorem _root_.w439130.v113175.w819090 (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in w439130.v113175.v620471, ∀ p : w353565 C₀ s.J, 7 ≤ p.1.1 := by
  filter_upwards [w439130.v113175.w163605 7 (w439130.v113175.w056155 (by norm_num))] with s w513829 p
  exact_mod_cast (w513829.trans (le_self_pow₀ (by linarith) (by omega))).trans p.2.1
theorem _root_.w439130.v113175.w410713 (hA : w339979 d C) (h₀ : 10 ≤ C₀) (c : ℕ)
    [w439130.v113175.w488775 (C : ℝ)] (w297025 : 3 * c + 8 ≤ w439130.v113175.v080436.be) : ∃ C' : ℕ, C' = 3 * c + 4 ∧ (∀ᶠ s : Sc in w439130.v113175.v620471, ∀ (y : Fin 3 → A.M.F) (R D : ℝ),
    (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ w, IsRat d w (3 * R + 15) (3 * D + s.lam ^ C') ∧ w225675 w ≤ ∑ v, w225675 (y v) + 6 ∧
      w953472 (s.w109547 c) fun p : w353565 C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.w420401 p.1 w) (w512847 (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (w074350 v : ℤ)) yb 6) ≤
          ∑ v, dist (A.w420401 p.1 (y v)) (yb v) + 13) := by
  refine ⟨3 * (c + 1) + 1, by omega, ?_⟩
  filter_upwards [w439130.v113175.w396236 hA h₀ (c + 2) (w439130.v113175.v836415 (by intro _ _; omega)),
    w439130.v113175.w819090 h₀,
    w439130.v113175.w194841 18 (w439130.v113175.w056155 (by norm_num)),
    w439130.v113175.w194841 (6 + 6 * C) (w439130.v113175.w213636 C),
    w439130.v113175.w163605 3 (w439130.v113175.w056155 (by norm_num)),
    w439130.v113175.w705811]
    with s fib w023496 hl w448414 w513829 ⟨_, _, _, anti⟩ y R D hy hR hD
  clear w297025
  have w669257 : 0 ≤ R := (w603083 _).trans ((hy 0).range.w847700 A.mass).1
  have h1 : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  set ρ := ⌈R⌉₊ + 2 with hρ
  have w964825 : (ρ : ℝ) ≤ R + 3 := by
    rw [hρ]
    push_cast
    linarith [Nat.ceil_lt_add_one w669257]
  choose z fin w484530 ht w305471 mean using fun v => (hy v).v189190 hA (R' := ρ) one_pos (by
    rw [hρ]
    push_cast
    linarith [Nat.le_ceil R])
  have int : ∀ v, w904492.w327685 (z v) ρ := fun v => w438137.1 (w484530 v)
  obtain ⟨range, w263706, w463197⟩ := w978658 int fin
  have w492462 := w724315 int fin
  have w008486 : ((3 * ρ : ℕ) : ℝ) ≤ s.lam ^ (c + 1) := by
    push_cast
    rw [pow_succ]
    nlinarith
  have up : 18 * s.lam ^ (c + 1) ≤ s.lam ^ (c + 2) := by
    rw [pow_succ _ (c + 1), mul_comm]
    gcongr
  have w830506 : ∑ v, d.D (z v) ≤ 3 * D := by
    rw [Fin.sum_univ_three]
    linarith [ht 0, ht 1, ht 2]
  have w021880 := w840692 hA int fin (one_le_pow₀ (by linarith)) w008486
  set E := w524787 z ρ int fin
  have w850081 : |(E.v892529 (v385319 (6, 1))).v463997| ≤ 6 := by
    rw [w263706]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Fin.sum_univ_three]
    linarith [mean 0, mean 1, mean 2]
  have rat := IsRat.w219048 hA (v746865.w893040 E.tov999155 fin (v385319 (6, 1))) range
  refine ⟨_, rat.mono (by push_cast; linarith) (w021880.trans (add_le_add w830506 ?_)), ?_, ?_⟩
  · rw [← pow_mul, mul_comm (c + 1), pow_succ, mul_comm]
    gcongr
  · refine (w560912.w257955 (L := A.M.Sub Unit) A.mass _).trans (w463197.trans ?_)
    have : ∀ v, w225675 (z v) ≤ w225675 (y v) + 2 := fun v => by
      linarith [dist_triangle (z v) (y v) 0, w305471 v, show w225675 (z v) = dist (z v) 0 from rfl,
        show w225675 (y v) = dist (y v) 0 from rfl]
    simp only [Fin.sum_univ_three]
    linarith [this 0, this 1, this 2]
  · have w300822 : 0 ≤ s.lam ^ (c + 1) := by positivity
    have log : Real.log (2 * E.H * E.w492462) ≤ s.lam ^ (c + 2) := by
      refine (Real.log_le_self (by positivity)).trans ?_
      rw [w492462, show E.H = 3 from rfl]
      push_cast at w008486 ⊢
      linarith
    have htJ : ∑ v, d.D (E.z v) ≤ s.J ^ 4 := w830506.trans (by nlinarith [pow_le_pow_left₀ (by norm_num) w513829 3])
    refine (fib E (by rw [w492462]; linarith) log htJ).mono (anti (by omega)) fun p hp yb => ?_
    obtain ⟨E', red, w566051, e⟩ := w921144 p.1 (w023496 p) int fin
    have h₁ : dist (A.w420401 p.1 (E.v892529 (v385319 (6, 1))).w219048) (A.w420401 p.1 (E.v892529 (v385319 (6, 1)))) ≤ 6 :=
      (w586893 _ _ _).trans ((w979750 (L := A.M.Sub Unit) A.mass _).trans_le w850081)
    have h₂ := (hp E' red (6, 1) w566051).trans (anti (Nat.zero_le _))
    have h₃ := w511303 p.1 (w085346 (w023496 p)) (fun v => A.w420401 p.1 (z v)) yb 6
    have h₄ : ∀ v, dist (A.w420401 p.1 (z v)) (yb v) ≤ 2 + dist (A.w420401 p.1 (y v)) (yb v) := fun v =>
      (dist_triangle _ (A.w420401 p.1 (y v)) _).trans (by linarith [w586893 p.1 (z v) (y v), w305471 v])
    rw [e, Sc.w109547, pow_zero] at h₂
    refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three h₁ h₂ h₃).trans ?_)
    simp only [Fin.sum_univ_three]
    linarith [h₄ 0, h₄ 1, h₄ 2]
end w357961.w080701.Lift
