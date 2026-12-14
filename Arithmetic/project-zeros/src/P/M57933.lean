module
public import P.M85494
public import P.M38826
public import P.M48199

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w990366.w512535

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.v477383

variable {w : w883580.w178017} {sc : w816080}

theorem w214453 (n : ℕ) (c : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) :
    w081091 n (c • a) (c • a) = (c : ℝ) ^ 2 * w081091 n a a := by
  unfold w081091
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem w763497 (w890153 : w648824.w841544 sc) : w648824.v670591 sc 5 < 1 := by
  unfold w648824.v670591
  have w754179 : (1 : ℝ) < 10 ^ 5000 := one_lt_pow₀ (by norm_num) (by norm_num)
  have hT : 1 < sc.T := lt_of_lt_of_le w754179 w890153.1
  exact Real.rpow_lt_one_of_one_lt_of_neg hT (by norm_num)

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {m : ℕ} {Q Q' : ℕ} [NeZero Q] [NeZero Q']

theorem w456239 (w890153 : w648824.w841544 sc) (v : v617641) (w573381 : ∀ u : ℤ, v = some u → |u| ≤ 2) (ρ₀ : ℝ≥0)
    (hρ : (m : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (m + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.w514595 sc Q (g α)) (hQ : 3 ^ m * (m + 1) * (Q' : ℝ) * sc.T ^ 10 ≤ Q)
    (hQ' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q') (w463900 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : w131897 → ∀ _ : Φ × Fin (m + 1), ZMod Q') (hX : w369767 X) :
    Real.sqrt (∑ α, ((((m - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀ : ℝ≥0) : ℝ) ^ 2 * w081091 sc.n (g α) (g α)) -
        w648824.v670591 sc 5 ≤
      w225675 ((v173046.v493246 (fun _ => Q') v ρ₀ (v173046.w782227 (Q := fun _ => Q) ρ₀ J)).Y X) := by
  have w800729 := v173046.w671825 (Q := fun _ => Q) (Q' := fun _ => Q') w890153 v w573381 ρ₀ hρ J
    (fun α => (J α).w321324) (fun α => (J α).le_one) (fun _ _ => hQ) (fun _ => hQ') (fun _ => w463900) hnm
  obtain ⟨P, w572634, hP⟩ := v052466.w953472.exists sc.ω (w800729 X hX) (w763497 w890153)
  have h7 : 7 ≤ (P : ℕ) := sc.ω.w899016 P w572634
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hlo : sc.lo ≤ (P : ℝ) := (sc.w694196 P w572634).1
  have w768970 : (P : ℝ) ≤ sc.Y := (sc.w694196 P w572634).2
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have hτ1 : sc.τ ≤ 1 := by
    have h1 := sc.w840497
    have he : sc.e / sc.T ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith [sc.w174030, (div_le_one (by linarith : (0 : ℝ) < sc.T)).2 (by linarith : (1 : ℝ) ≤ sc.T)]
    have he0 : 0 ≤ sc.e / sc.T := div_nonneg sc.w126749.le (by linarith)
    exact h1.trans (pow_le_one₀ he0 he)
  have w773064 : ((P : ℕ) ^ sc.n : ℝ) ≤ sc.Y ^ sc.n :=
    pow_le_pow_left₀ (by positivity) w768970 _
  have w970897 : (0 : ℝ) < Q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q')
  have w252846 : ((P : ℕ) ^ sc.n : ℝ) * sc.T ≤ sc.τ * Q' := by
    have : 0 ≤ sc.Y ^ sc.n * sc.T := by
      have : 0 ≤ sc.Y := le_trans (by positivity) w768970
      positivity
    nlinarith [mul_le_mul_of_nonneg_right w773064 (by linarith : (0 : ℝ) ≤ sc.T)]
  have w125084 : (P : ℕ) ^ sc.n ≤ Q' := by
    have h : ((P : ℕ) ^ sc.n : ℝ) ≤ Q' := by
      have w979665 : sc.τ * Q' ≤ Q' := by nlinarith
      have hP0 : (0 : ℝ) ≤ (P : ℕ) ^ sc.n := by positivity
      nlinarith
    exact_mod_cast h
  have : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨E, w904687, w455779⟩ := w177933 (q := fun _ : Φ × Fin (m + 1) => Q') (X := fun α o => X o α)
    hX (m := (P : ℕ) ^ sc.n) (fun _ => w125084)
  have w500537 : ∀ α, v780494 (fun o => E α o ≠ w398963 _ (fun o' => ((X o' α).val : ℤ)) o) ≤ sc.τ / sc.T := by
    intro α
    refine (w455779 α).trans ?_
    rw [div_le_div_iff₀ w970897 (by linarith)]
    exact_mod_cast w252846
  have hd := hP (fun o α => E α o) w904687 w500537
  have hnt := w808271 (w := w) P h7 sc.n (v173046.w040076 ρ₀ g) (fun φ i => ?_) (fun o α => E α o) w904687 v
  rotate_left
  · exact w883580.w467794.w540474 (J (φ, i)).w321324 _
  rw [← w357961.v746865.w466093 P]
  have w156420 : ∑ φ, w183652 (P : ℕ) sc.n (v173046.w040076 ρ₀ g φ) (v173046.w040076 ρ₀ g φ) =
      ∑ α, ((((m - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀ : ℝ≥0) : ℝ) ^ 2 * w081091 sc.n (g α) (g α) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun φ _ => ?_
    unfold w183652 v173046.w040076
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : ∀ j μ, ((((m - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀) • g (φ, i)) j μ ≠ 0 → 1 < μ ∧ μ < sc.lo := by
      intro j μ h
      refine (J (φ, i)).supp j μ ?_
      intro h0
      apply h
      simp [h0]
    rw [w577445 w.w012600 hlo hs hs, w214453]
  rw [w156420] at hnt
  have hsq : Real.sqrt (∑ α, ((((m - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀ : ℝ≥0) : ℝ) ^ 2 * w081091 sc.n (g α) (g α)) =
      w225675 ((w.core P).v133105 (v173046.w720366 (w := w) P sc.n (v173046.w040076 ρ₀ g) (fun o α => E α o) v)) := by
    rw [← hnt, Real.sqrt_sq (w603083 _)]
  rw [hsq]
  have w631905 := dist_triangle ((w.core P).v133105 (v173046.w720366 (w := w) P sc.n (v173046.w040076 ρ₀ g) (fun o α => E α o) v))
    (w.A.w420401 P ((v173046.v493246 (fun _ => Q') v ρ₀ (v173046.w782227 (Q := fun _ => Q) ρ₀ J)).Y X)) 0
  rw [dist_comm] at hd
  unfold w225675
  linarith

end w920300.v468098.w990366.w512535
