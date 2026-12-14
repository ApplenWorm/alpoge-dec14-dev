module

public import P.M04396
public import P.M63696
public import P.M08298
public import P.M33401
public import P.M88786
public import P.M63204
public import P.M67785
public import P.M77798
public import P.M53434
public import P.M63919
public import P.M62115

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}

private theorem w126060 {Q₀ q' : σ → ℕ} (d : ∀ α, ZMod (q' α)) :
    Function.Bijective fun a : (∀ α, ZMod (Q₀ α)) => w961946 a d := by
  have e : (fun a : (∀ α, ZMod (Q₀ α)) => w961946 a d) =
      ⇑(Equiv.addRight (fun α => ((d α).val : ZMod (Q₀ α)))) := by
    funext a; rfl
  rw [e]; exact Equiv.bijective _


private theorem w962575 (hT : w841544 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    {q' : σ → ℕ} [∀ α, NeZero (q' α)] (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α)
    (y : w889322 w (∀ α, ZMod (q α))) {Q₀ Q : σ → ℕ} [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q α)]
    (w686030 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α) (hQ : ∀ α, (Q α : ℝ) * sc.T ^ 4 ≤ Q₀ α)
    (w826017 : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q α) (w002768 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (J₀ : ∀ α, w.w514595 sc (Q₀ α) (p α)) (J : ∀ α, w.w514595 sc (Q α) (p α))
    (h₀ : Le w961946 (w889322.v361912 fun α => (J₀ α).tow223076.tow889322) y (δ * √(Fintype.card σ))) :
    Le w961946 (w889322.v361912 fun α => (J α).tow223076.tow889322) (v243971 1 q' y)
      ((δ + v670591 sc 1) * √(Fintype.card σ)) := by
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w944431 : (4 : ℝ) ≤ sc.T ^ 10 :=
    le_trans (le_trans (le_trans (by norm_num : (4 : ℝ) ≤ 10 ^ 1)
      (pow_le_pow_right₀ (by norm_num) (by norm_num : 1 ≤ 5000))) hT.1) (le_self_pow₀ w857782 (by norm_num))
  have w646646 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have w532044 : (0 : ℝ) ≤ (sc.T ^ 10)⁻¹ := by positivity
  have w109085 : (sc.T ^ 10)⁻¹ ≤ 1 / 4 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) w944431
  have w071167 : ∀ α, (q α : ℝ) ≤ (sc.T ^ 10)⁻¹ * Q₀ α := fun α => by
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]; exact w686030 α
  have w910656 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have w480655 : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have w359129 : ∀ α, (0 : ℝ) < Q₀ α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q₀ α))
  have w679150 : ∀ α, Real.log (q α) ≤ sc.T := fun α => by
    have w711714 : (q α : ℝ) ≤ Q₀ α :=
      le_trans (le_mul_of_one_le_right (w480655 α).le (one_le_pow₀ w857782)) (w686030 α)
    exact le_trans (Real.log_le_log (w480655 α) w711714) (le_trans (w002768 α) w910656)
  have h₁ := w949905.w098298 (sc := sc) q' J₀ y h₀ w109085 w532044 w071167 w679150
  have hn := w949905.w303273 hT hσ hQ w002768 J₀ J
  have hMod := w949905.w947750 hT hσ w002768 J₀ (S := ∑ α, Real.log (Q₀ α)) le_rfl
  have hw := w949905.w308131 (Q₀ := Q₀) w857782 hq w826017
  have w551961 : (0 : ℝ) ≤ 2 * Fintype.card σ * (sc.T ^ 4)⁻¹ := by positivity
  have hτ1 : 2 * (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ 1 := by
    have h2 : (2 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 1)
      (pow_le_pow_right₀ (by norm_num) (by norm_num : 1 ≤ 5000))) hT.1
    have h3 : (2 : ℝ) ≤ sc.T ^ 3 := le_trans h2 (le_self_pow₀ w857782 (by norm_num))
    have h4 : 2 * sc.T ≤ sc.T ^ 4 := by
      calc 2 * sc.T ≤ sc.T ^ 3 * sc.T := mul_le_mul_of_nonneg_right h3 w404670.le
        _ = sc.T ^ 4 := by ring
    have w463283 : (Fintype.card σ : ℝ) ≤ sc.T := le_trans hσ w910656
    rw [mul_inv_le_iff₀ (by positivity), one_mul]
    linarith
  have h₂ := v477383.w975252 (act' := fun B (V : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) => w961946 B V.1)
    (fun d => w126060 (Q₀ := Q) d.1) (w949905.w729184 (Q₀ := Q₀) (Q := Q)) 1 hn hMod w551961 hτ1
    (by simpa only using hw) h₁
  have h₃ := w892136 (w643525 := w961946) (fun _ _ => rfl) h₂
  refine w879698 h₃ ?_
  have hS0 : 0 ≤ ∑ α, Real.log (Q₀ α) := Finset.sum_nonneg fun α _ =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Q₀ α)))
  have hS : ∑ α, Real.log (Q₀ α) ≤ sc.T := by
    calc ∑ α, Real.log (Q₀ α) ≤ ∑ _α : σ, sc.T ^ (1 / 1000 : ℝ) := Finset.sum_le_sum fun α _ => w002768 α
      _ = Fintype.card σ * sc.T ^ (1 / 1000 : ℝ) := by simp
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) := mul_le_mul_of_nonneg_right hσ (by positivity)
      _ = sc.T ^ (1 / 1000 + 1 / 1000 : ℝ) := (Real.rpow_add w404670 _ _).symm
      _ ≤ sc.T := by
        calc sc.T ^ (1 / 1000 + 1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
          _ = sc.T := Real.rpow_one _
  have hb := w949905.w319290 hT w646646 hσ w551961 (by rw [mul_assoc]) hS0 hS
  nlinarith [hb]

theorem w584892 (hT : w841544 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)) {q' : σ → ℕ} [∀ α, NeZero (q' α)]
    (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (w908310 : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U)
    (y : w889322 w (∀ α, ZMod (q α)))
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.w514595 sc (Q α) (p α)))
    (h : w974681 sc p y lo U δ) : w974681 sc p (v243971 1 q' y) lo (U - 10 * Real.log sc.T) (δ + v670591 sc 2) := by
  intro Q _ hQq w127002 J
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w180663 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w480655 : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have w332728 : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
  set Q₀ : σ → ℕ := fun α => ⌈max ((q α : ℝ) * sc.T ^ 10) ((Q α : ℝ) * sc.T ^ 4)⌉₊ with w079757
  have w669295 : ∀ α, max ((q α : ℝ) * sc.T ^ 10) ((Q α : ℝ) * sc.T ^ 4) ≤ Q₀ α := fun α => Nat.le_ceil _
  have w359129 : ∀ α, (0 : ℝ) < Q₀ α := fun α =>
    lt_of_lt_of_le (lt_of_lt_of_le (mul_pos (w480655 α) (pow_pos w404670 10)) (le_max_left _ _)) (w669295 α)
  have w774264 : ∀ α, NeZero (Q₀ α) := fun α => ⟨by exact_mod_cast (w359129 α).ne'⟩
  have w511248 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α => le_trans (le_max_left _ _) (w669295 α)
  have w943554 : ∀ α, (Q α : ℝ) * sc.T ^ 4 ≤ Q₀ α := fun α => le_trans (le_max_right _ _) (w669295 α)
  have w485854 : ∀ k : ℕ, sc.T ^ k = Real.exp (k * Real.log sc.T) := fun k => by
    rw [Real.exp_nat_mul, Real.exp_log w404670]
  have w977650 : ∀ α, Real.log (Q₀ α) ≤ U := fun α => by
    have hlq : 0 ≤ Real.log (q α) :=
      Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q α)))
    have e1 : (q α : ℝ) ≤ Real.exp (U - 30 * Real.log sc.T) :=
      (Real.log_le_iff_le_exp (w480655 α)).mp (by linarith [w908310 α])
    have e2 : (Q α : ℝ) ≤ Real.exp (U - 10 * Real.log sc.T) :=
      (Real.log_le_iff_le_exp (w332728 α)).mp (by linarith [(w127002 α).2])
    have hm1 : (q α : ℝ) * sc.T ^ 10 ≤ Real.exp (U - 6 * Real.log sc.T) := by
      rw [w485854 10]
      calc (q α : ℝ) * Real.exp ((10 : ℕ) * Real.log sc.T)
          ≤ Real.exp (U - 30 * Real.log sc.T) * Real.exp ((10 : ℕ) * Real.log sc.T) :=
            mul_le_mul_of_nonneg_right e1 (Real.exp_pos _).le
        _ = Real.exp (U - 20 * Real.log sc.T) := by rw [← Real.exp_add]; congr 1; push_cast; ring
        _ ≤ Real.exp (U - 6 * Real.log sc.T) := Real.exp_le_exp.mpr (by linarith)
    have w304552 : (Q α : ℝ) * sc.T ^ 4 ≤ Real.exp (U - 6 * Real.log sc.T) := by
      rw [w485854 4]
      calc (Q α : ℝ) * Real.exp ((4 : ℕ) * Real.log sc.T)
          ≤ Real.exp (U - 10 * Real.log sc.T) * Real.exp ((4 : ℕ) * Real.log sc.T) :=
            mul_le_mul_of_nonneg_right e2 (Real.exp_pos _).le
        _ = Real.exp (U - 6 * Real.log sc.T) := by rw [← Real.exp_add]; congr 1; push_cast; ring
    have w400209 : 1 ≤ Real.exp (U - 6 * Real.log sc.T) := Real.one_le_exp (by linarith [w908310 α])
    have w944431 : (2 : ℝ) ≤ sc.T ^ 6 :=
      le_trans (le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 1)
        (pow_le_pow_right₀ (by norm_num) (by norm_num : 1 ≤ 5000))) hT.1) (le_self_pow₀ w857782 (by norm_num))
    have w041411 : Real.exp U = Real.exp (U - 6 * Real.log sc.T) * sc.T ^ 6 := by
      rw [w485854 6, ← Real.exp_add]; congr 1; push_cast; ring
    have hlt : (Q₀ α : ℝ) < max ((q α : ℝ) * sc.T ^ 10) ((Q α : ℝ) * sc.T ^ 4) + 1 :=
      Nat.ceil_lt_add_one (le_trans (mul_pos (w480655 α) (pow_pos w404670 10)).le (le_max_left _ _))
    have hmax := max_le hm1 w304552
    refine (Real.log_le_iff_le_exp (w359129 α)).mpr ?_
    rw [w041411]
    nlinarith
  have w771675 : ∀ α, lo ≤ Real.log (Q₀ α) := fun α => by
    refine le_trans (w127002 α).1 (Real.log_le_log (w332728 α) ?_)
    refine le_trans ?_ (w943554 α)
    exact le_mul_of_one_le_right (w332728 α).le (one_le_pow₀ w857782)
  have w615373 := hex Q₀ w511248 (fun α => ⟨w771675 α, by linarith [w977650 α]⟩)
  let J₀ : ∀ α, w.w514595 sc (Q₀ α) (p α) := fun α => (w615373 α).some
  have h₀ := h Q₀ w511248 (fun α => ⟨w771675 α, w977650 α⟩) J₀
  have w002768 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [w977650 α]
  have w826017 : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q α := fun α => by
    have w492324 : (0 : ℝ) ≤ q' α := Nat.cast_nonneg _
    calc (q' α : ℝ) * sc.T ^ 4 ≤ (q' α : ℝ) * sc.T ^ 10 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 (by norm_num)) w492324
      _ ≤ Q α := hQq α
  have he : v670591 sc 1 ≤ v670591 sc 2 := by
    unfold v670591; exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  exact w879698 (w962575 hT hσ hq y w511248 w943554 w826017 w002768 J₀ J h₀)
    (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

end w920300.w648824
