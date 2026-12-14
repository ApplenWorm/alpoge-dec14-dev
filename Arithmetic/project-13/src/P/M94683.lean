module

public import P.M01150
import P.M53674

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961
namespace w339620
open v746865 v747052.Sub Matrix
variable {A : v746865} {y z : A.M.F} {R₀ R₁ e : ℕ}

def v388986 (x : ℚ) (R₀ e j : ℕ) : Matrix (Fin (2 * R₀ + 1)) (Fin e) ℚ := of fun k i =>
  if k.1 = 2 * R₀ - i.1 then i.1.choose j / 2 ^ e * x⁻¹ ^ (i.1 - 2 * R₀) else 0
def v563462 (c x : ℚ) (R₀ e j : ℕ) : ℚ := 2 ^ e * c ^ ((e : ℤ) - 1 - j) * x ^ ((j : ℤ) - R₀)

theorem w045177 {x : ℚ} (hx : 1 ≤ x) (j : ℕ) : w027489 (v388986 x R₀ e j) 1 := fun k i => by
  rw [← Rat.cast_abs, ← Rat.cast_one, Rat.cast_le, v388986, of_apply]
  split_ifs
  · have h₁ : (i.1.choose j : ℚ) ≤ 2 ^ e := by
      exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos i.2.le)
    have hx₀ : 0 ≤ x⁻¹ := inv_nonneg.2 (zero_le_one.trans hx)
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ h₁ (by positivity))).trans
      (pow_le_one₀ hx₀ (inv_le_one_of_one_le₀ hx))
  · simp

theorem w083397 (hy : w904492.w327685 y R₀) (x : ℚ) (j : ℕ) : (v010477 y R₀ e).map (v388986 x R₀ e j) ≤ w258429 y R₀ := by
  refine w866007 fun k i h => ?_
  have hk : k.1 = 2 * R₀ - i.1 := by_contra fun hk => h (ite_eq_right hk)
  rcases le_total i.1 (2 * R₀) with hi | hi
  · refine y.anti (le_of_eq ?_)
    rw [hk, Nat.cast_sub hi]
    push_cast
    ring
  · rw [hk, Nat.sub_eq_zero_of_le hi, Nat.cast_zero, zero_sub, hy.2.1]
    exact le_top

theorem w133260 {a c : ℚ} (ha : a ≠ 0) (hc : c ≠ 0) {q : ℕ} (h : q ≤ e) (j : Fin q) (i : Fin e) :
    v393700 a c q e j i = v563462 c (c / a) R₀ e j * (w872344 (c / a) R₀ * v388986 (c / a) R₀ e j) () i := by
  have hx : c / a ≠ 0 := div_ne_zero hc ha
  rw [v923797 h, mul_apply, Finset.sum_eq_single ⟨2 * R₀ - i.1, by omega⟩
    (fun k _ hk => by rw [v388986, of_apply, ite_eq_right fun e => hk (Fin.ext e), mul_zero]) (by simp),
    v388986, of_apply, ite_eq_left rfl, w872344, v563462]
  rcases lt_or_ge i.1 j.1 with hij | hij
  · simp [Nat.choose_eq_zero_of_lt hij]
  have e₁ : a ^ (i.1 - j.1) = c ^ ((i : ℤ) - j) * (c / a) ^ ((j : ℤ) - i) := by
    rw [← neg_sub (i : ℤ), _root_.zpow_neg, ← _root_.inv_zpow, ← mul_zpow, inv_div, mul_div_cancel₀ _ hc,
      ← Nat.cast_sub hij, zpow_natCast]
  have e₂ : c ^ ((e : ℤ) - 1 - j) = c ^ ((i : ℤ) - j) * c ^ (e - 1 - i.1) := by
    rw [← zpow_natCast, ← zpow_add₀ hc]
    congr 1
    omega
  have e₃ : (c / a) ^ ((j : ℤ) - i) = (c / a) ^ ((j : ℤ) - R₀) * (c / a) ^ (((2 * R₀ - i.1 : ℕ) : ℤ) - R₀) *
      (c / a)⁻¹ ^ (i.1 - 2 * R₀) := by
    rw [inv_pow, ← zpow_natCast, ← _root_.zpow_neg, ← zpow_add₀ hx, ← zpow_add₀ hx]
    congr 1
    omega
  rw [e₁, e₂, e₃]
  field_simp

theorem w779949 {a c : ℕ} (ha : 0 < a) (hc : 0 < c) (j : ℕ) : Real.log (v563462 c (c / a) R₀ e j) =
    e * Real.log 2 + (e - 1 - j) * Real.log c + (j - R₀) * Real.log (c / a) := by
  rw [v563462]
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_zpow, Real.log_zpow]
  push_cast
  rfl

variable (d : v622112 A) {Γ : A.M.Sub (Fin e)}

theorem w209381 {a c : ℕ} (ha : 0 < a) (hac : a ≤ c) (he : 2 * R₁ ≤ e) (hΓ : A.v968609 Γ) (w971534 : A.w152852 y)
    (hy : w904492.w327685 y R₀) (w001209 : A.w152852 z) (le : Γ ≤ v010477 y R₀ e)
    (top : Γ.map (v393700 (a : ℚ) c (2 * R₁) e) ⊔ w904492.w022620 z R₁ = ⊤) {m : ℝ}
    (w495872 : d.w921249 (w258429 y R₀) (w872344 (c / a) R₀) ≤ y.v463997 * Real.log (c / a) + m) : ∃ q : ℚ, 0 < q ∧
    d.w921249 (w550236 Γ (w904492.w022620 z R₁)) (fromCols (v393700 (a : ℚ) c (2 * R₁) e) (q • 1)) -
        w322504.w553964 (w904492.w022620 z R₁) * Real.log q ≤
      ∑ j, w224881 z R₁ j * (e * Real.log 2 + (e - 1 - j) * Real.log c - (R₀ - j - y.v463997) * Real.log (c / a)) -
        d.w731718 z y R₁ R₀ (c / a) + 2 * R₁ * (m + 3 * w894435 (4 * R₀ + 3)) +
        3 * w894435 ((2 * R₀ + 2) * (2 * R₁) + (e + 2 * R₁)) := by
  have hc : 0 < c := ha.trans_le hac
  have hx : (1 : ℚ) ≤ c / a := (one_le_div (by positivity)).2 (by exact_mod_cast hac)
  have pos : ∀ j : Fin (2 * R₁), 0 < v563462 c (c / a) R₀ e j := fun j => by rw [v563462]; positivity
  have w069986 := w028186 hy (x := c / a) (by positivity)
  obtain ⟨q, hq, hn⟩ := w130503 (w872344 (c / a) R₀) pos
  refine ⟨q, hq, ?_⟩
  have mon := w331178 d hΓ (w627020 w971534 R₀) w069986 (U := fun j : Fin (2 * R₁) => z.step (R₁ - j))
    (fun j => w001209.2 _) (q := q) (fun j => (pos j).ne') (fun j => w045177 hx j)
    (fun j => (v146988 _ le).trans (w083397 hy _ j))
    (w133260 (by positivity) (by positivity) he)
    (by rw [w182493, w583701 hq.ne'.isUnit, v747052.Sub.v117787]; exact top)
  have w581994 := Finset.sum_le_sum fun (j : Fin (2 * R₁)) (_ : j ∈ Finset.univ) =>
    w065541 d (w627020 w971534 R₀) w069986 (w001209.2 (R₁ - j)) (pos j) hq (hn j)
  have b : d.w731718 z y R₁ R₀ (c / a) = ∑ j : Fin (2 * R₁), (d.w592511 (w258429 y R₀) (w872344 (c / a) R₀)
      (z.step (R₁ - j)) - (1 - w224881 z R₁ j) * (y.v463997 * Real.log (c / a))) := by
    rw [v622112.w731718, w988747 R₁ fun i => d.w592511 (w258429 y R₀) (w872344 (c / a) R₀) (z.step i) -
      w322504.w553964 (z.step i) * (y.v463997 * Real.log |((c / a : ℚ) : ℝ)|), abs_of_pos (by positivity)]
    simp only [w224881, sub_sub_cancel, Rat.cast_div, Rat.cast_natCast]
  simp only [Fintype.card_fin] at mon w581994
  rw [show 2 * (2 * R₀ + 1) + 1 = 4 * R₀ + 3 by ring] at w581994
  have count : 2 * R₁ * (m + 3 * w894435 (4 * R₀ + 3)) = ∑ _j : Fin (2 * R₁), (m + 3 * w894435 (4 * R₀ + 3)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two]
  rw [w904492.w022620, w904492.w918782, Finset.sum_mul, b, count, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    sub_le_iff_le_add, add_right_comm, ← Finset.sum_add_distrib]
  refine mon.trans (add_le_add (w581994.trans (Finset.sum_le_sum fun j _ => ?_)) le_rfl)
  rw [w779949 ha hc, w224881]
  linarith

end w339620
end w357961
