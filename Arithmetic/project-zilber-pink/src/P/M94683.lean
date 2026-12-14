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

theorem w045177 {x : ℚ} (hx : 1 ≤ x) (j : ℕ) : w027489 (v388986 x R₀ e j) 1 := by
  intro k i
  simp only [v388986, of_apply]
  split_ifs
  · have h : |(i.1.choose j / 2 ^ e * x⁻¹ ^ (i.1 - 2 * R₀) : ℚ)| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_one₀ ((div_le_one (by positivity)).2 <| by
        exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos i.2.le))
        (by positivity)
        (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hx))
    exact_mod_cast h
  · simp
theorem w083397 (hy : w904492.w327685 y R₀) (x : ℚ) (j : ℕ) :
    (v010477 y R₀ e).map (v388986 x R₀ e j) ≤ w258429 y R₀ := by
  refine w866007 fun k i hk => ?_
  have hk' : k.1 = 2 * R₀ - i.1 := by
    by_contra h
    exact hk (by simp [v388986, h])
  rcases le_or_gt i.1 (2 * R₀) with h | h
  · refine le_of_eq (congrArg _ ?_)
    rw [hk', Nat.cast_sub h]
    push_cast
    ring
  · rw [show ((k.1 : ℕ) : ℝ) - R₀ = -R₀ by rw [hk', Nat.sub_eq_zero_of_le h.le]; simp, hy.2.1]
    exact le_top
theorem w133260 {a c : ℚ} (ha : a ≠ 0) (hc : c ≠ 0) {q : ℕ} (h : q ≤ e) (j : Fin q) (i : Fin e) :
    v393700 a c q e j i =
      v563462 c (c / a) R₀ e j * (w872344 (c / a) R₀ * v388986 (c / a) R₀ e j) () i := by
  have hx : (c / a : ℚ) ≠ 0 := div_ne_zero hc ha
  rw [v923797 h, Matrix.mul_apply,
    Finset.sum_eq_single ⟨2 * R₀ - i.1, by omega⟩ (fun k _ hk => by
      simp only [v388986, of_apply]
      rw [if_neg fun h' => hk (Fin.ext h'), mul_zero]) (by simp)]
  simp only [w872344, v388986, of_apply, if_true]
  rcases lt_or_ge i.1 j with hij | hij
  · rw [Nat.choose_eq_zero_of_lt hij]
    simp
  rw [mul_left_comm ((c / a) ^ (_ : ℤ)), inv_pow, ← zpow_natCast (c / a) (i.1 - 2 * R₀),
    ← _root_.zpow_neg, ← zpow_add₀ hx, v563462, mul_mul_mul_comm, ← zpow_add₀ hx,
    show (e : ℤ) - 1 - j = ((e - 1 - i.1 + (i.1 - j) : ℕ) : ℤ) by omega,
    show ((j : ℕ) : ℤ) - R₀ + (((2 * R₀ - i.1 : ℕ) : ℤ) - R₀ + -((i.1 - 2 * R₀ : ℕ) : ℤ)) =
      -((i.1 - j : ℕ) : ℤ) by omega, _root_.zpow_neg, zpow_natCast, zpow_natCast, div_pow]
  field_simp
  ring
theorem w779949 {a c : ℕ} (ha : 0 < a) (hc : 0 < c) (j : ℕ) : Real.log (v563462 c (c / a) R₀ e j) =
    e * Real.log 2 + (e - 1 - j) * Real.log c + (j - R₀) * Real.log (c / a) := by
  rw [v563462]
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_zpow, Real.log_zpow]
  push_cast
  ring
variable (d : v622112 A) {Γ : A.M.Sub (Fin e)}

theorem w209381 {a c : ℕ} (ha : 0 < a) (hac : a ≤ c) (he : 2 * R₁ ≤ e) (hΓ : A.v968609 Γ)
    (w971534 : A.w152852 y) (hy : w904492.w327685 y R₀) (w001209 : A.w152852 z) (le : Γ ≤ v010477 y R₀ e)
    (top : Γ.map (v393700 (a : ℚ) c (2 * R₁) e) ⊔ w904492.w022620 z R₁ = ⊤) {m : ℝ}
    (w495872 : d.w921249 (w258429 y R₀) (w872344 (c / a) R₀) ≤ y.v463997 * Real.log (c / a) + m) :
    ∃ q : ℚ, 0 < q ∧
    d.w921249 (w550236 Γ (w904492.w022620 z R₁)) (fromCols (v393700 (a : ℚ) c (2 * R₁) e) (q • 1)) -
        w322504.w553964 (w904492.w022620 z R₁) * Real.log q ≤
      ∑ j, w224881 z R₁ j *
          (e * Real.log 2 + (e - 1 - j) * Real.log c - (R₀ - j - y.v463997) * Real.log (c / a)) -
        d.w731718 z y R₁ R₀ (c / a) + 2 * R₁ * (m + 3 * w894435 (4 * R₀ + 3)) +
        3 * w894435 ((2 * R₀ + 2) * (2 * R₁) + (e + 2 * R₁)) := by
  have hc : 0 < c := ha.trans_le hac
  have hx1 : (1 : ℚ) ≤ c / a := (one_le_div (by positivity)).2 (by exact_mod_cast hac)
  have w890153 (j : Fin (2 * R₁)) : 0 < v563462 c (c / a) R₀ e j := by
    unfold v563462
    positivity
  obtain ⟨q, hq, hn⟩ := w130503 (w872344 (c / a) R₀) w890153
  refine ⟨q, hq, ?_⟩
  have w209012 := w627020 w971534 R₀
  have ht := w028186 hy (zero_lt_one.trans_le hx1).ne'
  have hU (j : Fin (2 * R₁)) : A.v968609 (z.step (R₁ - j)) := w001209.2 _
  have w581994 := w331178 d hΓ w209012 ht hU (q := q) (ne_of_gt <| w890153 ·) (w045177 hx1 ·)
    (fun _ => (v146988 _ le).trans (w083397 hy _ _))
    (w133260 (by positivity) (by positivity) he)
    (by rw [w182493, w583701 hq.ne'.isUnit, v747052.Sub.v117787]; exact top)
  simp only [Fintype.card_fin] at w581994
  rw [show 2 * R₀ + 1 + 1 = 2 * R₀ + 2 by omega] at w581994
  rw [v622112.w731718]
  set S₀ := w258429 y R₀
  set t := w872344 (c / a) R₀
  have w443008 : ∀ j : Fin (2 * R₁),
      d.w921249 (w550236 S₀ (z.step (R₁ - j))) (fromCols (v563462 c (c / a) R₀ e j • t) (q • 1)) ≤
      w224881 z R₁ j *
          (e * Real.log 2 + (e - 1 - j) * Real.log c - (R₀ - j - y.v463997) * Real.log (c / a)) -
        (d.w592511 S₀ t (z.step (R₁ - j)) - w322504.w553964 (z.step (R₁ - j)) * (y.v463997 * Real.log (c / a))) +
        w322504.w553964 (z.step (R₁ - j)) * Real.log q + (m + 3 * w894435 (4 * R₀ + 3)) := fun j => by
    have h := w065541 d w209012 ht (hU j) (w890153 j) hq (hn j)
    rw [Fintype.card_fin, show 2 * (2 * R₀ + 1) + 1 = 4 * R₀ + 3 by ring, w779949 ha hc] at h
    rw [w224881]
    linear_combination h + w495872
  have key := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => w443008 j
  rw [w988747 R₁ fun s : ℝ =>
    d.w592511 S₀ t (z.step s) - w322504.w553964 (z.step s) * (y.v463997 * Real.log |((c / a : ℚ) : ℝ)|)]
  simp only [w904492.w022620, w904492.w918782, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul] at key ⊢
  push_cast [abs_of_nonneg (by positivity : (0 : ℝ) ≤ c / a)] at key ⊢
  linarith
end w339620
end w357961
