import P.M93939
import P.M07785
import P.M54562
import P.M07097
import P.M88122

open scoped NNReal BigOperators

noncomputable section

namespace w403962.w466854

open w357961 w357961.w075803 w903466 w403962.w982958

private theorem w163670 (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) :
    v296260 n κ a = κ * ∑ l ∈ Finset.range n, (w499190 a l : ℝ) := by
  simp only [w075803.v296260, w075803.w499190, NNReal.coe_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have : (Finset.range n).filter (· ≤ (j : ℕ)) = Finset.range ((j : ℕ) + 1) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_range]; omega
  simp only [apply_ite NNReal.toReal, NNReal.coe_zero, mul_ite, mul_zero, ← Finset.sum_filter,
    this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; ring

def w836174 : Prop :=
  ∀ (n : ℕ) (κ : ℝ) (a a' : Fin n → ℝ≥0), 0 ≤ κ → w004246 a a' →
    0 ≤ v296260 n κ a - v296260 n κ a' ∧ v296260 n κ a - v296260 n κ a' ≤ n * κ

theorem w892518 : w836174 := by
  intro n κ a a' hκ hi
  simp only [w163670]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  refine ⟨mul_nonneg hκ (Finset.sum_nonneg fun l _ ↦ sub_nonneg.2 (mod_cast (hi l).1)), ?_⟩
  calc κ * ∑ l ∈ Finset.range n, ((w499190 a l : ℝ) - w499190 a' l)
      ≤ κ * ∑ _l ∈ Finset.range n, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦
          sub_le_iff_le_add'.2 (mod_cast (hi l).2.1)) hκ
    _ = n * κ := by simp [mul_comm]

def w745988 : Prop :=
  ∀ {A : v746865} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → w226370} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : w954849 Z α γ y ρ k N H π') {d : v622112 A} {n : ℕ}
        (S : w361980 d n) (s : ℤ × ℤ),
    A.w152852 y → F.v732368 s → A.w152852 (F.v368323 s) ∧ w904492.w327685 (F.v368323 s) (k * ρ) ∧
        (F.v368323 s).v463997 = k * y.v463997 ∧
      d.D (F.v368323 s) ≤ F.w247197 S + (k * ρ : ℝ) ^ 2 * ht s

theorem w080960 : w745988 := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s hy hs
  have hoff := w047624 F s hs
  have hR : F.w220366.w492462 = k * ρ := by simp [w904492.v999155.w492462, F.w282092]
  have hz : ∀ v, F.w220366.z v = A.v481252 (F.translation v) y := F.w529160
  refine ⟨v746865.w893040 F.w220366.tov999155 F.w220366.fin (v385319 s), hR ▸ w668174.w093978 F.w220366 hoff,
    ?_, ?_⟩
  · simp [w954849.v368323, w668174.w818702 F.w220366 hoff, hz, w058570.w882102]
  · have h := S.w872210.w688688 F.w220366 s hs.1 hoff
    simp only [hz, d.w316874 _ hy, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hR, F.w634693] at h
    simp only [w954849.v368323, w954849.w247197]
    push_cast at h ⊢
    linarith

private theorem w180741 {A : v746865} {σ : Type} [DecidableEq σ] {Z : σ → w226370} {α γ :
    σ}
    {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ} (F : w954849 Z α γ y ρ k N H π')
    (s : ℤ × ℤ) (hs : F.w220366.w932892 (v385319 s)) :
    w225675 (F.v368323 s).w219048 ^ 2 =
      2 * ∑ e ∈ Finset.range (2 * F.w220366.w492462), w322504.w553964 (F.w220366.w915440 (e + 1)) -
        (2 * F.w220366.w492462 + 1) * ∑ v, (F.w220366.z v).v463997 - F.w220366.w492462 * (F.w220366.w492462 + 1) * A.M.v296260 -
        (∑ v, (F.w220366.z v).v463997) ^ 2 := by
  have hlg := w904492.v999155.w584842 F.w220366.tov999155 hs.1
  have w850081 := w904492.v999155.w818702 F.w220366.tov999155 hs.1
  rw [w904492.v999155.w775319 F.w220366.tov999155 hs] at hlg w850081
  have hm : v296260 (A.M.Sub Unit) = 1 := A.mass
  rw [w560912.w643623 hm, w954849.v368323, w850081]
  linarith

def w271883 : Prop :=
  ∀ {A : v746865} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → w226370} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : w954849 Z α γ y ρ k N H π') (s s' : ℤ × ℤ), F.v732368 s →
        F.v732368 s' → w225675 (F.v368323 s).w219048 = w225675 (F.v368323 s').w219048

theorem w966729 : w271883 := by
  intro A σ _ _ Z α γ y ρ k H N π' F s s' hs hs'
  have h₀ : 0 ≤ w225675 (F.v368323 s).w219048 := dist_nonneg
  have h₀' : 0 ≤ w225675 (F.v368323 s').w219048 := dist_nonneg
  rw [← pow_left_inj₀ h₀ h₀' two_ne_zero, w180741 F s (w047624 F s hs),
    w180741 F s' (w047624 F s' hs')]

end w403962.w466854
