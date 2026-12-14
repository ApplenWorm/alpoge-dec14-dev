import P.M94776

noncomputable section
namespace w439130.w906888.w042895.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w906888 w439130.w906888.w042895
open w439130.w000119 (w701306 w336478 w911179)

namespace w409051

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

private abbrev w553746 (r m : ℕ) (y : w667447 r) : v973332 (w049505 r m) := ⟨(y, 0), Nat.succ_pos m⟩

omit [Fact p.Prime] in
private theorem w736138 (y : w667447 r) (N : ℕ) :
    w199037 p (w049505 r m) K (X y ^ N) = monomial (Finsupp.single (w553746 r m y) (p ^ m * N)) 1 := by
  rw [map_pow, ← X_pow_eq_monomial]
  simp [w199037, w317477, w049505, w553746, ← pow_mul]

private theorem w221478 (y : w667447 r) (N : ℕ) (ω : w667447 r → ℝ) :
    v957260 p ω (Finsupp.single (w553746 r m y) (p ^ m * N)) = N * ω y := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [v957260, Finsupp.weight_single, nsmul_eq_mul]
  simp only [w269440, w049505]
  push_cast
  field_simp
  ring

private theorem w511972 (y : w667447 r) (N : ℕ) {ω : w667447 r → ℝ} {γ : ℝ} (h : N * ω y ≤ γ) :
    w199037 p (w049505 r m) K (X y ^ N) ∈ w271546 p (w049505 r m) K ω γ := by
  rw [w736138]
  refine w606670.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), w221478]
  exact h

private theorem w723373 {q s l m κ r : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    w701306 q s l m + κ ≤ w336478 1 q r s l m κ := by
  unfold w336478
  have w807921 : 0 < r ^ 4 := by positivity
  have hst : w701306 q s l m + κ ≤ w439130.w000119.w318563 1 q s l m κ (1 + 1) := by
    simp only [w439130.w000119.w318563, w439130.w000119.w649541]
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hc : 0 < 100 * 1 * q * r ^ 4 := Nat.mul_pos (Nat.mul_pos (by norm_num) hq) w807921
  exact le_trans (by omega) (Nat.le_mul_of_pos_left _ hc)

end w409051

open w409051 in
theorem w157567 : w409051 := by
  intro q s l m κ r hq hr p _ K _ δ hδ τ hτ
  have hN : w701306 q s l m + δ ≤ w701306 q s l m + κ := by omega
  have hS := w723373 (s := s) (l := l) (m := m) (κ := κ) hq hr
  refine ⟨w511972 _ _ ?_, w511972 _ _ ?_⟩
  · simp only [Pi.one_apply, mul_one]
    exact_mod_cast hN.trans hS
  · have hw : τ w667447.w136368 ≤ w439130.w000119.w191924 q r (τ ∘ w599952 r) := le_max_left _ _
    have h0 : 0 ≤ τ w667447.w136368 := hτ _
    have hN' : ((w701306 q s l m + δ : ℕ) : ℝ) ≤ (w701306 q s l m : ℝ) + κ := by exact_mod_cast hN
    simp only [w911179, Nat.cast_one, one_mul, sub_self, zero_mul, add_zero]
    exact (mul_le_mul_of_nonneg_right hN' h0).trans (mul_le_mul_of_nonneg_left hw (by positivity))

end w439130.w906888.w042895.w851393
