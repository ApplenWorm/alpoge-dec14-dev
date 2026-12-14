module
public import P.M14627
public import Q.M15210

@[expose] public section

noncomputable section
namespace w439130.w966260.v052606
open scoped ENNReal

theorem w101844 (p : ℕ) [Fact p.Prime] {s m : ℕ} (x : ℝ≥0∞) :
    w234217 p (s := s) (m := m) x (fun _ => True) = ∏ v : Fin s × Fin m, (1 - x ^ w944057 p v)⁻¹ := by
  rw [← w548559.w109562]
  unfold w234217
  rw [← (Finsupp.equivFunOnFinite (α := Fin s × Fin m) (M := ℕ)).symm.tsum_eq]
  congr 1
  funext a
  rw [if_pos trivial, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul]
  rw [← pow_mul, mul_comm]

theorem w673519 (p : ℕ) [Fact p.Prime] {s m : ℕ} {x : ℝ≥0∞} (hx : x < 1) :
    w234217 p (s := s) (m := m) x (fun _ => True) ≠ 0 ∧
      w234217 p (s := s) (m := m) x (fun _ => True) ≠ ⊤ := by
  rw [w101844]
  refine ⟨Finset.prod_ne_zero_iff.2 fun v _ =>
    ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top),
    ENNReal.prod_ne_top fun v _ => ENNReal.inv_ne_top.2 ?_⟩
  have hw : w944057 p v ≠ 0 :=
    mul_ne_zero (Nat.succ_ne_zero _) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  exact (tsub_pos_of_lt (pow_lt_one₀ zero_le hx hw)).ne'

def w827340 (N : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ ((N : ℝ)⁻¹)

theorem w163317 {N : ℕ} (hN : N ≠ 0) : w827340 N ^ N = 2⁻¹ := by
  unfold w827340
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hN),
    ENNReal.rpow_one]

theorem w082825 (N : ℕ) : 0 < w827340 N :=
  ENNReal.rpow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) (ENNReal.inv_ne_top.2 two_ne_zero)

theorem w720434 {N : ℕ} (hN : N ≠ 0) : w827340 N < 1 := by
  by_contra h
  have h1 : 1 ≤ w827340 N ^ N := one_le_pow₀ (not_lt.1 h)
  rw [w163317 hN] at h1
  exact absurd h1 (by norm_num)

end w439130.w966260.v052606

theorem w439130.w966260.v052606.w242523 : ∀ (p : ℕ) [Fact p.Prime], w439130.w966260.v052606.w647782 p := by
  intro p _ s l _
  have hN : p ^ 2 ^ l ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hx := w439130.w966260.v052606.w720434 hN
  exact ⟨_, w439130.w966260.v052606.w082825 _, hx, w439130.w966260.v052606.w163317 hN,
    w439130.w966260.v052606.w673519 p hx⟩
