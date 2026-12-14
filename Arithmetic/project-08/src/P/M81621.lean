import P.M10717

namespace w387988.w875162

open Matrix
open scoped MatrixGroups Classical

namespace w770798

variable {p : ℕ}

theorem w939019 (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (w513829 : J.trace = 0) :
    J * J = (-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  rw [Matrix.trace_fin_two] at w513829
  have hd : J 1 1 = -J 0 0 := by linear_combination w513829
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, hd] <;> ring

theorem w411587 [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (w513829 : w903213 J)
    {a : Fin 2 → ZMod p} (ha : a ≠ 0) (x : ZMod p) : a ᵥ* J ≠ x • a := by
  intro h
  have h2 : a ᵥ* (J * J) = (x ^ 2) • a := by
    rw [← Matrix.vecMul_vecMul, h, Matrix.smul_vecMul, h, smul_smul, sq]
  rw [w939019 J w513829.1, Matrix.vecMul_smul, Matrix.vecMul_one] at h2
  have h3 : (x ^ 2 + J.det) • a = 0 := by
    rw [add_smul, ← h2, neg_smul, neg_add_cancel]
  exact w513829.2 x ((smul_eq_zero.mp h3).resolve_right ha)

theorem w782549 {M : Type*} [AddCommGroup M] (e : (Fin 2 → ZMod p) →+ M)
    (a : Fin 2 → ZMod p) : p • e a = 0 := by
  rw [← map_nsmul]
  have : p • a = 0 := by
    ext i
    simp
  rw [this, map_zero]

abbrev w644812 : Fin 2 → ZMod p := ![1, 0]

def w132151 : SL(2, ZMod p) :=
  ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

theorem w962151 :
    ((w132151 : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ (w644812 : Fin 2 → ZMod p) = w644812 := by
  ext i
  fin_cases i <;> simp [w132151, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem w577114 [Fact p.Prime] (hp : 5 ≤ p) (w : Fin 2 → ZMod p) (s : ℤˣ)
    (h : ((w132151 : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ w = (s : ℤ) • w) : w 1 = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [w132151, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa using h0
  · have two : (2 : ZMod p) ≠ 0 := by
      intro h2
      have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h2
      rw [ZMod.natCast_eq_zero_iff] at this
      have := Nat.le_of_dvd (by norm_num) this
      omega
    simp at h1
    have : (2 : ZMod p) * w 1 = 0 := by linear_combination h1
    exact (mul_eq_zero.mp this).resolve_left two

theorem w764518 [NeZero p] (w : Fin 2 → ZMod p) (h : w 1 = 0) : w = (w 0).val • w644812 := by
  ext i
  fin_cases i <;> simp [h]

end w770798

open w770798 in
theorem w574628 : w387988.w875162.w770798 := by
  intro F _ _ W p hp w729210 hN hB
  have := Fact.mk hp
  obtain ⟨e, J, ⟨he, w251178⟩, w513829, hcomm⟩ := hN
  obtain ⟨e', ⟨w681963, w901028⟩, w619423⟩ := hB
  obtain ⟨σ, hσ⟩ := w619423 w132151
  obtain ⟨s, hs⟩ := hcomm σ
  obtain ⟨a, ha⟩ := w251178 (e' w644812) (w782549 (M := w387988.w316265 W) e' _)
  have hfix : w387988.w465311 W σ (e a) = e a := by
    rw [ha, hσ, w962151]
  obtain ⟨w, hw⟩ := w901028 (e (a ᵥ* J)) (w782549 (M := w387988.w316265 W) e _)
  have hQ := hs a a hfix
  rw [← hw, hσ, ← map_zsmul] at hQ
  have hw1 := w577114 w729210 w s (w681963 hQ)
  rw [w764518 w hw1, map_nsmul, ← ha, ← map_nsmul] at hw
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha
    have := w681963 (ha.symm.trans (map_zero e').symm)
    simpa using congrFun this 0
  apply w411587 w513829 ha0 (w 0)
  rw [← he hw, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]

end w387988.w875162
