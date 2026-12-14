module
public import P.M39924

@[expose] public section

namespace w387988.v622112

open w387988 w351061 NumberField Module Matrix
open scoped MatrixGroups Classical

private lemma w813535 {K : Type*} [Field K] {v u : Fin 2 → K} (w573381 : v ≠ 0)
    (h : v 0 * u 1 - v 1 * u 0 = 0) : ∃ c : K, u = c • v := by
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := by
      intro h1
      apply w573381
      funext i
      fin_cases i <;> simp [h0, h1]
    have hu0 : u 0 = 0 := by
      have h' : v 1 * u 0 = 0 := by linear_combination -h + u 1 * h0
      exact (mul_eq_zero.mp h').resolve_left h1
    refine ⟨u 1 / v 1, ?_⟩
    funext i
    fin_cases i
    · simp [h0, hu0]
    · simp [div_mul_cancel₀ _ h1]
  · refine ⟨u 0 / v 0, ?_⟩
    funext i
    fin_cases i
    · simp [div_mul_cancel₀ _ h0]
    · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff h0]
      linear_combination h

private lemma w696625 {K : Type*} [CommRing K] (J : Matrix (Fin 2) (Fin 2) K) (a : K)
    (u : Fin 2 → K) :
    J *ᵥ u = a • u ↔
      J 0 0 * u 0 + J 0 1 * u 1 = a * u 0 ∧ J 1 0 * u 0 + J 1 1 * u 1 = a * u 1 := by
  constructor
  · intro h
    exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩
  · rintro ⟨h0, h1⟩
    funext i
    fin_cases i
    · simpa using h0
    · simpa using h1

theorem w481613 {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (w592256 : J.trace = 0) (w557112 : J.det ≠ 0) {a : ZMod p} (ha : a ^ 2 + J.det = 0) :
    ∃ v : Fin 2 → ZMod p, v ≠ 0 ∧ ∀ g : Matrix (Fin 2) (Fin 2) (ZMod p), g * J = J * g → ∃ c : ZMod p, g *ᵥ v = c • v := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp hd)
  rw [Matrix.trace_fin_two] at w592256
  rw [Matrix.det_fin_two] at w557112 ha
  obtain ⟨v, w573381, w353089, w168253⟩ : ∃ v : Fin 2 → ZMod p, v ≠ 0 ∧ J *ᵥ v = a • v ∧
      ∀ u : Fin 2 → ZMod p, J *ᵥ u = a • u → v 0 * u 1 - v 1 * u 0 = 0 := by
    by_cases h1 : (![J 0 0 + a, J 1 0] : Fin 2 → ZMod p) = 0
    · have e0 : J 0 0 + a = 0 := by simpa using congrFun h1 0
      refine ⟨![J 0 1, a - J 0 0], ?_, ?_, ?_⟩
      · intro h3
        have w085608 : J 0 1 = 0 := by simpa using congrFun h3 0
        have f1 : a - J 0 0 = 0 := by simpa using congrFun h3 1
        have ha0 : a = 0 := by
          have w536068 : (2 : ZMod p) * a = 0 := by linear_combination e0 + f1
          exact (mul_eq_zero.mp w536068).resolve_left h2
        apply w557112
        have hx : J 0 0 = 0 := by linear_combination e0 - ha0
        rw [hx, w085608]
        ring
      · rw [w696625]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        constructor
        · ring
        · linear_combination -ha + a * w592256
      · intro u hu
        rw [w696625] at hu
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linear_combination hu.1
    · refine ⟨![J 0 0 + a, J 1 0], h1, ?_, ?_⟩
      · rw [w696625]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        constructor
        · linear_combination -ha + J 0 0 * w592256
        · linear_combination J 1 0 * w592256
      · intro u hu
        rw [w696625] at hu
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linear_combination -hu.2 + u 1 * w592256
  refine ⟨v, w573381, fun g hg => ?_⟩
  have hgu : J *ᵥ (g *ᵥ v) = a • (g *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, ← hg, ← Matrix.mulVec_mulVec, w353089, Matrix.mulVec_smul]
  exact w813535 w573381 (w168253 _ hgu)

end w387988.v622112
