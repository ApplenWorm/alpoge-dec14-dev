module
public import P.M37826

@[expose] public section

namespace w387988

open scoped MatrixGroups

private lemma w438415 {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    (2 : ZMod p)⁻¹ + 2⁻¹ = 1 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := by exact_mod_cast (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h0)
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp hd)
  rw [← two_mul, mul_inv_cancel₀ h2]

private lemma w159012 {R : Type*} [CommRing R]
    {A : Matrix (Fin 2) (Fin 2) R} (hU : A * !![1, 1; 0, 1] = !![1, 1; 0, 1] * A)
    (hL : A * !![1, 0; 1, 1] = !![1, 0; 1, 1] * A) : ∃ c : R, A = c • 1 := by
  rw [Matrix.eta_fin_two A] at hU hL ⊢
  simp only [Matrix.mul_fin_two] at hU hL
  have w417827 := congrFun (congrFun hU 0) 0
  have w371046 := congrFun (congrFun hU 0) 1
  have w242547 := congrFun (congrFun hL 0) 0
  simp at w417827 w371046 w242547
  refine ⟨A 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> grind

private lemma w413818 {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R]
    {P Q M G : Matrix n n R} (hQP : Q * P = 1) (hN : M * (P * G * Q) = P * G * Q * M) :
    Q * M * P * G = G * (Q * M * P) := by
  calc Q * M * P * G = Q * M * P * G * (Q * P) := by rw [hQP, Matrix.mul_one]
    _ = Q * (M * (P * G * Q)) * P := by simp only [Matrix.mul_assoc]
    _ = Q * (P * G * Q * M) * P := by rw [hN]
    _ = Q * P * G * (Q * M * P) := by simp only [Matrix.mul_assoc]
    _ = G * (Q * M * P) := by rw [hQP, Matrix.one_mul]

theorem w530170 {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {P Q M : Matrix (Fin 2) (Fin 2) (ZMod p)} (hQP : Q * P = 1)
    (h : ∀ g : SL(2, ZMod p), Commute M ((P * (g : Matrix (Fin 2) (Fin 2) (ZMod p)) * Q) ^ 2)) :
    ∃ c : ZMod p, M = c • 1 := by
  have hPQ : P * Q = 1 := mul_eq_one_comm.mp hQP
  have key : ∀ g : SL(2, ZMod p), Q * M * P * ((g : Matrix (Fin 2) (Fin 2) (ZMod p)) * g) =
      ((g : Matrix (Fin 2) (Fin 2) (ZMod p)) * g) * (Q * M * P) := by
    intro g
    apply w413818 hQP
    have hg := (h g).eq
    have hsq : (P * (g : Matrix (Fin 2) (Fin 2) (ZMod p)) * Q) ^ 2 = P * (g * g) * Q := by
      rw [sq]
      calc P * (g : Matrix (Fin 2) (Fin 2) (ZMod p)) * Q * (P * g * Q)
          = P * g * (Q * P) * g * Q := by simp only [Matrix.mul_assoc]
        _ = P * (g * g) * Q := by rw [hQP, Matrix.mul_one, Matrix.mul_assoc P]
    rwa [hsq] at hg
  have h2 := w438415 hp
  let U : SL(2, ZMod p) := ⟨!![1, 2⁻¹; 0, 1], by simp [Matrix.det_fin_two]⟩
  let L : SL(2, ZMod p) := ⟨!![1, 0; 2⁻¹, 1], by simp [Matrix.det_fin_two]⟩
  have hU := key U
  have hL := key L
  have w094317 : (U : Matrix (Fin 2) (Fin 2) (ZMod p)) * U =
      (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    simp [U, h2]
  have eL : (L : Matrix (Fin 2) (Fin 2) (ZMod p)) * L =
      (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    simp [L, h2]
  rw [w094317] at hU
  rw [eL] at hL
  obtain ⟨c, hc⟩ := w159012 hU hL
  refine ⟨c, ?_⟩
  calc M = P * Q * M * (P * Q) := by rw [hPQ, Matrix.one_mul, Matrix.mul_one]
    _ = P * (Q * M * P) * Q := by simp only [Matrix.mul_assoc]
    _ = c • 1 := by rw [hc, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hPQ]

end w387988
