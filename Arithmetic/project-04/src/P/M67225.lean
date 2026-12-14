module
public import P.M39924

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {p : ℕ} [Fact p.Prime]

theorem w165984 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (w513829 : w903213 J) :
    J.det ≠ 0 := by
  simpa using w513829.2 0

theorem w853103 (hp : p ≠ 2) {J X : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (w513829 : J.det ≠ 0) (h : X * J = -(J * X)) : X.trace = 0 := by
  have hu : IsUnit J.det := isUnit_iff_ne_zero.mpr w513829
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp h'))
  have hX : X = -(J * (X * J⁻¹)) := by
    calc X = X * J * J⁻¹ := by
          rw [mul_assoc, Matrix.mul_nonsing_inv (A := J) hu, Matrix.mul_one]
      _ = -(J * (X * J⁻¹)) := by rw [h, Matrix.neg_mul, mul_assoc]
  have ht : X.trace = -X.trace := by
    conv_lhs => rw [hX]
    rw [Matrix.trace_neg, Matrix.trace_mul_comm, mul_assoc, Matrix.nonsing_inv_mul (A := J) hu,
      Matrix.mul_one]
  have w057751 : (2 : ZMod p) * X.trace = 0 := by linear_combination ht
  exact (mul_eq_zero.mp w057751).resolve_left h2

private theorem w199193 {J₁ J₂ Y : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hY : Y.det ≠ 0) (h : Y * J₁ = J₂ * Y) : Y.adjugate * J₂ = J₁ * Y.adjugate := by
  have hu : IsUnit Y.det := isUnit_iff_ne_zero.mpr hY
  have key : Y.adjugate * J₂ * Y = J₁ * Y.adjugate * Y := by
    rw [mul_assoc, ← h, ← mul_assoc, Matrix.adjugate_mul, mul_assoc, Matrix.adjugate_mul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]
  calc Y.adjugate * J₂ = Y.adjugate * J₂ * Y * Y⁻¹ := by
        rw [mul_assoc _ Y, Matrix.mul_nonsing_inv (A := Y) hu, Matrix.mul_one]
    _ = J₁ * Y.adjugate * Y * Y⁻¹ := by rw [key]
    _ = J₁ * Y.adjugate := by
        rw [mul_assoc _ Y, Matrix.mul_nonsing_inv (A := Y) hu, Matrix.mul_one]

theorem w744724 {J₁ J₂ Y S : Matrix (Fin 2) (Fin 2) (ZMod p)} (hY : Y.det ≠ 0)
    (w033702 : Y * J₁ = J₂ * Y ∨ Y * J₁ = -(J₂ * Y)) (w159584 : S * J₁ = J₂ * S ∨ S * J₁ = -(J₂ * S)) :
    Y.adjugate * S * J₁ = J₁ * (Y.adjugate * S) ∨ Y.adjugate * S * J₁ = -(J₁ * (Y.adjugate * S)) := by
  rcases w033702 with h₁ | h₁
  · have hA := w199193 hY h₁
    rcases w159584 with h₂ | h₂
    · left
      rw [mul_assoc, h₂, ← mul_assoc, hA, mul_assoc]
    · right
      rw [mul_assoc, h₂, Matrix.mul_neg, ← mul_assoc, hA, mul_assoc]
  · have hA : Y.adjugate * J₂ = -(J₁ * Y.adjugate) := by
      have h₁' : Y * J₁ = -J₂ * Y := by rw [h₁, Matrix.neg_mul]
      rw [← w199193 hY h₁', Matrix.mul_neg, neg_neg]
    rcases w159584 with h₂ | h₂
    · right
      rw [mul_assoc, h₂, ← mul_assoc, hA, Matrix.neg_mul, mul_assoc]
    · left
      rw [mul_assoc, h₂, Matrix.mul_neg, ← mul_assoc, hA, Matrix.neg_mul, neg_neg, mul_assoc]

theorem w161512 (hp : p ≠ 2) {J₁ J₂ K S S₀ : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hJ₁ : J₁.det ≠ 0) (hK : K * J₁ = -(J₁ * K)) (hS : S.det ≠ 0)
    (w159584 : S * J₁ = J₂ * S ∨ S * J₁ = -(J₂ * S)) (w499343 : S₀ * J₁ = J₂ * S₀ ∨ S₀ * J₁ = -(J₂ * S₀)) :
    (S.adjugate * S₀).trace = 0 ∨ (S.adjugate * (S₀ * K)).trace = 0 := by
  rcases w744724 hS w159584 w499343 with h | h
  · right
    rw [← mul_assoc]
    refine w853103 hp hJ₁ ?_
    rw [mul_assoc, hK, Matrix.mul_neg, ← mul_assoc, h, mul_assoc]
  · exact Or.inl (w853103 hp hJ₁ h)

theorem w782189 (Y S φ : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    (S.adjugate * (Y * φ)).trace = ((Y.adjugate * S).adjugate * φ).trace := by
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_adjugate']
  simp [mul_assoc]

end w387988.v622112
