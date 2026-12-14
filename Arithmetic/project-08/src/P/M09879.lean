module
public import P.M72467

@[expose] public section

namespace w387988

open scoped Polynomial

theorem w929555 : w733430 := by
  intro L _ _ A B α β hΔ
  refine ⟨(2 * A ^ 2 * α + 9 * B * β) / (4 * A ^ 3 + 27 * B ^ 2) / 2,
    -(3 * (3 * B * α - 2 * A * β) / (4 * A ^ 3 + 27 * B ^ 2)) / 2,
    Polynomial.C (2 * A * (3 * (3 * B * α - 2 * A * β) / (4 * A ^ 3 + 27 * B ^ 2)) / 3) +
      Polynomial.C ((2 * A ^ 2 * α + 9 * B * β) / (4 * A ^ 3 + 27 * B ^ 2)) * Polynomial.X +
      Polynomial.C (3 * (3 * B * α - 2 * A * β) / (4 * A ^ 3 + 27 * B ^ 2)) *
        Polynomial.X ^ 2, ?_, ?_⟩
  · have w870431 : A ^ 3 * 4 + B ^ 2 * 27 ≠ 0 := by
      rwa [mul_comm (A ^ 3), mul_comm (B ^ 2)]
    apply Polynomial.funext
    intro x
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.derivative_add,
      Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X,
      Polynomial.derivative_X_pow, zero_mul, zero_add, mul_one]
    field_simp
    ring_nf
  · field_simp
    ring

private lemma w865247 {L : Type} [Field L] (e : L) : RatFunc.X - RatFunc.C e ≠ 0 := by
  rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
  intro h
  have h' : Polynomial.X - Polynomial.C e = 0 :=
    RatFunc.algebraMap_injective L (by rw [h, map_zero])
  exact Polynomial.X_sub_C_ne_zero e h'

private lemma w078672 {L : Type} [Field L] (n : ℕ) [n.AtLeastTwo] :
    w719564 (OfNat.ofNat n : RatFunc L) = 0 := by
  have h := w849158 (OfNat.ofNat n : L[X])
  rw [map_ofNat, Polynomial.derivative_ofNat, map_zero] at h
  exact h

theorem w782954 {L : Type} [Field L] (A B : L) :
    w719564 (w767112 A B) = 3 * RatFunc.X ^ 2 + RatFunc.C A := by
  unfold w767112
  rw [w499109, w499109, w486848, w529972, w796087,
    w176330, w176330]
  push_cast
  ring

theorem w075039 {L : Type} [Field L] (A B : L) (h k : RatFunc L) :
    w117578 A B (h + k) = w117578 A B h + w117578 A B k := by
  unfold w117578
  rw [w499109]
  ring

theorem w696854 {L : Type} [Field L] (A B c : L) (h : RatFunc L) :
    w117578 A B (RatFunc.C c * h) = RatFunc.C c * w117578 A B h := by
  unfold w117578
  rw [w618300]
  ring

theorem w395923 {L : Type} [Field L] (A B : L) (h k : RatFunc L) :
    w117578 A B (h - k) = w117578 A B h - w117578 A B k := by
  unfold w117578
  rw [w350327]
  ring

theorem w047285 {L : Type} [Field L] {ι : Type} (A B : L) (s : Finset ι)
    (h : ι → RatFunc L) :
    w117578 A B (∑ i ∈ s, h i) = ∑ i ∈ s, w117578 A B (h i) := by
  unfold w117578
  rw [w001281, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

theorem w434104 : w886249 := by
  intro L _ _ A B e
  have w713276 := w865247 e
  unfold w117578
  rw [w264580 _ _ w713276, w777018, w078672, w350327,
    w796087, w176330]
  unfold w767112
  simp only [map_add, map_mul, map_pow, map_ofNat]
  field_simp
  ring

theorem w690022 {L : Type} [Field L] (A B : L) : w767112 A B ≠ 0 := by
  have h : w767112 A B = algebraMap L[X] (RatFunc L)
      (Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B) := by
    simp [w767112, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [h]
  intro h0
  have h1 : (Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B : L[X]) = 0 :=
    RatFunc.algebraMap_injective L (by rw [h0, map_zero])
  have h2 := congrArg (fun q : L[X] => q.coeff 3) h1
  simp at h2

theorem w358100 : w685697 := by
  intro L _ _ A B A' B' I U w719393 w513829
  have hf := w690022 A B
  set J := w719564 I with w094489
  set G := I ^ 3 + RatFunc.C A' * I + RatFunc.C B' with w281082
  have hG : G ≠ 0 := by
    rw [← w719393]
    exact mul_ne_zero hf (pow_ne_zero 2 w513829)
  have w536993 : w719564 G = (3 * I ^ 2 + RatFunc.C A') * J := by
    rw [w281082, w499109, w499109, w486848, w618300,
      w176330]
    push_cast
    ring
  have hD := congrArg w719564 w719393
  rw [w529972, w486848, w782954, w536993] at hD
  have hJ2 : w719564 J =
      (3 * I ^ 2 + RatFunc.C A' - (3 * RatFunc.X ^ 2 + RatFunc.C A) * J) /
        (2 * w767112 A B) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero hf)]
    apply mul_left_cancel₀ w513829
    push_cast at hD
    linear_combination hD
  unfold w117578
  rw [w529972, w264580 _ _ hG, w132228, w536993, hJ2]
  rw [← w719393]
  field_simp
  ring

end w387988
