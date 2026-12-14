import P.M38354
import P.M85440

noncomputable section

namespace w439130.w242815

open NumberField IsDedekindDomain Height Module w439130.w559789 w439130.w559789.Field w439130.w057554 w439130.w208215

namespace w750581

theorem v485831 {k M : Type} [Field k] [IsAlgClosed k] [Field M] (ψ : k →+* M) {n : ℕ} (hn : 0 < n)
    (s : k) (x c : M) (h : x ^ n = ψ s * c ^ n) : ∃ ζ : k, ζ ^ n = s ∧ x = ψ ζ * c := by
  by_cases hc : c = 0
  · obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq s hn
    refine ⟨ζ, hζ, ?_⟩
    subst hc
    rw [zero_pow hn.ne', mul_zero] at h
    rw [mul_zero]
    exact (pow_eq_zero_iff hn.ne').mp h
  · have hp : (Polynomial.X ^ n - Polynomial.C s : Polynomial k) ≠ 0 :=
      Polynomial.X_pow_sub_C_ne_zero hn s
    have w621878 : c ^ n ≠ 0 := pow_ne_zero _ hc
    have hr : ((Polynomial.X ^ n - Polynomial.C s).map ψ).IsRoot (x / c) := by
      simp only [Polynomial.IsRoot, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, div_pow, h]
      field_simp
      ring
    obtain ⟨ζ, hζ⟩ := RingHom.mem_range.mp ((IsAlgClosed.splits _).mem_range_of_isRoot hp hr)
    refine ⟨ζ, ?_, ?_⟩
    · apply ψ.injective
      rw [map_pow, hζ, div_pow, h]
      field_simp
    · rw [hζ]
      field_simp

theorem w098123 {k L : Type} [Field k] [Field L] [Algebra k L] (y : Fin 4 → L) (z0 w617143 w020316 w209388 α : k)
    (hα : α ^ 4 = 2) (h0 : z0 ^ 8 = 1) (h1 : w617143 ^ 8 = 1) (h2 : w020316 ^ 8 = -1) (h3 : w209388 ^ 8 = -1)
    (e1 : (algebraMap k L z0 * y 0) ^ 2 + (algebraMap k L w617143 * y 1) ^ 2 =
      algebraMap k L α * (algebraMap k L w020316 * y 2) * (algebraMap k L w209388 * y 3))
    (e2 : (algebraMap k L w020316 * y 2) ^ 2 + (algebraMap k L w209388 * y 3) ^ 2 =
      algebraMap k L α * (algebraMap k L z0 * y 0) * (algebraMap k L w617143 * y 1)) :
    ∃ δ β γ : k, δ ^ 2 = -2 ∧ β ^ 8 = 4 ∧ γ ^ 8 = 4 ∧ w479730 δ β γ y := by
  refine ⟨α ^ 2 * w020316 ^ 4 * z0 ^ 4, α * w020316 * w209388 * z0 ^ 6, -(α * z0 * w617143 * w020316 ^ 6),
    ?_, ?_, ?_, ?_⟩
  · rw [show (α ^ 2 * w020316 ^ 4 * z0 ^ 4) ^ 2 = α ^ 4 * w020316 ^ 8 * z0 ^ 8 by ring, hα, h2, h0]
    norm_num
  · rw [show (α * w020316 * w209388 * z0 ^ 6) ^ 8 = (α ^ 4) ^ 2 * w020316 ^ 8 * w209388 ^ 8 * (z0 ^ 8) ^ 6 by ring,
      hα, h2, h3, h0]
    norm_num
  · rw [show (-(α * z0 * w617143 * w020316 ^ 6)) ^ 8 = (α ^ 4) ^ 2 * z0 ^ 8 * w617143 ^ 8 * (w020316 ^ 8) ^ 6 by ring,
      hα, h0, h1, h2]
    norm_num
  · have H0 : (algebraMap k L z0) ^ 8 = 1 := by rw [← map_pow, h0, map_one]
    have H2 : (algebraMap k L w020316) ^ 8 = -1 := by rw [← map_pow, h2, map_neg, map_one]
    simp only [w479730, Algebra.smul_def, map_mul, map_pow, map_neg]
    set a := algebraMap k L α
    set w579066 := algebraMap k L z0
    set w247127 := algebraMap k L w617143
    set w187560 := algebraMap k L w020316
    set w850106 := algebraMap k L w209388
    constructor
    · linear_combination (a ^ 2 * w187560 ^ 4 * w579066 ^ 4) * w579066 ^ 6 * e1
        + (-(a ^ 2 * w187560 ^ 4 * w579066 ^ 4 * y 0 ^ 2) - a ^ 2 * w579066 ^ 2 * w247127 ^ 2 * w187560 ^ 4 * y 1 ^ 2) * H0
        + (-(a ^ 2 * w579066 ^ 2 * w247127 ^ 2 * w187560 ^ 4 * y 1 ^ 2)) * H2
    · linear_combination (-(a ^ 2 * w187560 ^ 4 * w579066 ^ 4) * w187560 ^ 6) * e2
        + (a ^ 2 * w187560 ^ 2 * w850106 ^ 2 * w579066 ^ 4 * y 3 ^ 2) * H0
        + (a ^ 2 * w187560 ^ 4 * w579066 ^ 4 * y 2 ^ 2 + a ^ 2 * w187560 ^ 2 * w850106 ^ 2 * w579066 ^ 4 * y 3 ^ 2) * H2

end w750581

namespace w750581

theorem v537254 {k L : Type} [Field k] [Field L] [Algebra k L] (a : Fin 4 → L) (p1 p2 w042049 : Fin 4)
    (n1 : p1 ≠ 0) (w570428 : p2 ≠ 0) (w074350 : w042049 ≠ 0) (w829801 : p1 ≠ p2) (w861260 : p1 ≠ w042049) (w910547 : p2 ≠ w042049)
    (z0 w617143 w020316 w209388 α : k)
    (hα : α ^ 4 = 2) (h0 : z0 ^ 8 = 1) (h1 : w617143 ^ 8 = 1) (h2 : w020316 ^ 8 = -1) (h3 : w209388 ^ 8 = -1)
    (e1 : (algebraMap k L z0 * a 0) ^ 2 + (algebraMap k L w617143 * a p1) ^ 2 =
      algebraMap k L α * (algebraMap k L w020316 * a p2) * (algebraMap k L w209388 * a w042049))
    (e2 : (algebraMap k L w020316 * a p2) ^ 2 + (algebraMap k L w209388 * a w042049) ^ 2 =
      algebraMap k L α * (algebraMap k L z0 * a 0) * (algebraMap k L w617143 * a p1)) :
    ∃ (j : Fin 3) (δ β γ : k), δ ^ 2 = -2 ∧ β ^ 8 = 4 ∧ γ ^ 8 = 4 ∧
      w479730 δ β γ (a ∘ v137121 j) := by
  have c1 : p1 = 1 ∨ p1 = 2 ∨ p1 = 3 := by omega
  have c2 : p2 = 1 ∨ p2 = 2 ∨ p2 = 3 := by omega
  have w915672 : w042049 = 1 ∨ w042049 = 2 ∨ w042049 = 3 := by omega
  rcases c1 with rfl | rfl | rfl <;> rcases c2 with rfl | rfl | rfl <;>
    rcases w915672 with rfl | rfl | rfl
  all_goals first
    | (exfalso; revert n1 w570428 w074350 w829801 w861260 w910547; decide)
    | (refine ⟨0, w098123 _ z0 w617143 w020316 w209388 α hα h0 h1 h2 h3 ?_ ?_⟩ <;>
        simp [v137121, Equiv.swap_apply_def] <;>
        first | linear_combination e1 | linear_combination e2)
    | (refine ⟨0, w098123 _ z0 w617143 w209388 w020316 α hα h0 h1 h3 h2 ?_ ?_⟩ <;>
        simp [v137121, Equiv.swap_apply_def] <;>
        first | linear_combination e1 | linear_combination e2)
    | (refine ⟨1, w098123 _ z0 w617143 w020316 w209388 α hα h0 h1 h2 h3 ?_ ?_⟩ <;>
        simp [v137121, Equiv.swap_apply_def] <;>
        first | linear_combination e1 | linear_combination e2)
    | (refine ⟨1, w098123 _ z0 w617143 w209388 w020316 α hα h0 h1 h3 h2 ?_ ?_⟩ <;>
        simp [v137121, Equiv.swap_apply_def] <;>
        first | linear_combination e1 | linear_combination e2)
    | (refine ⟨2, w098123 _ z0 w617143 w020316 w209388 α hα h0 h1 h2 h3 ?_ ?_⟩ <;>
        simp [v137121, Equiv.swap_apply_def] <;>
        first | linear_combination e1 | linear_combination e2)
    | (refine ⟨2, w098123 _ z0 w617143 w209388 w020316 α hα h0 h1 h3 h2 ?_ ?_⟩ <;>
        simp [v137121, Equiv.swap_apply_def] <;>
        first | linear_combination e1 | linear_combination e2)

theorem sym {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] (a : Fin 4 → L)
    (p0 p1 p2 w042049 : Fin 4) (w334632 : p0 ≠ p1) (w483783 : p0 ≠ p2) (w530526 : p0 ≠ w042049) (w829801 : p1 ≠ p2)
    (w861260 : p1 ≠ w042049) (w910547 : p2 ≠ w042049) (z0 w617143 w020316 w209388 α : k)
    (hα : α ^ 4 = 2) (h0 : z0 ^ 8 = 1) (h1 : w617143 ^ 8 = 1) (h2 : w020316 ^ 8 = -1) (h3 : w209388 ^ 8 = -1)
    (e1 : (algebraMap k L z0 * a p0) ^ 2 + (algebraMap k L w617143 * a p1) ^ 2 =
      algebraMap k L α * (algebraMap k L w020316 * a p2) * (algebraMap k L w209388 * a w042049))
    (e2 : (algebraMap k L w020316 * a p2) ^ 2 + (algebraMap k L w209388 * a w042049) ^ 2 =
      algebraMap k L α * (algebraMap k L z0 * a p0) * (algebraMap k L w617143 * a p1)) :
    ∃ (j : Fin 3) (δ β γ : k), δ ^ 2 = -2 ∧ β ^ 8 = 4 ∧ γ ^ 8 = 4 ∧
      w479730 δ β γ (a ∘ v137121 j) := by
  obtain ⟨ω, hω⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) (by norm_num : 0 < 8)
  have hz : p0 = 0 ∨ p1 = 0 ∨ p2 = 0 ∨ w042049 = 0 := by omega
  have w586492 : (ω * z0) ^ 8 = -1 := by rw [mul_pow, hω, h0]; ring
  have g1 : (ω * w617143) ^ 8 = -1 := by rw [mul_pow, hω, h1]; ring
  have g2 : (ω * w020316) ^ 8 = 1 := by rw [mul_pow, hω, h2]; ring
  have w731638 : (ω * w209388) ^ 8 = 1 := by rw [mul_pow, hω, h3]; ring
  rcases hz with rfl | rfl | rfl | rfl
  · exact v537254 a p1 p2 w042049 w334632.symm w483783.symm w530526.symm w829801 w861260 w910547 z0 w617143 w020316 w209388 α hα h0 h1 h2 h3
      e1 e2
  · exact v537254 a p0 p2 w042049 w334632 w829801.symm w861260.symm w483783 w530526 w910547 w617143 z0 w020316 w209388 α hα h1 h0 h2 h3
      (by linear_combination e1) (by linear_combination e2)
  · exact v537254 a w042049 p0 p1 w910547.symm w483783 w829801 w530526.symm w861260.symm w334632 (ω * w020316) (ω * w209388) (ω * z0)
      (ω * w617143) α hα g2 w731638 w586492 g1
      (by simp only [map_mul]; linear_combination (algebraMap k L ω) ^ 2 * e2)
      (by simp only [map_mul]; linear_combination (algebraMap k L ω) ^ 2 * e1)
  · exact v537254 a p2 p0 p1 w910547 w530526 w861260 w483783.symm w829801.symm w334632 (ω * w209388) (ω * w020316) (ω * z0)
      (ω * w617143) α hα w731638 g2 w586492 g1
      (by simp only [map_mul]; linear_combination (algebraMap k L ω) ^ 2 * e2)
      (by simp only [map_mul]; linear_combination (algebraMap k L ω) ^ 2 * e1)

end w750581

theorem w750581 : v645707 := by
  intro k L _ _ _ _ _ a h
  obtain ⟨σ, α', A, B, C, E, hα, hA, hB, hC, hE, e1, e2⟩ := h
  beta_reduce at hA hB hC hE
  let ψ : k →+* AlgebraicClosure L := (algebraMap L (AlgebraicClosure L)).comp (algebraMap k L)
  have hψ : ∀ s : k, ψ s = algebraMap L (AlgebraicClosure L) (algebraMap k L s) := fun _ => rfl
  obtain ⟨α, hα', rfl⟩ := w750581.v485831 ψ (n := 4) (by norm_num) 2 α' 1 (by
    rw [hα, map_ofNat]; ring)
  obtain ⟨z0, h0, rfl⟩ := w750581.v485831 ψ (n := 8) (by norm_num) 1 A
    (algebraMap L (AlgebraicClosure L) (a (σ 0))) (by rw [hA, map_one ψ, one_mul, map_pow])
  obtain ⟨w617143, h1, rfl⟩ := w750581.v485831 ψ (n := 8) (by norm_num) 1 B
    (algebraMap L (AlgebraicClosure L) (a (σ 1))) (by rw [hB, map_one ψ, one_mul, map_pow])
  obtain ⟨w020316, h2, rfl⟩ := w750581.v485831 ψ (n := 8) (by norm_num) (-1) C
    (algebraMap L (AlgebraicClosure L) (a (σ 2))) (by rw [hC, map_neg ψ, map_one ψ, map_pow]; ring)
  obtain ⟨w209388, h3, rfl⟩ := w750581.v485831 ψ (n := 8) (by norm_num) (-1) E
    (algebraMap L (AlgebraicClosure L) (a (σ 3))) (by rw [hE, map_neg ψ, map_one ψ, map_pow]; ring)
  apply w750581.sym a (σ 0) (σ 1) (σ 2) (σ 3) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) z0 w617143 w020316 w209388 α hα' h0 h1 h2 h3
  · apply (algebraMap L (AlgebraicClosure L)).injective
    simp only [hψ, map_add, map_mul, map_pow, mul_one] at e1 ⊢
    linear_combination e1
  · apply (algebraMap L (AlgebraicClosure L)).injective
    simp only [hψ, map_add, map_mul, map_pow, mul_one] at e2 ⊢
    linear_combination e2

end w439130.w242815
