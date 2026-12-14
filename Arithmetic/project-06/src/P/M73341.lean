module
public import P.M12460

@[expose] public section

namespace w387988

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : w708722 p}
  {F : w892617 p → w892617 p → ℍ → ℂ} {ψ : w892617 p}

private theorem w013522 (H : w778826 t N₀ m₀ c F) (hψ : ψ.det = t) (a : ℤ)
    (b : ZMod p) (d : ℤ) : w205162 c ψ.adjugate a b d = w205162 c ψ d (-b) a := by
  have h := (H.2.2 ψ hψ).2.2.2.2.2.2.2.2.1 (-(a * d)) (w805648 d (-b) a)
  have hX : (w805648 d (-b) a : w892617 p).adjugate = w805648 a b d := by
    simp [w805648, Matrix.adjugate_fin_two_of]
  rw [hX] at h
  simp only [w205162]
  rw [h, mul_comm a d]

private theorem w432001 (hF : w286646) (H : w778826 t N₀ m₀ c F)
    (hψ : ψ.det = t) (a : ℤ) (b : ZMod p) (d : ℤ) :
    w205162 c ψ.adjugate a b (-d) = w205162 c ψ d b (-a) := by
  have h := (H.2.2 ψ hψ).2.2.2.2.2.2.2.2.1 (-(a * -d)) (-w805648 d b (-a))
  have hX : (-w805648 d b (-a) : w892617 p).adjugate = w805648 a b (-d) := by
    simp [w805648, Matrix.adjugate_fin_two_of]
  rw [hX, H.v872794 hF hψ] at h
  simp only [w205162]
  rw [h]
  congr 1
  ring

private theorem w229967 {e : ℤ} (he : (2 * p : ℤ) ∣ e) (b : ZMod p) (u v : ℂ) :
    (u - ZMod.stdAddChar b * v) ^ e = (v - ZMod.stdAddChar (-b) * u) ^ e := by
  obtain ⟨k, rfl⟩ := he
  have h1 : (ZMod.stdAddChar b : ℂ) * ZMod.stdAddChar (-b) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have hp : (ZMod.stdAddChar b : ℂ) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one]
  have hfac : u - ZMod.stdAddChar b * v =
      -(ZMod.stdAddChar b : ℂ) * (v - ZMod.stdAddChar (-b) * u) := by
    linear_combination (-u) * h1
  have h2 : (-(ZMod.stdAddChar b : ℂ)) ^ (2 * (p : ℤ)) = 1 := by
    rw [show (2 * (p : ℤ)) = ((2 * p : ℕ) : ℤ) by push_cast; ring, zpow_natCast, pow_mul, neg_sq,
      ← pow_mul, mul_comm, pow_mul, hp, one_pow]
  rw [hfac, mul_zpow, _root_.zpow_mul, h2, _root_.one_zpow, one_mul]

private theorem w191543 (H : w778826 t N₀ m₀ c F) (hψ : ψ.det = t) :
    w070543 0 c ψ.adjugate m₀ = w070543 1 c ψ m₀ := by
  simp only [w070543, w013522 H hψ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  exact Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ fun b => by simp

private theorem w126015 (H : w778826 t N₀ m₀ c F) (hψ : ψ.det = t) :
    w070543 1 c ψ.adjugate m₀ = w070543 0 c ψ m₀ := by
  simp only [w070543, w013522 H hψ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  exact Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ fun b => by simp

private theorem w300383 (H : w778826 t N₀ m₀ c F) (hψ : ψ.det = t)
    (τ₁ τ₂ : ℍ) : w603106 c ψ.adjugate m₀ τ₂ τ₁ = w603106 c ψ m₀ τ₁ τ₂ := by
  simp only [w603106, w013522 H hψ]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun d _ => ?_
  refine Fintype.prod_equiv (Equiv.neg (ZMod p)) _ _ fun b => ?_
  exact w229967 ((H.2.2 ψ hψ).2.2.1 _ _) b _ _

private def w650202 (p : ℕ) : ℕ × ZMod p × ℕ ≃ ℕ × ZMod p × ℕ where
  toFun x := (x.2.2, x.2.1, x.1)
  invFun x := (x.2.2, x.2.1, x.1)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem w866581 (hF : w286646) (H : w778826 t N₀ m₀ c F)
    (hψ : ψ.det = t) (τ₁ τ₂ : ℍ) : w687274 c ψ.adjugate τ₂ τ₁ = w687274 c ψ τ₁ τ₂ := by
  unfold w687274
  conv_rhs => rw [← (w650202 p).tsum_eq]
  congr 1
  funext x
  rw [w432001 hF H hψ]
  simp only [w650202, Equiv.coe_fn_mk]
  rw [mul_right_comm (ZMod.stdAddChar x.2.1 : ℂ)]

private theorem w944493 (hF : w286646) (H : w778826 t N₀ m₀ c F)
    (hψ : ψ.det = t) (τ₁ τ₂ : ℍ) : w177813 c ψ.adjugate m₀ τ₂ τ₁ = w177813 c ψ m₀ τ₁ τ₂ := by
  simp only [w177813]
  rw [w191543 H hψ, w126015 H hψ,
    w300383 H hψ, w866581 hF H hψ,
    mul_comm (qParam p τ₂ ^ (-w070543 1 c ψ m₀))]

private theorem w510080 (τ : ℍ) : w510283 0 ψ.adjugate τ = w510283 1 ψ τ := by
  simp [w510283, Matrix.adjugate_fin_two, div_neg, neg_div]

private theorem w101454 (τ : ℍ) : w510283 1 ψ.adjugate τ = w510283 0 ψ τ := by
  simp [w510283, Matrix.adjugate_fin_two, neg_div_neg_eq]

private theorem w815777 (H : w778826 t N₀ m₀ c F) (hψ : ψ.det = t) :
    w520912 c ψ.adjugate m₀ = w520912 c ψ m₀ := by
  have h := (H.2.2 ψ hψ).2.2.2.2.2.2.2.2.1
  simp only [w520912]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simpa using h (-((p * k : ℕ) : ℤ) ^ 2) 0

theorem w778826.w319988 (hF : w286646) (H : w778826 t N₀ m₀ c F) (hψ : ψ.det = t)
    (τ₁ τ₂ : ℍ) : w189312 c ψ m₀ N₀ τ₁ τ₂ = w189312 c ψ.adjugate m₀ N₀ τ₂ τ₁ := by
  have w754179 : ψ.adjugate 1 0 = -ψ 1 0 := by simp [Matrix.adjugate_fin_two]
  have he : Even (w520912 c ψ m₀) := ⟨12 * ∑ k ∈ Finset.Icc 1 m₀,
    c ψ (-((p * k : ℕ) : ℤ) ^ 2) 0, by simp only [w520912]; ring⟩
  simp only [w189312]
  rw [w944493 hF H hψ, w510080, w101454,
    w815777 H hψ, ← neg_sub (w949631 τ₁) (w949631 τ₂), he.neg_zpow]
  simp only [w754179, neg_eq_zero]
  ring

end w387988
