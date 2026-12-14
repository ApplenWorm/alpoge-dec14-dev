module
public import P.M91011

@[expose] public section

noncomputable section

namespace w439130.V.w874488.v382894
open Polynomial

theorem w089661 (a : ℚ) :
    algebraMap ℚ[X] (RatFunc ℚ) (C a) = algebraMap ℚ (RatFunc ℚ) a := by
  rw [IsScalarTower.algebraMap_apply ℚ ℚ[X] (RatFunc ℚ), Polynomial.algebraMap_eq]

theorem v117370 {p : ℚ[X]} (hp : p ≠ 0) : algebraMap ℚ[X] (RatFunc ℚ) p ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mpr hp

theorem w461450 : (RatFunc.X : RatFunc ℚ) - 1 ≠ 0 := by
  rw [← RatFunc.algebraMap_X, ← map_one (algebraMap ℚ[X] (RatFunc ℚ)), ← map_sub]
  exact v117370 (by simpa using X_sub_C_ne_zero (1 : ℚ))

def w417905 (p q : ℚ[X]) : RatFunc ℚ :=
  (algebraMap ℚ[X] (RatFunc ℚ) (derivative p) * algebraMap ℚ[X] (RatFunc ℚ) q -
    algebraMap ℚ[X] (RatFunc ℚ) p * algebraMap ℚ[X] (RatFunc ℚ) (derivative q)) /
    algebraMap ℚ[X] (RatFunc ℚ) q ^ 2

def w158637 (f : RatFunc ℚ) : RatFunc ℚ := w417905 f.num f.denom

theorem w663512 {p q p₁ q₁ : ℚ[X]} (hq : q ≠ 0) (hq₁ : q₁ ≠ 0) (h : p * q₁ = p₁ * q) :
    w417905 p q = w417905 p₁ q₁ := by
  have e2 : derivative p * q₁ + p * derivative q₁ = derivative p₁ * q + p₁ * derivative q := by
    have := congrArg derivative h
    rwa [derivative_mul, derivative_mul] at this
  have w926895 := congrArg (algebraMap ℚ[X] (RatFunc ℚ)) h
  have E2 := congrArg (algebraMap ℚ[X] (RatFunc ℚ)) e2
  simp only [map_mul, map_add] at w926895 E2
  unfold w417905
  rw [div_eq_div_iff (pow_ne_zero _ (v117370 hq)) (pow_ne_zero _ (v117370 hq₁))]
  linear_combination (algebraMap ℚ[X] (RatFunc ℚ) q * algebraMap ℚ[X] (RatFunc ℚ) q₁) * E2 -
    (algebraMap ℚ[X] (RatFunc ℚ) (derivative q₁) * algebraMap ℚ[X] (RatFunc ℚ) q +
      algebraMap ℚ[X] (RatFunc ℚ) (derivative q) * algebraMap ℚ[X] (RatFunc ℚ) q₁) * w926895

theorem w394760 (p : ℚ[X]) {q : ℚ[X]} (hq : q ≠ 0) :
    w158637 (algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q) = w417905 p q := by
  apply w663512 (RatFunc.denom_ne_zero _) hq
  apply IsFractionRing.injective ℚ[X] (RatFunc ℚ)
  have h1 := RatFunc.num_div_denom (algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q)
  rw [div_eq_div_iff (v117370 (RatFunc.denom_ne_zero _)) (v117370 hq)] at h1
  rw [map_mul, map_mul]
  exact h1

theorem w132893 (f : RatFunc ℚ) :
    w158637 f = w417905 f.num f.denom := rfl

theorem w232032 (a b c e : ℚ[X]) (hb : b ≠ 0) (he : e ≠ 0) :
    w417905 (a * e + b * c) (b * e) = w417905 a b + w417905 c e := by
  have hb' := v117370 hb
  have w681963 := v117370 he
  unfold w417905
  simp only [map_mul, map_add, derivative_mul, derivative_add]
  field_simp
  ring

theorem w606338 (a b c e : ℚ[X]) (hb : b ≠ 0) (he : e ≠ 0) :
    w417905 (a * c) (b * e) =
      algebraMap ℚ[X] (RatFunc ℚ) a / algebraMap ℚ[X] (RatFunc ℚ) b * w417905 c e +
        algebraMap ℚ[X] (RatFunc ℚ) c / algebraMap ℚ[X] (RatFunc ℚ) e * w417905 a b := by
  have hb' := v117370 hb
  have w681963 := v117370 he
  unfold w417905
  simp only [map_mul, map_add, derivative_mul]
  field_simp
  ring

theorem w957399 (f g : RatFunc ℚ) : w158637 (f + g) = w158637 f + w158637 g := by
  have hf := RatFunc.num_div_denom f
  have hg := RatFunc.num_div_denom g
  have hb := v117370 (RatFunc.denom_ne_zero f)
  have he := v117370 (RatFunc.denom_ne_zero g)
  have hsum : f + g = algebraMap ℚ[X] (RatFunc ℚ) (f.num * g.denom + f.denom * g.num) /
      algebraMap ℚ[X] (RatFunc ℚ) (f.denom * g.denom) := by
    conv_lhs => rw [← hf, ← hg]
    rw [div_add_div _ _ hb he, map_add, map_mul, map_mul, map_mul]
  rw [hsum, w394760 _ (mul_ne_zero (RatFunc.denom_ne_zero f) (RatFunc.denom_ne_zero g)),
    w232032 _ _ _ _ (RatFunc.denom_ne_zero f) (RatFunc.denom_ne_zero g)]
  rfl

theorem w414366 (f g : RatFunc ℚ) :
    w158637 (f * g) = f * w158637 g + g * w158637 f := by
  have hf := RatFunc.num_div_denom f
  have hg := RatFunc.num_div_denom g
  have w728137 : f * g = algebraMap ℚ[X] (RatFunc ℚ) (f.num * g.num) /
      algebraMap ℚ[X] (RatFunc ℚ) (f.denom * g.denom) := by
    conv_lhs => rw [← hf, ← hg]
    rw [div_mul_div_comm, map_mul, map_mul]
  rw [w728137, w394760 _ (mul_ne_zero (RatFunc.denom_ne_zero f) (RatFunc.denom_ne_zero g)),
    w606338 _ _ _ _ (RatFunc.denom_ne_zero f) (RatFunc.denom_ne_zero g), hf, hg]
  rfl

theorem w242281 (r : ℚ) : w158637 (algebraMap ℚ (RatFunc ℚ) r) = 0 := by
  have h : algebraMap ℚ (RatFunc ℚ) r = algebraMap ℚ[X] (RatFunc ℚ) (C r) / algebraMap ℚ[X] (RatFunc ℚ) 1 := by
    rw [map_one, div_one, w089661]
  rw [h, w394760 _ one_ne_zero]
  simp [w417905]

def w093574 : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ) :=
  Derivation.mk'
    { toFun := w158637
      map_add' := w957399
      map_smul' := fun r f => by
        rw [Algebra.smul_def, w414366, w242281, mul_zero, add_zero,
          RingHom.id_apply, Algebra.smul_def] }
    (fun f g => by
      show w158637 (f * g) = f • w158637 g + g • w158637 f
      rw [w414366, smul_eq_mul, smul_eq_mul])

theorem w293945 (f : RatFunc ℚ) : w093574 f = w158637 f := rfl

theorem w781990 : w093574 RatFunc.X = 1 := by
  have h : (RatFunc.X : RatFunc ℚ) = algebraMap ℚ[X] (RatFunc ℚ) X / algebraMap ℚ[X] (RatFunc ℚ) 1 := by
    rw [map_one, div_one, RatFunc.algebraMap_X]
  rw [w293945, h, w394760 _ one_ne_zero]
  simp [w417905]

theorem w262692 (D : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ)) (hD : D RatFunc.X = 0)
    (p : ℚ[X]) : D (algebraMap ℚ[X] (RatFunc ℚ) p) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_X, w089661,
      Derivation.leibniz, Derivation.leibniz_pow, hD, Derivation.map_algebraMap]
    simp

theorem w181630 (D : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ)) (hD : D RatFunc.X = 0)
    (f : RatFunc ℚ) : D f = 0 := by
  have hb := v117370 (RatFunc.denom_ne_zero f)
  have h1 := (div_eq_iff hb).mp (RatFunc.num_div_denom f)
  have h2 := congrArg D h1
  rw [Derivation.leibniz, w262692 D hD, w262692 D hD,
    smul_zero, zero_add, smul_eq_mul] at h2
  exact (mul_eq_zero.mp h2.symm).resolve_left hb

theorem w525488 : w093574 ≠ 0 := by
  intro h
  have := w781990
  rw [h, Derivation.zero_apply] at this
  exact zero_ne_one this

def w052344 : Module.Basis (Fin 1) (RatFunc ℚ) (Derivation ℚ (RatFunc ℚ) (RatFunc ℚ)) :=
  Module.Basis.mk (v := fun _ => w093574) (linearIndependent_unique_iff.mpr w525488) (by
    intro D _
    have hD : D = D RatFunc.X • w093574 := by
      have h := w181630 (D - D RatFunc.X • w093574) (by
        rw [Derivation.sub_apply, Derivation.smul_apply, w781990, smul_eq_mul, mul_one, sub_self])
      ext f
      have hf := h f
      rw [Derivation.sub_apply, sub_eq_zero] at hf
      exact hf
    rw [hD]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))

theorem w133206 (i : Fin 1) : w052344 i = w093574 := by
  simp [w052344]

end w439130.V.w874488.v382894
