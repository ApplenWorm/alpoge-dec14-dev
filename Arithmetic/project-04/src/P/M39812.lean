module
public import P.M90408

@[expose] public section

noncomputable section
namespace w439130.w843312
open scoped TensorProduct

namespace w942564

section Fractions

variable {k A : Type} [Field k] [CommRing A] [IsDomain A] [Algebra k A]

def w260051 (δ : Derivation k A A) (a s : A) : FractionRing A :=
  (algebraMap A (FractionRing A) (δ a) * algebraMap A (FractionRing A) s -
      algebraMap A (FractionRing A) a * algebraMap A (FractionRing A) (δ s)) /
    algebraMap A (FractionRing A) s ^ 2

omit [IsDomain A] in
theorem v117370 {s : A} (hs : s ≠ 0) : algebraMap A (FractionRing A) s ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).2 hs

theorem w126592 (δ : Derivation k A A) {a s b t : A} (hs : s ≠ 0) (ht : t ≠ 0)
    (h : a * t = b * s) : w260051 δ a s = w260051 δ b t := by
  have h2 := congrArg δ h
  simp only [Derivation.leibniz, smul_eq_mul] at h2
  have h1 := congrArg (algebraMap A (FractionRing A)) h
  have h2' := congrArg (algebraMap A (FractionRing A)) h2
  simp only [map_mul, map_add] at h1 h2'
  unfold w260051
  rw [div_eq_div_iff (pow_ne_zero 2 (v117370 hs)) (pow_ne_zero 2 (v117370 ht))]
  linear_combination (algebraMap A (FractionRing A) s * algebraMap A (FractionRing A) t) * h2' -
    (algebraMap A (FractionRing A) t * algebraMap A (FractionRing A) (δ s) +
      algebraMap A (FractionRing A) s * algebraMap A (FractionRing A) (δ t)) * h1

def v973109 (δ : Derivation k A A) (z : FractionRing A) : FractionRing A :=
  w260051 δ (IsLocalization.sec (nonZeroDivisors A) z).1 (IsLocalization.sec (nonZeroDivisors A) z).2

theorem w995379 (δ : Derivation k A A) {a s : A} (hs : s ≠ 0) :
    v973109 δ (algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) s) = w260051 δ a s := by
  unfold v973109
  set p := IsLocalization.sec (nonZeroDivisors A)
    (algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) s)
  have hp : algebraMap A (FractionRing A) p.1 / algebraMap A (FractionRing A) p.2 =
      algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) s := by
    rw [← IsFractionRing.mk'_eq_div, IsLocalization.mk'_sec]
  have hp2 : (p.2 : A) ≠ 0 := nonZeroDivisors.coe_ne_zero p.2
  rw [div_eq_div_iff (v117370 hp2) (v117370 hs)] at hp
  apply w126592 δ hp2 hs
  apply IsFractionRing.injective A (FractionRing A)
  simpa only [map_mul] using hp

theorem w438074 (δ : Derivation k A A) (a : A) :
    v973109 δ (algebraMap A (FractionRing A) a) = algebraMap A (FractionRing A) (δ a) := by
  have h := w995379 δ (a := a) one_ne_zero
  rw [map_one, div_one] at h
  rw [h]
  simp [w260051]

theorem w357288 (δ : Derivation k A A) (x y : FractionRing A) :
    v973109 δ (x + y) = v973109 δ x + v973109 δ y := by
  obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective A x
  obtain ⟨b, t, ht, rfl⟩ := IsFractionRing.div_surjective A y
  rw [mem_nonZeroDivisors_iff_ne_zero] at hs ht
  have hs' := v117370 hs
  have ht' := v117370 ht
  have hsum : algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) s +
      algebraMap A (FractionRing A) b / algebraMap A (FractionRing A) t =
      algebraMap A (FractionRing A) (a * t + b * s) / algebraMap A (FractionRing A) (s * t) := by
    rw [map_add, map_mul, map_mul, map_mul]
    field_simp
  rw [hsum, w995379 δ (mul_ne_zero hs ht), w995379 δ hs, w995379 δ ht]
  unfold w260051
  simp only [Derivation.leibniz, map_add, smul_eq_mul, map_mul]
  field_simp
  ring

theorem w399593 (δ : Derivation k A A) (x y : FractionRing A) :
    v973109 δ (x * y) = x * v973109 δ y + y * v973109 δ x := by
  obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective A x
  obtain ⟨b, t, ht, rfl⟩ := IsFractionRing.div_surjective A y
  rw [mem_nonZeroDivisors_iff_ne_zero] at hs ht
  have hs' := v117370 hs
  have ht' := v117370 ht
  have w728137 : algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) s *
      (algebraMap A (FractionRing A) b / algebraMap A (FractionRing A) t) =
      algebraMap A (FractionRing A) (a * b) / algebraMap A (FractionRing A) (s * t) := by
    rw [map_mul, map_mul]
    field_simp
  rw [w728137, w995379 δ (mul_ne_zero hs ht), w995379 δ hs, w995379 δ ht]
  unfold w260051
  simp only [Derivation.leibniz, map_add, smul_eq_mul, map_mul]
  field_simp
  ring

theorem w850330 (δ : Derivation k A A) (c : k) (x : FractionRing A) :
    v973109 δ (c • x) = c • v973109 δ x := by
  rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply k A (FractionRing A), w399593,
    w438074, Derivation.map_algebraMap, map_zero, mul_zero, add_zero]

def w332556 (δ : Derivation k A A) : Derivation k (FractionRing A) (FractionRing A) :=
  Derivation.mk' { toFun := v973109 δ, map_add' := w357288 δ, map_smul' := w850330 δ }
    fun x y => by simpa only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul] using w399593 δ x y

theorem w613734 (δ : Derivation k A A) (a : A) :
    w332556 δ (algebraMap A (FractionRing A) a) = algebraMap A (FractionRing A) (δ a) :=
  w438074 δ a

end Fractions

section Tensor

variable {k K L : Type} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

def w318188 (D₁ : Derivation k L L) (D₂ : Derivation k K K) : L ⊗[k] K →ₗ[k] L ⊗[k] K :=
  TensorProduct.map (D₁ : L →ₗ[k] L) LinearMap.id + TensorProduct.map LinearMap.id (D₂ : K →ₗ[k] K)

theorem w753879 (D₁ : Derivation k L L) (D₂ : Derivation k K K) (x : L) (y : K) :
    w318188 D₁ D₂ (x ⊗ₜ y) = D₁ x ⊗ₜ y + x ⊗ₜ D₂ y := by
  simp [w318188]

theorem w256859 (D₁ : Derivation k L L) (D₂ : Derivation k K K) (u v : L ⊗[k] K) :
    w318188 D₁ D₂ (u * v) = u * w318188 D₁ D₂ v + v * w318188 D₁ D₂ u := by
  induction u using TensorProduct.inductionOn with
  | add u₁ w188269 h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]; ring
  | tmul x y =>
    induction v using TensorProduct.inductionOn with
    | add v₁ v₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]; ring
    | tmul x' y' =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, w753879, Derivation.leibniz, smul_eq_mul,
        mul_add, TensorProduct.tmul_add, TensorProduct.add_tmul]
      rw [mul_comm y' y, mul_comm x' x]
      abel

def w420129 (D₁ : Derivation k L L) (D₂ : Derivation k K K) : Derivation k (L ⊗[k] K) (L ⊗[k] K) :=
  Derivation.mk' (w318188 D₁ D₂) fun u v => by
    simpa only [smul_eq_mul] using w256859 D₁ D₂ u v

end Tensor

end w942564

open w942564 in
theorem w045288 : w942564 := by
  intro k K L _ _ _ _ _ _ D₁ D₂
  refine ⟨w332556 (w420129 D₁ D₂), fun c => ?_, fun f => ?_⟩
  · rw [w613734]
    simp [w420129, w753879]
  · rw [w613734]
    simp [w420129, w753879]

end w439130.w843312
