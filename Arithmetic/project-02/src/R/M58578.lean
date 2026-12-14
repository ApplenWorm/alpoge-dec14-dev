import Mathlib
import R.M88175
import R.M70167
import R.M17731

namespace w947660
namespace w165449

variable (k : Type*) [CommRing k] (ι : Type*) [DecidableEq ι]
  (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
  [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
  (S₁ : Type*) [CommRing S₁] [Algebra k S₁] [Algebra (MvPolynomial ι k) S₁]
  [IsScalarTower k (MvPolynomial ι k) S₁] [Algebra.FormallyEtale (MvPolynomial ι k) S₁]
  (φ : S →ₐ[k] S₁) (T : Finset ι) (s : ι)

theorem w565656
    (w660186 : ∀ i ∈ T, i ≠ s → φ (v724479 k ι S i) = v724479 k ι S₁ i * v724479 k ι S₁ s)
    (hs : φ (v724479 k ι S s) = v724479 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (v724479 k ι S i) = v724479 k ι S₁ i)
    (i : ι) (w941877 : i ∈ T) (his : i ≠ s) (f : S) :
    w175951 k ι S₁ i (φ f)
      = v724479 k ι S₁ s * φ (w175951 k ι S i f) := by
  let _ : Algebra S S₁ := φ.toRingHom.toAlgebra
  have : IsScalarTower k S S₁ := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    show algebraMap k S₁ x = φ (algebraMap k S x)
    exact (φ.commutes x).symm
  have w239453 : ∀ (a : S) (z : S₁), a • z = φ a * z := fun _ _ => rfl
  let L₁ : S →ₗ[k] S₁ := (w175951 k ι S₁ i).toLinearMap.comp φ.toLinearMap
  let L₂ : S →ₗ[k] S₁ :=
    (LinearMap.mulLeft k (v724479 k ι S₁ s)).comp
      (φ.toLinearMap.comp (w175951 k ι S i).toLinearMap)
  have h₁ : ∀ a b : S, L₁ (a * b) = a • L₁ b + b • L₁ a := by
    intro a b
    show w175951 k ι S₁ i (φ (a * b))
        = a • w175951 k ι S₁ i (φ b) + b • w175951 k ι S₁ i (φ a)
    simp only [w239453, map_mul, (w175951 k ι S₁ i).leibniz, smul_eq_mul]
  have h₂ : ∀ a b : S, L₂ (a * b) = a • L₂ b + b • L₂ a := by
    intro a b
    show v724479 k ι S₁ s * φ (w175951 k ι S i (a * b))
        = a • (v724479 k ι S₁ s * φ (w175951 k ι S i b))
          + b • (v724479 k ι S₁ s * φ (w175951 k ι S i a))
    simp only [w239453, (w175951 k ι S i).leibniz, smul_eq_mul, map_add, map_mul]
    ring
  have hD : Derivation.mk' L₁ h₁ = Derivation.mk' L₂ h₂ := by
    refine w754746 k ι S S₁ _ _ ?_
    intro j
    show w175951 k ι S₁ i (φ (v724479 k ι S j))
        = v724479 k ι S₁ s * φ (w175951 k ι S i (v724479 k ι S j))
    by_cases w415066 : j ∈ T
    · by_cases hjs : j = s
      · subst hjs
        rw [hs]
        simp only [w400839, if_neg his, map_zero, mul_zero]
      · rw [w660186 j w415066 hjs, (w175951 k ι S₁ i).leibniz]
        simp only [smul_eq_mul, w400839, if_neg his, mul_zero, zero_add]
        by_cases hij : i = j
        · simp [hij]
        · simp [hij]
    · rw [hout j w415066]
      have hij : i ≠ j := by rintro rfl; exact w415066 w941877
      simp only [w400839, if_neg hij, map_zero, mul_zero]
  exact DFunLike.congr_fun hD f

theorem w397233
    (w660186 : ∀ i ∈ T, i ≠ s → φ (v724479 k ι S i) = v724479 k ι S₁ i * v724479 k ι S₁ s)
    (hs : φ (v724479 k ι S s) = v724479 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (v724479 k ι S i) = v724479 k ι S₁ i)
    (w941848 : s ∈ T) (i : ι) (w941877 : i ∉ T) (f : S) :
    w175951 k ι S₁ i (φ f) = φ (w175951 k ι S i f) := by
  let _ : Algebra S S₁ := φ.toRingHom.toAlgebra
  have halg : ∀ x : S, algebraMap S S₁ x = φ x := fun x => rfl
  have : IsScalarTower k S S₁ :=
    IsScalarTower.of_algebraMap_eq fun x => by rw [halg]; exact (φ.commutes x).symm
  have w239453 : ∀ (a : S) (x : S₁), a • x = φ a * x := by
    intro a x
    rw [Algebra.smul_def, halg]
  have his : i ≠ s := fun h => w941877 (by rw [h]; exact w941848)
  have h₁ : ∀ a b : S,
      ((w175951 k ι S₁ i).toLinearMap.comp (φ.toLinearMap : S →ₗ[k] S₁)) (a * b)
        = a • ((w175951 k ι S₁ i).toLinearMap.comp (φ.toLinearMap : S →ₗ[k] S₁)) b
          + b • ((w175951 k ι S₁ i).toLinearMap.comp (φ.toLinearMap : S →ₗ[k] S₁)) a := by
    intro a b
    show w175951 k ι S₁ i (φ (a * b))
        = a • w175951 k ι S₁ i (φ b) + b • w175951 k ι S₁ i (φ a)
    rw [map_mul, Derivation.leibniz]
    simp only [w239453, smul_eq_mul]
  have h₂ : ∀ a b : S,
      ((φ.toLinearMap : S →ₗ[k] S₁).comp (w175951 k ι S i).toLinearMap) (a * b)
        = a • ((φ.toLinearMap : S →ₗ[k] S₁).comp (w175951 k ι S i).toLinearMap) b
          + b • ((φ.toLinearMap : S →ₗ[k] S₁).comp (w175951 k ι S i).toLinearMap) a := by
    intro a b
    show φ (w175951 k ι S i (a * b))
        = a • φ (w175951 k ι S i b) + b • φ (w175951 k ι S i a)
    rw [Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul, w239453]
  have key :
      Derivation.mk' ((w175951 k ι S₁ i).toLinearMap.comp (φ.toLinearMap : S →ₗ[k] S₁)) h₁
        = Derivation.mk' ((φ.toLinearMap : S →ₗ[k] S₁).comp
            (w175951 k ι S i).toLinearMap) h₂ := by
    refine w754746 k ι S S₁ _ _ ?_
    intro j
    show w175951 k ι S₁ i (φ (v724479 k ι S j)) = φ (w175951 k ι S i (v724479 k ι S j))
    by_cases hj : j ∈ T
    · by_cases hjs : j = s
      · rw [hjs, hs, w484034 k ι S₁ i s his,
          w484034 k ι S i s his, map_zero]
      · have hij : i ≠ j := fun h => w941877 (by rw [h]; exact hj)
        rw [w660186 j hj hjs, Derivation.leibniz, w484034 k ι S₁ i s his,
          w484034 k ι S₁ i j hij, w484034 k ι S i j hij,
          smul_zero, smul_zero, add_zero, map_zero]
    · rw [hout j hj, w400839, w400839]
      split_ifs with h
      · exact (map_one φ).symm
      · exact (map_zero φ).symm
  exact DFunLike.congr_fun key f

theorem w011175
    (w660186 : ∀ i ∈ T, i ≠ s → φ (v724479 k ι S i) = v724479 k ι S₁ i * v724479 k ι S₁ s)
    (hs : φ (v724479 k ι S s) = v724479 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (v724479 k ι S i) = v724479 k ι S₁ i)
    (w941848 : s ∈ T) (f : S) :
    v724479 k ι S₁ s * w175951 k ι S₁ s (φ f)
      = φ (∑ i ∈ T, v724479 k ι S i * w175951 k ι S i f) := by
  let _ : Algebra S S₁ := φ.toRingHom.toAlgebra
  have : IsScalarTower k S S₁ :=
    IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  have w239453 : ∀ (a : S) (z : S₁), a • z = φ a * z := fun a z => Algebra.smul_def a z
  have w668308 : ∀ x y : S,
      (∑ i ∈ T, v724479 k ι S i * w175951 k ι S i (x + y))
        = (∑ i ∈ T, v724479 k ι S i * w175951 k ι S i x)
          + (∑ i ∈ T, v724479 k ι S i * w175951 k ι S i y) := by
    intro x y
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, mul_add]
  have w279553 : ∀ (c : k) (x : S),
      (∑ i ∈ T, v724479 k ι S i * w175951 k ι S i (c • x))
        = c • (∑ i ∈ T, v724479 k ι S i * w175951 k ι S i x) := by
    intro c x
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.map_smul, mul_smul_comm]
  have w325936 : ∀ a b : S,
      (∑ i ∈ T, v724479 k ι S i * w175951 k ι S i (a * b))
        = a * (∑ i ∈ T, v724479 k ι S i * w175951 k ι S i b)
          + b * (∑ i ∈ T, v724479 k ι S i * w175951 k ι S i a) := by
    intro a b
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  let L₁ : S →ₗ[k] S₁ :=
    { toFun := fun x => v724479 k ι S₁ s * w175951 k ι S₁ s (φ x)
      map_add' := by
        intro x y
        show v724479 k ι S₁ s * w175951 k ι S₁ s (φ (x + y))
          = v724479 k ι S₁ s * w175951 k ι S₁ s (φ x)
            + v724479 k ι S₁ s * w175951 k ι S₁ s (φ y)
        rw [map_add, map_add, mul_add]
      map_smul' := by
        intro c x
        show v724479 k ι S₁ s * w175951 k ι S₁ s (φ (c • x))
          = c • (v724479 k ι S₁ s * w175951 k ι S₁ s (φ x))
        rw [map_smul, Derivation.map_smul, mul_smul_comm] }
  let L₂ : S →ₗ[k] S₁ :=
    { toFun := fun x => φ (∑ i ∈ T, v724479 k ι S i * w175951 k ι S i x)
      map_add' := by
        intro x y
        show φ (∑ i ∈ T, v724479 k ι S i * w175951 k ι S i (x + y))
          = φ (∑ i ∈ T, v724479 k ι S i * w175951 k ι S i x)
            + φ (∑ i ∈ T, v724479 k ι S i * w175951 k ι S i y)
        rw [w668308, map_add]
      map_smul' := by
        intro c x
        show φ (∑ i ∈ T, v724479 k ι S i * w175951 k ι S i (c • x))
          = c • φ (∑ i ∈ T, v724479 k ι S i * w175951 k ι S i x)
        rw [w279553, map_smul] }
  have w302053 : ∀ a b : S, L₁ (a * b) = a • L₁ b + b • L₁ a := by
    intro a b
    show v724479 k ι S₁ s * w175951 k ι S₁ s (φ (a * b))
      = a • (v724479 k ι S₁ s * w175951 k ι S₁ s (φ b))
        + b • (v724479 k ι S₁ s * w175951 k ι S₁ s (φ a))
    rw [map_mul, Derivation.leibniz, w239453 a, w239453 b]
    simp only [smul_eq_mul]
    ring
  have w107292 : ∀ a b : S, L₂ (a * b) = a • L₂ b + b • L₂ a := by
    intro a b
    show φ (∑ i ∈ T, v724479 k ι S i * w175951 k ι S i (a * b))
      = a • φ (∑ i ∈ T, v724479 k ι S i * w175951 k ι S i b)
        + b • φ (∑ i ∈ T, v724479 k ι S i * w175951 k ι S i a)
    rw [w325936, map_add, map_mul, map_mul, w239453 a, w239453 b]
  have hD : Derivation.mk' L₁ w302053 = Derivation.mk' L₂ w107292 := by
    refine w754746 k ι S S₁ _ _ fun j => ?_
    show v724479 k ι S₁ s * w175951 k ι S₁ s (φ (v724479 k ι S j))
      = φ (∑ i ∈ T, v724479 k ι S i * w175951 k ι S i (v724479 k ι S j))
    have hsum : (∑ i ∈ T, v724479 k ι S i * w175951 k ι S i (v724479 k ι S j))
        = if j ∈ T then v724479 k ι S j else 0 := by
      have w220495 : ∀ i ∈ T, v724479 k ι S i * w175951 k ι S i (v724479 k ι S j)
          = if i = j then v724479 k ι S j else 0 := by
        intro i _
        rw [w400839]
        by_cases h : i = j
        · subst h
          simp
        · simp [h]
      rw [Finset.sum_congr rfl w220495]
      by_cases hj : j ∈ T
      · rw [Finset.sum_eq_single j]
        · simp [hj]
        · intro i _ hij
          rw [if_neg hij]
        · intro h
          exact absurd hj h
      · rw [if_neg hj]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hij : i ≠ j := by
          rintro rfl
          exact hj hi
        rw [if_neg hij]
    rw [hsum]
    by_cases hjs : j = s
    · subst hjs
      rw [hs, if_pos w941848, hs, w486789, mul_one]
    · by_cases w415066 : j ∈ T
      · have h1 : w175951 k ι S₁ s (v724479 k ι S₁ s) = 1 :=
          w486789 k ι S₁ s
        have h2 : w175951 k ι S₁ s (v724479 k ι S₁ j) = 0 :=
          w484034 k ι S₁ s j (Ne.symm hjs)
        rw [if_pos w415066, w660186 j w415066 hjs, Derivation.leibniz, h1, h2]
        simp only [smul_eq_mul]
        ring
      · have w713276 : s ≠ j := by
          rintro rfl
          exact w415066 w941848
        rw [if_neg w415066, map_zero, hout j w415066,
          w484034 k ι S₁ s j w713276, mul_zero]
  exact DFunLike.congr_fun hD f

theorem w179254
    (w660186 : ∀ i ∈ T, i ≠ s → φ (v724479 k ι S i) = v724479 k ι S₁ i * v724479 k ι S₁ s)
    (hs : φ (v724479 k ι S s) = v724479 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (v724479 k ι S i) = v724479 k ι S₁ i)
    (w941848 : s ∈ T) (f : S) :
    v724479 k ι S₁ s * w175951 k ι S₁ s (φ f)
      = φ (v724479 k ι S s * w175951 k ι S s f
          + ∑ i ∈ T.erase s, v724479 k ι S i * w175951 k ι S i f) := by
  rw [w011175 k ι S S₁ φ T s w660186 hs hout w941848 f]
  refine congrArg φ ?_
  exact (Finset.add_sum_erase T (fun i => v724479 k ι S i * w175951 k ι S i f) w941848).symm

theorem w266367
    (w660186 : ∀ i ∈ T, i ≠ s → φ (v724479 k ι S i) = v724479 k ι S₁ i * v724479 k ι S₁ s)
    (hs : φ (v724479 k ι S s) = v724479 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (v724479 k ι S i) = v724479 k ι S₁ i)
    (hnzd : v724479 k ι S₁ s ∈ nonZeroDivisors S₁)
    (i : ι) (w941877 : i ∈ T) (his : i ≠ s)
    (f : S) (g : S₁) (e : ℕ) (hfg : φ f = v724479 k ι S₁ s ^ (e + 1) * g) :
    φ (w175951 k ι S i f) = v724479 k ι S₁ s ^ e * w175951 k ι S₁ i g := by
  have h1 : w175951 k ι S₁ i (φ f)
      = v724479 k ι S₁ s * φ (w175951 k ι S i f) :=
    w565656 k ι S S₁ φ T s w660186 hs hout i w941877 his f
  have hy : w175951 k ι S₁ i (v724479 k ι S₁ s) = 0 :=
    w484034 k ι S₁ i s his
  have w462571 : w175951 k ι S₁ i (v724479 k ι S₁ s ^ (e + 1)) = 0 := by
    rw [Derivation.leibniz_pow, hy, smul_zero, smul_zero]
  rw [hfg, Derivation.leibniz, w462571, smul_zero, add_zero, smul_eq_mul] at h1
  have key : (φ (w175951 k ι S i f)
      - v724479 k ι S₁ s ^ e * w175951 k ι S₁ i g) * v724479 k ι S₁ s = 0 := by
    linear_combination -h1
  have h3 : φ (w175951 k ι S i f)
      - v724479 k ι S₁ s ^ e * w175951 k ι S₁ i g = 0 :=
    (mem_nonZeroDivisors_iff.mp hnzd).2 _ key
  linear_combination h3

theorem w096535
    (w660186 : ∀ i ∈ T, i ≠ s → φ (v724479 k ι S i) = v724479 k ι S₁ i * v724479 k ι S₁ s)
    (hs : φ (v724479 k ι S s) = v724479 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (v724479 k ι S i) = v724479 k ι S₁ i)
    (w941848 : s ∈ T) (i : ι) (w941877 : i ∉ T)
    (f : S) (g : S₁) (e : ℕ) (hfg : φ f = v724479 k ι S₁ s ^ (e + 1) * g) :
    φ (w175951 k ι S i f) = v724479 k ι S₁ s ^ (e + 1) * w175951 k ι S₁ i g := by
  have his : i ≠ s := fun h => w941877 (by rw [h]; exact w941848)
  have hz : w175951 k ι S₁ i (v724479 k ι S₁ s) = 0 :=
    w484034 k ι S₁ i s his
  have w462571 : w175951 k ι S₁ i (v724479 k ι S₁ s ^ (e + 1)) = 0 := by
    rw [Derivation.leibniz_pow, hz, smul_zero, smul_zero]
  rw [← w397233 k ι S S₁ φ T s w660186 hs hout w941848 i w941877 f, hfg,
    Derivation.leibniz, w462571, smul_zero, add_zero, smul_eq_mul]

theorem w891802
    (w660186 : ∀ i ∈ T, i ≠ s → φ (v724479 k ι S i) = v724479 k ι S₁ i * v724479 k ι S₁ s)
    (hs : φ (v724479 k ι S s) = v724479 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (v724479 k ι S i) = v724479 k ι S₁ i)
    (w941848 : s ∈ T) (hnzd : v724479 k ι S₁ s ∈ nonZeroDivisors S₁)
    (f : S) (g : S₁) (e : ℕ) (hfg : φ f = v724479 k ι S₁ s ^ (e + 1) * g) :
    φ (w175951 k ι S s f)
      = v724479 k ι S₁ s ^ e
        * (v724479 k ι S₁ s * w175951 k ι S₁ s g + ((e + 1 : ℕ) : S₁) * g
            - ∑ i ∈ T.erase s, v724479 k ι S₁ i * w175951 k ι S₁ i g) := by
  have w462571 : w175951 k ι S₁ s (v724479 k ι S₁ s ^ (e + 1))
      = ((e + 1 : ℕ) : S₁) * v724479 k ι S₁ s ^ e := by
    rw [Derivation.leibniz_pow, w486789, Nat.add_sub_cancel]
    simp only [smul_eq_mul, mul_one, nsmul_eq_mul]
  have h2 : w175951 k ι S₁ s (φ f)
      = v724479 k ι S₁ s ^ (e + 1) * w175951 k ι S₁ s g
        + ((e + 1 : ℕ) : S₁) * v724479 k ι S₁ s ^ e * g := by
    rw [hfg, Derivation.leibniz, w462571]
    simp only [smul_eq_mul]
    ring
  have w182475 : ∑ i ∈ T.erase s, φ (v724479 k ι S i * w175951 k ι S i f)
      = v724479 k ι S₁ s ^ (e + 1)
        * ∑ i ∈ T.erase s, v724479 k ι S₁ i * w175951 k ι S₁ i g := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have w941877 : i ∈ T := Finset.mem_of_mem_erase hi
    have his : i ≠ s := Finset.ne_of_mem_erase hi
    rw [map_mul, w660186 i w941877 his,
      w266367 k ι S S₁ φ T s w660186 hs hout hnzd i w941877 his f g e hfg]
    ring
  have h1 : v724479 k ι S₁ s * w175951 k ι S₁ s (φ f)
      = v724479 k ι S₁ s * φ (w175951 k ι S s f)
        + v724479 k ι S₁ s ^ (e + 1)
          * ∑ i ∈ T.erase s, v724479 k ι S₁ i * w175951 k ι S₁ i g := by
    rw [w179254 k ι S S₁ φ T s w660186 hs hout w941848 f, map_add, map_mul, hs, map_sum, w182475]
  rw [h2] at h1
  have h0 : (φ (w175951 k ι S s f)
      - v724479 k ι S₁ s ^ e
        * (v724479 k ι S₁ s * w175951 k ι S₁ s g + ((e + 1 : ℕ) : S₁) * g
            - ∑ i ∈ T.erase s, v724479 k ι S₁ i * w175951 k ι S₁ i g))
      * v724479 k ι S₁ s = 0 := by
    linear_combination -h1
  have h3 := (mem_nonZeroDivisors_iff.mp hnzd).2 _ h0
  linear_combination h3

private theorem w007184 {R : Type*} [CommRing R] (a : R) (I : Ideal R)
    {g : R} (hg : g ∈ I) : a * g ∈ Ideal.span ({a} : Set R) * I :=
  Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton_iff.mpr rfl)) hg

private theorem w562978 {k : Type*} [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] {ι : Type*} (t : Finset ι) (c : ι → S) (D : ι → Derivation k S S) (x : S) :
    (∑ i ∈ t, c i • D i) x = ∑ i ∈ t, c i * D i x := by
  refine Finset.cons_induction_on t ?_ ?_
  · simp
  · intro a u ha ih
    rw [Finset.sum_cons, Finset.sum_cons]
    simp [ih]

theorem w970117 [Fintype ι]
    (w660186 : ∀ i ∈ T, i ≠ s → φ (v724479 k ι S i) = v724479 k ι S₁ i * v724479 k ι S₁ s)
    (hs : φ (v724479 k ι S s) = v724479 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (v724479 k ι S i) = v724479 k ι S₁ i)
    (w941848 : s ∈ T) (hnzd : v724479 k ι S₁ s ∈ nonZeroDivisors S₁)
    (J : Ideal S) (J₁ : Ideal S₁) (m : ℕ) (hm : 1 ≤ m)
    (w513829 : Ideal.map φ J ≤ Ideal.span {v724479 k ι S₁ s ^ m} * J₁) :
    Ideal.map φ (w516337 k J)
      ≤ Ideal.span {v724479 k ι S₁ s ^ (m - 1)} * w516337 k J₁ := by
  obtain ⟨e, rfl⟩ : ∃ e : ℕ, m = e + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hmem : ∀ x ∈ J, ∃ g ∈ J₁, φ x = v724479 k ι S₁ s ^ (e + 1) * g := by
    intro x hx
    obtain ⟨g, hg, hgx⟩ := Ideal.mem_span_singleton_mul.1 (w513829 (Ideal.mem_map_of_mem φ hx))
    exact ⟨g, hg, hgx.symm⟩
  have w036682 : ∀ x ∈ J, ∀ i : ι,
      φ (w175951 k ι S i x) ∈ Ideal.span {v724479 k ι S₁ s ^ e} * w516337 k J₁ := by
    intro x hx i
    obtain ⟨g, hg, hgx⟩ := hmem x hx
    by_cases w941877 : i ∈ T
    · by_cases his : i = s
      · have w751357 : v724479 k ι S₁ s * w175951 k ι S₁ s g + ((e + 1 : ℕ) : S₁) * g
            - ∑ j ∈ T.erase s, v724479 k ι S₁ j * w175951 k ι S₁ j g
              ∈ w516337 k J₁ := by
          refine sub_mem (add_mem ?_ ?_) ?_
          · exact Ideal.mul_mem_left _ _
              (w441353 k J₁ (w175951 k ι S₁ s) hg)
          · exact Ideal.mul_mem_left _ _ (w359464 k J₁ hg)
          · refine sum_mem fun j _ => ?_
            exact Ideal.mul_mem_left _ _
              (w441353 k J₁ (w175951 k ι S₁ j) hg)
        rw [his, w891802 k ι S S₁ φ T s w660186 hs hout w941848 hnzd x g e hgx]
        exact w007184 _ _ w751357
      · rw [w266367 k ι S S₁ φ T s w660186 hs hout hnzd i w941877 his x g e hgx]
        exact w007184 _ _
          (w441353 k J₁ (w175951 k ι S₁ i) hg)
    · rw [w096535 k ι S S₁ φ T s w660186 hs hout w941848 i w941877 x g e hgx,
        pow_succ, mul_assoc]
      exact w007184 _ _
        (Ideal.mul_mem_left _ _
          (w441353 k J₁ (w175951 k ι S₁ i) hg))
  rw [Ideal.map_le_iff_le_comap, w965287]
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨g, hg, hgx⟩ := hmem x hx
    refine Ideal.mem_comap.mpr ?_
    rw [hgx, pow_succ, mul_assoc]
    exact w007184 _ _
      (Ideal.mul_mem_left _ _ (w359464 k J₁ hg))
  · intro D x hx
    refine Ideal.mem_comap.mpr ?_
    have h1 : D x = (∑ i : ι, D (v724479 k ι S i) • w175951 k ι S i) x :=
      congrArg (fun E : Derivation k S S => E x) (w128283 k ι S D)
    have w252782 : D x = ∑ i : ι, D (v724479 k ι S i) * w175951 k ι S i x := by
      rw [h1]
      exact w562978 Finset.univ (fun i => D (v724479 k ι S i))
        (fun i => w175951 k ι S i) x
    rw [w252782, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_mul]
    exact Ideal.mul_mem_left _ _ (w036682 x hx i)

theorem w077314 [Fintype ι]
    (w660186 : ∀ i ∈ T, i ≠ s → φ (v724479 k ι S i) = v724479 k ι S₁ i * v724479 k ι S₁ s)
    (hs : φ (v724479 k ι S s) = v724479 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (v724479 k ι S i) = v724479 k ι S₁ i)
    (w941848 : s ∈ T) (hnzd : v724479 k ι S₁ s ∈ nonZeroDivisors S₁)
    (J : Ideal S) (J₁ : Ideal S₁) (m : ℕ)
    (w513829 : Ideal.map φ J ≤ Ideal.span {v724479 k ι S₁ s ^ m} * J₁)
    (j : ℕ) (hj : j ≤ m) :
    Ideal.map φ (w307510 k j J)
      ≤ Ideal.span {v724479 k ι S₁ s ^ (m - j)} * w307510 k j J₁ := by
  have key : ∀ r : ℕ, r ≤ m → Ideal.map φ (w307510 k r J)
      ≤ Ideal.span {v724479 k ι S₁ s ^ (m - r)} * w307510 k r J₁ := by
    intro r
    induction r with
    | zero =>
        intro _
        rw [w677239 k J, w677239 k J₁, Nat.sub_zero]
        exact w513829
    | succ r ih =>
        intro hr
        have hrm : r ≤ m := Nat.le_of_succ_le hr
        have h1 : 1 ≤ m - r := by omega
        have w424931 := w970117 k ι S S₁ φ T s w660186 hs hout w941848 hnzd
          (w307510 k r J) (w307510 k r J₁) (m - r) h1 (ih hrm)
        have hmm : m - r - 1 = m - (r + 1) := by omega
        rw [hmm] at w424931
        rw [w280806 k r J, w280806 k r J₁]
        exact w424931
  exact key j hj

end w165449
end w947660
