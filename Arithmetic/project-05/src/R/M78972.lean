import Mathlib
import R.M88175
import R.M70167
import R.M17731

namespace w947660
namespace w773352

open w165449

private theorem w362688 {k : Type*} [CommRing k] {ι : Type*} [Finite ι]
    {S : Type*} [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
    [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
    (X : Set S) (K : Ideal S)
    (h : ∀ i : ι, ∀ x ∈ X, w175951 k ι S i x ∈ K)
    (D : Derivation k S S) {x : S} (hx : x ∈ X) : D x ∈ K := by
  classical
  let N : Submodule S (Derivation k S S) :=
    { carrier := {D : Derivation k S S | ∀ y ∈ X, D y ∈ K}
      add_mem' := by
        intro a b ha hb
        show ∀ y ∈ X, (a + b) y ∈ K
        intro y hy
        have hab : (a + b) y = a y + b y := rfl
        rw [hab]
        exact Ideal.add_mem K (ha y hy) (hb y hy)
      zero_mem' := by
        show ∀ y ∈ X, (0 : Derivation k S S) y ∈ K
        intro y _
        have h0 : (0 : Derivation k S S) y = 0 := rfl
        rw [h0]
        exact Ideal.zero_mem K
      smul_mem' := by
        intro c a ha
        show ∀ y ∈ X, (c • a) y ∈ K
        intro y hy
        have hc : (c • a) y = c * a y := rfl
        rw [hc]
        exact Ideal.mul_mem_left K _ (ha y hy) }
  have w477261 : (⊤ : Submodule S (Derivation k S S)) ≤ N := by
    rw [← w515702 k ι S, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact h i
  have hDN : D ∈ N := w477261 Submodule.mem_top
  exact hDN x hx

section

variable (k : Type*) [CommRing k] (L : Type*) [CommRing L] [Algebra k L]
  (ι : Type*) [DecidableEq ι]
  (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
  [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
  (S' : Type*) [CommRing S'] [Algebra L S'] [Algebra (MvPolynomial ι L) S']
  [IsScalarTower L (MvPolynomial ι L) S'] [Algebra.FormallyEtale (MvPolynomial ι L) S']
  [Algebra k S'] [IsScalarTower k L S']

theorem w031085 (φ : S →ₐ[k] S')
    (hφ : ∀ i : ι, φ (v724479 k ι S i) = v724479 L ι S' i) (i : ι) (f : S) :
    w175951 L ι S' i (φ f) = φ (w175951 k ι S i f) := by
  let _ : Algebra S S' := φ.toRingHom.toAlgebra
  have w102971 : IsScalarTower k S S' := IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  have w239453 : ∀ (s : S) (x : S'), s • x = φ s * x := fun _ _ => rfl
  have w398631 : ∀ (c : k) (x : S), φ (c • x) = c • φ x := by
    intro c x
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, φ.commutes]
  have hcomp : ∀ (c : k) (y : S'), c • y = (algebraMap k L c) • y := by
    intro c y
    rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply k L S']
  have w704588 : ∀ x y : S', w175951 L ι S' i (x + y)
      = w175951 L ι S' i x + w175951 L ι S' i y :=
    fun x y => (w175951 L ι S' i).toLinearMap.map_add x y
  have w268208 : ∀ x y : S, w175951 k ι S i (x + y)
      = w175951 k ι S i x + w175951 k ι S i y :=
    fun x y => (w175951 k ι S i).toLinearMap.map_add x y
  have w808078 : ∀ (c : L) (y : S'), w175951 L ι S' i (c • y) = c • w175951 L ι S' i y :=
    fun c y => (w175951 L ι S' i).toLinearMap.map_smul c y
  have w710136 : ∀ (c : k) (x : S), w175951 k ι S i (c • x) = c • w175951 k ι S i x :=
    fun c x => (w175951 k ι S i).toLinearMap.map_smul c x
  have w201542 : ∀ (c : k) (y : S'),
      w175951 L ι S' i (c • y) = c • w175951 L ι S' i y := by
    intro c y
    rw [hcomp c y, w808078, ← hcomp]
  let F₁ : S →ₗ[k] S' :=
    { toFun := fun s => w175951 L ι S' i (φ s)
      map_add' := by
        intro x y
        show w175951 L ι S' i (φ (x + y))
            = w175951 L ι S' i (φ x) + w175951 L ι S' i (φ y)
        rw [map_add, w704588]
      map_smul' := by
        intro c x
        show w175951 L ι S' i (φ (c • x)) = c • w175951 L ι S' i (φ x)
        rw [w398631, w201542] }
  let F₂ : S →ₗ[k] S' :=
    { toFun := fun s => φ (w175951 k ι S i s)
      map_add' := by
        intro x y
        show φ (w175951 k ι S i (x + y))
            = φ (w175951 k ι S i x) + φ (w175951 k ι S i y)
        rw [w268208, map_add]
      map_smul' := by
        intro c x
        show φ (w175951 k ι S i (c • x)) = c • φ (w175951 k ι S i x)
        rw [w710136, w398631] }
  let D₁ : Derivation k S S' := Derivation.mk' F₁ (by
    intro a b
    show w175951 L ι S' i (φ (a * b))
        = a • w175951 L ι S' i (φ b) + b • w175951 L ι S' i (φ a)
    rw [map_mul, (w175951 L ι S' i).leibniz]
    simp only [w239453, smul_eq_mul])
  let D₂ : Derivation k S S' := Derivation.mk' F₂ (by
    intro a b
    show φ (w175951 k ι S i (a * b))
        = a • φ (w175951 k ι S i b) + b • φ (w175951 k ι S i a)
    rw [(w175951 k ι S i).leibniz]
    simp only [w239453, smul_eq_mul, map_add, map_mul])
  have w160903 : ∀ j : ι, D₁ (v724479 k ι S j) = D₂ (v724479 k ι S j) := by
    intro j
    show w175951 L ι S' i (φ (v724479 k ι S j)) = φ (w175951 k ι S i (v724479 k ι S j))
    rw [hφ j, w400839, w400839]
    split_ifs with hij
    · exact (map_one φ).symm
    · exact (map_zero φ).symm
  have hD : D₁ = D₂ := w754746 k ι S S' D₁ D₂ w160903
  exact DFunLike.congr_fun hD f

theorem w590033 [Fintype ι] (φ : S →ₐ[k] S')
    (hφ : ∀ i : ι, φ (v724479 k ι S i) = v724479 L ι S' i) (J : Ideal S) :
    Ideal.map φ (w516337 k J) ≤ w516337 L (Ideal.map φ J) := by
  rw [Ideal.map_le_iff_le_comap, w965287]
  constructor
  · intro y hy
    rw [Ideal.mem_comap]
    exact w359464 L (Ideal.map φ J) (Ideal.mem_map_of_mem φ hy)
  · intro D x hx
    have key : ∀ i : ι, ∀ y ∈ (J : Set S),
        w175951 k ι S i y ∈ Ideal.comap φ (w516337 L (Ideal.map φ J)) := by
      intro i y hy
      rw [Ideal.mem_comap,
        ← w031085 (k := k) (L := L) (ι := ι) (S := S) (S' := S') φ hφ i y]
      exact w441353 L (Ideal.map φ J) (w175951 L ι S' i)
        (Ideal.mem_map_of_mem φ (show y ∈ J from hy))
    exact w362688 (ι := ι) (J : Set S)
      (Ideal.comap φ (w516337 L (Ideal.map φ J))) key D (show x ∈ (J : Set S) from hx)

theorem w753069 (φ : S →ₐ[k] S')
    (hφ : ∀ i : ι, φ (v724479 k ι S i) = v724479 L ι S' i) (i : ι) (J : Ideal S)
    {g : S'} (hg : g ∈ Ideal.map φ J) :
    w175951 L ι S' i g ∈ Ideal.map φ (w516337 k J) := by
  have hle : Ideal.map φ J ≤ Ideal.span (⇑φ '' (J : Set S)) := by
    rw [Ideal.map_le_iff_le_comap]
    intro y hy
    rw [Ideal.mem_comap]
    exact Ideal.subset_span ⟨y, hy, rfl⟩
  have w232560 : Ideal.span (⇑φ '' (J : Set S)) ≤ Ideal.map φ (w516337 k J) := by
    rw [Ideal.span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact Ideal.mem_map_of_mem φ (w359464 k J (show y ∈ J from hy))
  have hD : ∀ z ∈ (⇑φ '' (J : Set S)),
      w175951 L ι S' i z ∈ Ideal.map φ (w516337 k J) := by
    rintro _ ⟨y, hy, rfl⟩
    rw [w031085 (k := k) (L := L) (ι := ι) (S := S) (S' := S') φ hφ i y]
    exact Ideal.mem_map_of_mem φ
      (w441353 k J (w175951 k ι S i) (show y ∈ J from hy))
  exact w958088 (w175951 L ι S' i) w232560 hD (hle hg)

theorem w801900 [Fintype ι] (φ : S →ₐ[k] S')
    (hφ : ∀ i : ι, φ (v724479 k ι S i) = v724479 L ι S' i) (J : Ideal S) :
    w516337 L (Ideal.map φ J) ≤ Ideal.map φ (w516337 k J) := by
  rw [w965287]
  refine ⟨Ideal.map_mono (w359464 k J), ?_⟩
  intro D g hg
  have key : ∀ i : ι, ∀ y ∈ ((Ideal.map φ J : Ideal S') : Set S'),
      w175951 L ι S' i y ∈ Ideal.map φ (w516337 k J) := by
    intro i y hy
    exact w753069 (k := k) (L := L) (ι := ι) (S := S) (S' := S')
      φ hφ i J (show y ∈ Ideal.map φ J from hy)
  exact w362688 (ι := ι) ((Ideal.map φ J : Ideal S') : Set S')
    (Ideal.map φ (w516337 k J)) key D
    (show g ∈ ((Ideal.map φ J : Ideal S') : Set S') from hg)

theorem w384845 [Fintype ι] (φ : S →ₐ[k] S')
    (hφ : ∀ i : ι, φ (v724479 k ι S i) = v724479 L ι S' i) (J : Ideal S) :
    Ideal.map φ (w516337 k J) = w516337 L (Ideal.map φ J) :=
  le_antisymm
    (w590033 (k := k) (L := L) (ι := ι) (S := S) (S' := S') φ hφ J)
    (w801900 (k := k) (L := L) (ι := ι) (S := S) (S' := S') φ hφ J)

theorem w528848 [Fintype ι] (φ : S →ₐ[k] S')
    (hφ : ∀ i : ι, φ (v724479 k ι S i) = v724479 L ι S' i) (r : ℕ) (J : Ideal S) :
    Ideal.map φ (w307510 k r J) = w307510 L r (Ideal.map φ J) := by
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [w280806, w280806, ← ih,
        w773352.w384845 (k := k) (L := L) (ι := ι) (S := S) (S' := S') φ hφ]

end

end w773352
end w947660
