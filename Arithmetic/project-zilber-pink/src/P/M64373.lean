module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

def v089970 {R : Type} [CommRing R] (W : Type u) [AddCommGroup W] [Module R W] {ι κ : Type} [Fintype ι]
    (t : Matrix κ ι R) : (ι → W) →ₗ[R] (κ → W) where
  toFun x k := ∑ i, t k i • x i
  map_add' x y := by ext k; simp [Finset.sum_add_distrib]
  map_smul' c x := by ext k; simp [Finset.smul_sum, smul_comm c]
def w530411 {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ : Type}
    (A : Submodule R (ι → W)) (B : Submodule R (κ → W)) : Submodule R (ι ⊕ κ → W) :=
  A.comap (LinearMap.funLeft R W Sum.inl) ⊓ B.comap (LinearMap.funLeft R W Sum.inr)

section Calculus
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ μ ι' κ' : Type}

theorem w830422 [Fintype ι] (t : Matrix κ ι R) (x : ι → W) (k : κ) :
    v089970 W t x k = ∑ i, t k i • x i := rfl
theorem w108821 [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) :
    v089970 W (s * t) = v089970 W s ∘ₗ v089970 W t := by
  ext x k
  simp only [w830422, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul,
    LinearMap.comp_apply]
  exact Finset.sum_comm
theorem w240270 [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) :
    v089970 W s (v089970 W t x) = v089970 W (s * t) x := by
  rw [w108821]; rfl
@[simp] theorem w115685 [Fintype ι] [DecidableEq ι] :
    v089970 W (1 : Matrix ι ι R) = LinearMap.id := by
  ext x k; simp [w830422, Matrix.one_apply]
@[simp] theorem w603256 [Fintype ι] : v089970 W (0 : Matrix κ ι R) = 0 := by
  ext x k; simp [w830422]
theorem w515163 [Fintype ι] (s t : Matrix κ ι R) : v089970 W (s + t) = v089970 W s + v089970 W t := by
  ext x k; simp [w830422, add_smul, Finset.sum_add_distrib]
theorem w573010 [Fintype ι] (t : Matrix κ ι R) : v089970 W (-t) = -v089970 W t := by
  ext x k; simp [w830422, neg_smul]
theorem w457175 [Fintype ι] (s t : Matrix κ ι R) : v089970 W (s - t) = v089970 W s - v089970 W t := by
  ext x k; simp [w830422, sub_smul]
theorem w064716 [Fintype ι] (c : R) (t : Matrix κ ι R) : v089970 W (c • t) = c • v089970 W t := by
  ext x k; simp [w830422, mul_smul, Finset.smul_sum]
theorem w237600 [Fintype ι] (x : ι → W) : v089970 W (0 : Matrix κ ι R) x = 0 := by
  simp
theorem w228837 [Fintype ι] (s t : Matrix κ ι R) (x : ι → W) :
    v089970 W (s + t) x = v089970 W s x + v089970 W t x := by
  rw [w515163]; rfl
theorem w680580 [Fintype ι] (t : Matrix κ ι R) (x : ι → W) : v089970 W (-t) x = -v089970 W t x := by
  rw [w573010]; rfl
theorem w234840 [Fintype ι] (s t : Matrix κ ι R) (x : ι → W) :
    v089970 W (s - t) x = v089970 W s x - v089970 W t x := by
  rw [w457175]; rfl
theorem w744018 [Fintype ι] (c : R) (t : Matrix κ ι R) (x : ι → W) :
    v089970 W (c • t) x = c • v089970 W t x := by
  rw [w064716]; rfl
theorem v834731 [Fintype ι] [DecidableEq ι] (x : ι → W) : v089970 W (1 : Matrix ι ι R) x = x := by
  simp
theorem w963817 [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) :
    v089970 W (s * t) x = v089970 W s (v089970 W t x) := by
  rw [w108821]; rfl
theorem w668979 [Fintype ι] (s : Matrix κ ι R) (t : Matrix κ' ι R) (x : ι → W) :
    v089970 W (Matrix.fromRows s t) x = Sum.elim (v089970 W s x) (v089970 W t x) := by
  funext k; cases k <;> simp [w830422]
theorem w015096 [Fintype ι] [Fintype ι'] (s : Matrix κ ι R) (t : Matrix κ ι' R)
    (x : ι ⊕ ι' → W) :
    v089970 W (Matrix.fromCols s t) x = v089970 W s (fun i => x (.inl i)) +
      v089970 W t fun k => x (.inr k) := by
  funext k; simp [w830422, Fintype.sum_sum_type]
theorem w458368 [Fintype ι] [Fintype ι'] (a : Matrix κ ι R) (b : Matrix κ ι' R)
    (c : Matrix κ' ι R)
    (d : Matrix κ' ι' R) (x : ι ⊕ ι' → W) : v089970 W (Matrix.fromBlocks a b c d) x =
      Sum.elim (v089970 W a (fun i => x (.inl i)) + v089970 W b fun k => x (.inr k))
        (v089970 W c (fun i => x (.inl i)) + v089970 W d fun k => x (.inr k)) := by
  funext k; cases k <;> simp [w830422, Fintype.sum_sum_type]
theorem w041254 [Fintype ι] [Fintype ι'] (t : Matrix κ ι R) (f : κ' → κ) (e : ι' ≃ ι)
    (x : ι' → W) :
    v089970 W (t.submatrix f e) x = v089970 W t (x ∘ e.symm) ∘ f := by
  funext k
  exact Fintype.sum_equiv e _ _ fun i => by simp
open Classical in
def w996693 (R : Type) [CommRing R] (f : κ → ι) : Matrix κ ι R := fun k i => if i = f k then 1 else 0
@[simp] theorem w747602 [Fintype ι] (f : κ → ι) : v089970 W (w996693 R f) = LinearMap.funLeft R W f := by
  ext x k
  simp [w830422, w996693]
  exact (Finset.sum_eq_single (f k) (fun i _ h => if_neg h) (by simp)).trans (if_pos rfl)
theorem w491894 [Fintype ι] (f : κ → ι) (x : ι → W) : v089970 W (w996693 R f) x = x ∘ f := by
  rw [w747602]; rfl
theorem w970506 [Fintype κ] (g : μ → κ) (f : κ → ι) : w996693 R g * w996693 R f = w996693 R (f ∘ g) := by
  ext k i
  simp only [w996693, Matrix.mul_apply, ite_mul, one_mul, zero_mul]
  exact (Finset.sum_eq_single (g k) (fun j _ h => if_neg h) (by simp)).trans (if_pos rfl)
theorem w382120 [DecidableEq ι] : w996693 R (id : ι → ι) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [w996693]
  · simp [w996693, Matrix.one_apply, h, Ne.symm h]
theorem w973575 {S : Type} [CommRing S] (φ : R →+* S) (f : κ → ι) : (w996693 R f).map φ = w996693 S f := by
  ext k i; by_cases h : i = f k <;> simp [w996693, h]
theorem w925925 {A : Submodule R (ι → W)} {B : Submodule R (κ → W)} {x : ι ⊕ κ → W} :
    x ∈ w530411 A B ↔ (fun i => x (.inl i)) ∈ A ∧ (fun k => x (.inr k)) ∈ B := Iff.rfl
end Calculus

end w357961
