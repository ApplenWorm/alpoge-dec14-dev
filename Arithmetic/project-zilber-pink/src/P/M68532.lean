import Mathlib
import P.M19799

set_option autoImplicit false

namespace w581521.w476069
open Matrix

variable {n : ℕ} (L : w148367 n)

theorem w229308 (R : Type) [CommRing R] (x : Fin n → R) (k j : Fin n) :
    ad L R x k j = ∑ i, x i * (L.c i k j : R) := by
  simp [ad, Matrix.sum_apply]

theorem w731312 (R : Type) [CommRing R] (x y : Fin n → R) : ad L R (x + y) = ad L R x + ad L R y := by
  ext k j; simp [w229308, add_mul, Finset.sum_add_distrib]

theorem w754895 (R : Type) [CommRing R] (a : R) (x : Fin n → R) : ad L R (a • x) = a • ad L R x := by
  ext k j; simp [w229308, Finset.mul_sum, mul_assoc]

theorem w274905 (x : Fin n → ℚ) : ad L ℚ x *ᵥ x = 0 := by
  funext k
  have h1 : (ad L ℚ x *ᵥ x) k = ∑ j, ∑ i, x i * x j * (L.c i k j : ℚ) := by
    simp only [mulVec, dotProduct, w229308, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have h2 : (∑ j, ∑ i, x i * x j * (L.c i k j : ℚ)) = -∑ j, ∑ i, x i * x j * (L.c i k j : ℚ) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [L.alt j i k]; push_cast; ring
  rw [h1, Pi.zero_apply]; linarith

theorem w653623 (i j : Fin n) :
    ((L.c i).map (Int.cast : ℤ → ℚ)) * ((L.c j).map (Int.cast : ℤ → ℚ)) -
      ((L.c j).map (Int.cast : ℤ → ℚ)) * ((L.c i).map (Int.cast : ℤ → ℚ)) =
      ∑ k, (L.c i k j : ℚ) • (L.c k).map (Int.cast : ℤ → ℚ) := by
  ext a b
  have h := congrFun (congrFun (L.jac i j) a) b
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply] at h ⊢
  exact_mod_cast h

theorem w115723 (x y : Fin n → ℚ) :
    ad L ℚ x * ad L ℚ y - ad L ℚ y * ad L ℚ x = ad L ℚ (ad L ℚ x *ᵥ y) := by
  have hx : ad L ℚ x = ∑ i, x i • (L.c i).map (Int.cast : ℤ → ℚ) := rfl
  have hy : ad L ℚ y = ∑ j, y j • (L.c j).map (Int.cast : ℤ → ℚ) := rfl
  have lhs : ad L ℚ x * ad L ℚ y - ad L ℚ y * ad L ℚ x =
      ∑ i, ∑ j, (x i * y j) • (((L.c i).map (Int.cast : ℤ → ℚ)) * ((L.c j).map (Int.cast : ℤ → ℚ)) -
      ((L.c j).map (Int.cast : ℤ → ℚ)) * ((L.c i).map (Int.cast : ℤ → ℚ))) := by
    rw [hx, hy, Finset.sum_mul, Finset.sum_mul]
    simp only [Finset.mul_sum, smul_mul_smul_comm, smul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm]
  rw [lhs]
  simp only [w653623, Finset.smul_sum, smul_smul]
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, w229308, mulVec, dotProduct, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]; enter [2, j]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.map_apply]; ring

theorem w855183 (x y z : Fin n → ℚ) : ad L ℚ (x + y) *ᵥ z = ad L ℚ x *ᵥ z + ad L ℚ y *ᵥ z := by
  rw [w731312, add_mulVec]

theorem w591377 (x y z : Fin n → ℚ) :
    ad L ℚ x *ᵥ (ad L ℚ y *ᵥ z) = ad L ℚ (ad L ℚ x *ᵥ y) *ᵥ z + ad L ℚ y *ᵥ (ad L ℚ x *ᵥ z) := by
  rw [← w115723, sub_mulVec, mulVec_mulVec, mulVec_mulVec]; abel

def w374715 (_L : w148367 n) : Type := Fin n → ℚ

instance : AddCommGroup (w374715 L) := inferInstanceAs (AddCommGroup (Fin n → ℚ))
instance : Module ℚ (w374715 L) := inferInstanceAs (Module ℚ (Fin n → ℚ))
instance : FiniteDimensional ℚ (w374715 L) := inferInstanceAs (FiniteDimensional ℚ (Fin n → ℚ))

instance : LieRing (w374715 L) where
  __ := (inferInstance : AddCommGroup (w374715 L))
  bracket x y := (ad L ℚ x *ᵥ y : Fin n → ℚ)
  add_lie x y z := w855183 L x y z
  lie_add x y z := mulVec_add (ad L ℚ x) (y : Fin n → ℚ) z
  lie_self x := w274905 L x
  leibniz_lie x y z := w591377 L x y z

instance : LieAlgebra ℚ (w374715 L) where
  lie_smul a x y := mulVec_smul (ad L ℚ x) a (y : Fin n → ℚ)

theorem w064088 (x y : w374715 L) : ⁅x, y⁆ = (ad L ℚ x *ᵥ (y : Fin n → ℚ) : Fin n → ℚ) := rfl

end w581521.w476069

namespace w581521.w476069
open Matrix

noncomputable section
variable {n : ℕ} (L : w148367 n)

theorem w257262 (x v : w374715 L) :
    LieModule.toEnd ℚ (w374715 L) (w374715 L) x v = (ad L ℚ x *ᵥ (v : Fin n → ℚ) : Fin n → ℚ) := rfl

def w524999 : Module.Basis (Fin n) ℚ (w374715 L) := Pi.basisFun ℚ (Fin n)

theorem w124686 (j : Fin n) : (w524999 L j : Fin n → ℚ) = Pi.single j 1 :=
  Pi.basisFun_apply ℚ (Fin n) j

theorem w606879 (v : w374715 L) (i : Fin n) : (w524999 L).repr v i = (v : Fin n → ℚ) i :=
  Pi.basisFun_repr ℚ (Fin n) v i

theorem w556508 (x : w374715 L) :
    LinearMap.toMatrix (w524999 L) (w524999 L) (LieModule.toEnd ℚ (w374715 L) (w374715 L) x) = ad L ℚ x := by
  ext i j
  rw [LinearMap.toMatrix_apply, w606879, w257262, w124686]
  simp [mulVec_single]

theorem w701875 (x y : w374715 L) :
    killingForm ℚ (w374715 L) x y = (ad L ℚ x * ad L ℚ y).trace := by
  rw [killingForm, LieModule.traceForm_apply_apply, LinearMap.trace_eq_matrix_trace ℚ (w524999 L),
    LinearMap.toMatrix_comp (w524999 L) (w524999 L) (w524999 L), w556508, w556508]

theorem w498461 (R : Type) [CommRing R] (j : Fin n) :
    ad L R (Pi.single j 1) = (L.c j).map (Int.cast : ℤ → R) := by
  ext a b
  simp [w229308, Pi.single_apply]

theorem w659447 (i j : Fin n) :
    w825663 L ℚ i j = ((L.c i).map (Int.cast : ℤ → ℚ) * (L.c j).map (Int.cast : ℤ → ℚ)).trace := by
  simp only [w825663, Matrix.of_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply]
  push_cast; rfl

theorem w572921 (x : w374715 L) (j : Fin n) :
    killingForm ℚ (w374715 L) x (w524999 L j) = ((x : Fin n → ℚ) ᵥ* w825663 L ℚ) j := by
  rw [w701875]
  have : ad L ℚ (w524999 L j : Fin n → ℚ) = (L.c j).map (Int.cast : ℤ → ℚ) := by
    rw [w124686, w498461]
  rw [this]
  simp only [vecMul, dotProduct, w659447]
  have hx : ad L ℚ x = ∑ i, (x : Fin n → ℚ) i • (L.c i).map (Int.cast : ℤ → ℚ) := rfl
  rw [hx, Finset.sum_mul, Matrix.trace_sum]
  simp [Matrix.trace_smul]

instance w096468 [Fact ((w825663 L ℚ).det ≠ 0)] : LieAlgebra.IsKilling ℚ (w374715 L) := by
  constructor
  rw [eq_bot_iff]
  intro x hx
  rw [LieIdeal.mem_killingCompl] at hx
  have w573381 : (x : Fin n → ℚ) ᵥ* w825663 L ℚ = 0 := by
    funext j
    rw [Pi.zero_apply, ← w572921]
    have h := hx (w524999 L j) (LieSubmodule.mem_top _)
    rwa [LieModule.traceForm_comm] at h
  have h0 : (x : Fin n → ℚ) = 0 := Matrix.eq_zero_of_vecMul_eq_zero (Fact.out) w573381
  rw [LieSubmodule.mem_bot]
  exact h0

end
end w581521.w476069

namespace w581521.w476069
open Matrix
noncomputable section
variable {n : ℕ} (L : w148367 n) (S : Set (Fin n))

structure w623978 : Prop where
  diag : ∀ i ∈ S, (L.c i).IsDiag
  iff : ∀ j, j ∈ S ↔ ∀ i ∈ S, L.c i j j = 0

def w165518 (j : Fin n) (x : Fin n → ℚ) : ℚ := ∑ i, x i * (L.c i j j : ℚ)

variable [Fact (w623978 L S)]

theorem w467296 {x : Fin n → ℚ} (hx : ∀ j ∉ S, x j = 0) (i : Fin n) {j p : Fin n} (hpj : j ≠ p) :
    x i * (L.c i j p : ℚ) = 0 := by
  by_cases hi : i ∈ S
  · rw [((Fact.out : w623978 L S).diag i hi) hpj]; simp
  · rw [hx i hi, zero_mul]

theorem w459486 (x v : Fin n → ℚ) (hx : ∀ j ∉ S, x j = 0) :
    ad L ℚ x *ᵥ v = fun j => w165518 L j x * v j := by
  funext j
  simp only [mulVec, dotProduct, w229308, w165518]
  rw [Finset.sum_eq_single j]
  · intro p _ hp
    rw [Finset.sum_mul]
    exact Finset.sum_eq_zero fun i _ => by rw [w467296 L S hx i (Ne.symm hp), zero_mul]
  · simp

theorem w437401 {x : Fin n → ℚ} (hx : ∀ j ∉ S, x j = 0) {j : Fin n} (hj : j ∈ S) : w165518 L j x = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i ∈ S
  · rw [((Fact.out : w623978 L S).iff j).1 hj i hi]; simp
  · rw [hx i hi, zero_mul]

theorem w405914 {i : Fin n} (j : Fin n) : w165518 L j (Pi.single i 1) = L.c i j j := by
  simp [w165518, Pi.single_apply]

def w948264 : LieSubalgebra ℚ (w374715 L) where
  carrier := {x | ∀ j ∉ S, (x : Fin n → ℚ) j = 0}
  add_mem' {x y} hx hy j hj := by
    show (x : Fin n → ℚ) j + (y : Fin n → ℚ) j = 0
    rw [hx j hj, hy j hj, add_zero]
  zero_mem' j _ := rfl
  smul_mem' a x hx j hj := by
    show a * (x : Fin n → ℚ) j = 0
    rw [hx j hj, mul_zero]
  lie_mem' {x y} hx hy j hj := by
    have e := congrFun (w459486 L S x y hx) j
    refine e.trans ?_
    show w165518 L j x * (y : Fin n → ℚ) j = 0
    rw [hy j hj, mul_zero]

theorem w664218 (x : w374715 L) : x ∈ w948264 L S ↔ ∀ j ∉ S, (x : Fin n → ℚ) j = 0 := Iff.rfl

theorem w513366 {i : Fin n} (hi : i ∈ S) : w524999 L i ∈ w948264 L S := by
  intro j hj
  rw [w124686, Pi.single_apply, if_neg (fun h : j = i => hj (by rw [h]; exact hi))]

theorem w371452 (x y : w374715 L) (hx : x ∈ w948264 L S) (hy : y ∈ w948264 L S) : ⁅x, y⁆ = 0 := by
  show (ad L ℚ x *ᵥ (y : Fin n → ℚ) : Fin n → ℚ) = 0
  funext j
  have e := congrFun (w459486 L S x y hx) j
  refine e.trans ?_
  show w165518 L j x * (y : Fin n → ℚ) j = 0
  by_cases hj : j ∈ S
  · rw [w437401 L S hx hj, zero_mul]
  · rw [hy j hj, mul_zero]

instance w201273 : IsLieAbelian (w948264 L S) := by
  constructor
  intro x y
  apply Subtype.ext
  exact w371452 L S x y x.2 y.2

instance w852198 : (w948264 L S).IsCartanSubalgebra where
  nilpotent := inferInstance
  self_normalizing := by
    refine le_antisymm (fun x hx => ?_) (LieSubalgebra.le_normalizer _)
    rw [LieSubalgebra.mem_normalizer_iff] at hx
    intro j hj
    have w713276 : ¬ ∀ i ∈ S, L.c i j j = 0 := fun h => hj (((Fact.out : w623978 L S).iff j).2 h)
    push_neg at w713276
    obtain ⟨i, hi, hc⟩ := w713276
    have hm := w513366 L S hi
    have h1 : ⁅w524999 L i, x⁆ ∈ w948264 L S := by
      first
        | exact hx _ hm
        | (rw [← lie_skew]; exact neg_mem (hx _ hm))
    have h2 : (ad L ℚ (w524999 L i) *ᵥ (x : Fin n → ℚ)) j = 0 := h1 j hj
    have e := congrFun (w459486 L S (w524999 L i) x hm) j
    have h3 : w165518 L j (w524999 L i) * (x : Fin n → ℚ) j = 0 := e.symm.trans h2
    have e2 : w165518 L j (w524999 L i) = L.c i j j := by rw [w124686]; exact w405914 L j
    rw [e2] at h3
    exact (mul_eq_zero.1 h3).resolve_left (by exact_mod_cast hc)

theorem w882106 (u v : w374715 L) (h : ∀ k, (u : Fin n → ℚ) k = (v : Fin n → ℚ) k) : u = v := funext h

theorem w180847 (x : w948264 L S) (v : w374715 L) (k : Fin n) :
    (LieModule.toEnd ℚ (w948264 L S) (w374715 L) x v : Fin n → ℚ) k = w165518 L k (x : w374715 L) * (v : Fin n → ℚ) k :=
  congrFun (w459486 L S (x : w374715 L) v x.2) k

theorem w362036 (x : w948264 L S) (j : Fin n) :
    (LieModule.toEnd ℚ (w948264 L S) (w374715 L) x - w165518 L j (x : w374715 L) • 1) (w524999 L j) = 0 := by
  apply w882106; intro k
  have e := w180847 L S x (w524999 L j) k
  have e2 : ((LieModule.toEnd ℚ (w948264 L S) (w374715 L) x - w165518 L j (x : w374715 L) • 1) (w524999 L j) : Fin n → ℚ) k =
      (LieModule.toEnd ℚ (w948264 L S) (w374715 L) x (w524999 L j) : Fin n → ℚ) k -
        w165518 L j (x : w374715 L) * (w524999 L j : Fin n → ℚ) k := rfl
  rw [e2, e, w124686]
  by_cases hk : k = j
  · subst hk; rw [sub_self]; rfl
  · simp [Pi.single_apply, hk]
    rfl

instance w442353 : LieModule.IsTriangularizable ℚ (w948264 L S) (w374715 L) := by
  constructor
  intro x
  rw [eq_top_iff]
  intro v _
  rw [← (w524999 L).sum_repr v]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  refine Submodule.mem_iSup_of_mem (w165518 L j (x : w374715 L)) ?_
  rw [Module.End.mem_maxGenEigenspace]
  exact ⟨1, by rw [pow_one]; exact w362036 L S x j⟩

end
end w581521.w476069

namespace w581521.w476069
open Matrix
noncomputable section
variable {n : ℕ} (L : w148367 n) (S : Set (Fin n)) [Fact (w623978 L S)]

theorem w397874 (x : w948264 L S) (c : ℚ) (j : Fin n) (k : ℕ) (v : w374715 L) :
    (((LieModule.toEnd ℚ (w948264 L S) (w374715 L) x - c • 1) ^ k) v : Fin n → ℚ) j =
      (w165518 L j (x : w374715 L) - c) ^ k * (v : Fin n → ℚ) j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    have e2 : ((LieModule.toEnd ℚ (w948264 L S) (w374715 L) x - c • 1)
        (((LieModule.toEnd ℚ (w948264 L S) (w374715 L) x - c • 1) ^ k) v) : Fin n → ℚ) j =
        (LieModule.toEnd ℚ (w948264 L S) (w374715 L) x
          (((LieModule.toEnd ℚ (w948264 L S) (w374715 L) x - c • 1) ^ k) v) : Fin n → ℚ) j -
        c * ((((LieModule.toEnd ℚ (w948264 L S) (w374715 L) x - c • 1) ^ k) v : w374715 L) : Fin n → ℚ) j := rfl
    rw [e2, w180847, ih, pow_succ]
    ring

theorem w777222 (χ : w948264 L S → ℚ) (v : w374715 L) (w573381 : v ∈ LieModule.genWeightSpace (w374715 L) χ)
    (j : Fin n) (hj : (v : Fin n → ℚ) j ≠ 0) (x : w948264 L S) : χ x = w165518 L j (x : w374715 L) := by
  obtain ⟨k, hk⟩ := (LieModule.mem_genWeightSpace _ _ _).1 w573381 x
  have h := w397874 L S x (χ x) j k v
  rw [hk] at h
  have h0 : (w165518 L j (x : w374715 L) - χ x) ^ k * (v : Fin n → ℚ) j = 0 := h.symm
  by_contra w713276
  exact (mul_ne_zero (pow_ne_zero k (sub_ne_zero.2 (Ne.symm w713276))) hj) h0

end
end w581521.w476069

namespace w581521.w476069
open Matrix
noncomputable section
variable {n : ℕ} (L : w148367 n) (S : Set (Fin n)) [Fact (w623978 L S)]

theorem w973743 (j : Fin n) :
    w524999 L j ∈ LieModule.genWeightSpace (w374715 L) (fun x : w948264 L S => w165518 L j (x : w374715 L)) := by
  rw [LieModule.mem_genWeightSpace]
  intro x
  exact ⟨1, by rw [pow_one]; exact w362036 L S x j⟩

theorem w630799 (j : Fin n) : w524999 L j ≠ 0 := (w524999 L).ne_zero j

def w119740 (j : Fin n) : LieModule.Weight ℚ (w948264 L S) (w374715 L) :=
  ⟨fun x => w165518 L j (x : w374715 L), fun h => by
    have := w973743 L S j
    rw [h, LieSubmodule.mem_bot] at this
    exact w630799 L j this⟩

theorem w019032 (j : Fin n) (x : w948264 L S) : w119740 L S j x = w165518 L j (x : w374715 L) := rfl

theorem w592983 (j : Fin n) (hj : j ∉ S) : (w119740 L S j).IsNonZero := by
  intro hz
  have w713276 : ¬ ∀ i ∈ S, L.c i j j = 0 := fun h => hj (((Fact.out : w623978 L S).iff j).2 h)
  push_neg at w713276
  obtain ⟨i, hi, hc⟩ := w713276
  have h1 := congrFun hz ⟨w524999 L i, w513366 L S hi⟩
  have h2 : w165518 L j (w524999 L i) = 0 := h1
  have e : w165518 L j (w524999 L i) = L.c i j j := by rw [w124686]; exact w405914 L j
  rw [e] at h2
  exact hc (by exact_mod_cast h2)

theorem w976506 (j : Fin n) (hj : j ∉ S) : w119740 L S j ∈ (w948264 L S).root := by
  simpa [LieSubalgebra.root] using w592983 L S j hj

theorem w661591 (ρ : LieModule.Weight ℚ (w948264 L S) (w374715 L)) (hρ : ρ.IsNonZero) :
    ∃ j, j ∉ S ∧ ∀ x, ρ x = w165518 L j (x : w374715 L) := by
  have hex : ∃ v ∈ LieModule.genWeightSpace (w374715 L) ρ, v ≠ 0 := by
    by_contra h
    push_neg at h
    exact LieModule.Weight.genWeightSpace_ne_bot _ ρ ((LieSubmodule.eq_bot_iff _).2 h)
  obtain ⟨v, w573381, w961853⟩ := hex
  have : ∃ j, (v : Fin n → ℚ) j ≠ 0 := by
    by_contra h
    push_neg at h
    exact w961853 (funext h)
  obtain ⟨j, hj⟩ := this
  have hx := w777222 L S ρ v w573381 j hj
  refine ⟨j, fun w839087 => hρ ?_, hx⟩
  funext x
  rw [hx]
  exact w437401 L S x.2 w839087

theorem w762557 [Fact ((w825663 L ℚ).det ≠ 0)] (i j : Fin n) (hi : i ∉ S)
    (hij : ∀ x : w948264 L S, w165518 L i (x : w374715 L) = w165518 L j (x : w374715 L)) : i = j := by
  have h1 := LieAlgebra.IsKilling.finrank_rootSpace_eq_one (w119740 L S i) (w592983 L S i hi)
  have m768693 : w524999 L i ∈ LieAlgebra.rootSpace (w948264 L S) (w119740 L S i) := w973743 L S i
  have w353001 : w524999 L j ∈ LieAlgebra.rootSpace (w948264 L S) (w119740 L S i) := by
    have := w973743 L S j
    have e : (fun x : w948264 L S => w165518 L j (x : w374715 L)) = (w119740 L S i : w948264 L S → ℚ) :=
      funext fun x => (hij x).symm
    rw [e] at this
    exact this
  have nz : (⟨w524999 L i, m768693⟩ : LieAlgebra.rootSpace (w948264 L S) (w119740 L S i)) ≠ 0 := fun h =>
    w630799 L i (congrArg (fun w : LieAlgebra.rootSpace (w948264 L S) (w119740 L S i) => (w : w374715 L)) h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ nz).1 h1 ⟨w524999 L j, w353001⟩
  have h3 : c * (w524999 L i : Fin n → ℚ) j = (w524999 L j : Fin n → ℚ) j :=
    congrArg (fun w : LieAlgebra.rootSpace (w948264 L S) (w119740 L S i) => ((w : w374715 L) : Fin n → ℚ) j) hc
  rw [w124686, w124686] at h3
  by_contra w713276
  simp [Pi.single_apply, Ne.symm w713276] at h3

end
end w581521.w476069

namespace w581521.w476069
open Matrix
noncomputable section
variable {n : ℕ} (L : w148367 n) (S : Set (Fin n)) [Fact (w623978 L S)] [Fact ((w825663 L ℚ).det ≠ 0)]

abbrev w367139 := LieAlgebra.IsKilling.rootSystem (w948264 L S)

variable (b : (w367139 L S).Base)

theorem w639876 : LinearIndependent ℚ (fun i : b.support => (w367139 L S).root i) := b.linearIndepOn_root

theorem w668441 (χ : LieModule.Weight ℚ (w948264 L S) (w374715 L)) (hχ : ¬ χ.IsNonZero) :
    χ.toLinear = 0 :=
  LinearMap.ext fun x => by
    rw [LieModule.Weight.toLinear_apply]
    exact congrFun (not_not.1 hχ) x

theorem w564367 : ⊤ ≤ Submodule.span ℚ (Set.range (fun i : b.support => (w367139 L S).root i)) := by
  rw [← LieAlgebra.IsKilling.span_weight_eq_top (H := w948264 L S), Submodule.span_le]
  rintro _ ⟨χ, rfl⟩
  have w005232 : ∀ φ ∈ AddSubmonoid.closure ((w367139 L S).root '' ↑b.support),
      φ ∈ Submodule.span ℚ (Set.range (fun i : b.support => (w367139 L S).root i)) := by
    intro φ hφ
    refine (AddSubmonoid.closure_le (S := (Submodule.span ℚ
      (Set.range (fun i : b.support => (w367139 L S).root i))).toAddSubmonoid)).2 ?_ hφ
    rintro _ ⟨i, hi, rfl⟩
    exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  by_cases hχ : χ.IsNonZero
  · have hm : χ ∈ (w948264 L S).root := by simpa [LieSubalgebra.root] using hχ
    have e : (w367139 L S).root ⟨χ, hm⟩ = χ.toLinear := rfl
    rcases b.root_mem_or_neg_mem ⟨χ, hm⟩ with h | h
    · rw [e] at h; exact w005232 _ h
    · rw [e] at h
      have := Submodule.neg_mem _ (w005232 _ h)
      rwa [neg_neg] at this
  · rw [SetLike.mem_coe, w668441 L S χ hχ]
    exact Submodule.zero_mem _

def w462224 : Module.Basis b.support ℚ (Module.Dual ℚ (w948264 L S)) :=
  Module.Basis.mk (w639876 L S b) (w564367 L S b)

theorem w319577 (i : b.support) : w462224 L S b i = (w367139 L S).root i :=
  Module.Basis.mk_apply _ _ _

theorem w287703 (φ : Module.Dual ℚ (w948264 L S)) (hφ : φ ∈ AddSubmonoid.closure ((w367139 L S).root '' ↑b.support))
    (k : b.support) : ∃ m : ℕ, (w462224 L S b).repr φ k = m := by
  classical
  induction hφ using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    rw [← w319577 L S b ⟨i, hi⟩, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨c, hc⟩ := hy
    exact ⟨a + c, by rw [map_add, Finsupp.add_apply, ha, hc]; push_cast; ring⟩

theorem w315085 (j : Fin n) :
    (∀ k, ∃ m : ℕ, (w462224 L S b).repr (w119740 L S j).toLinear k = m) ∨
      (∀ k, ∃ m : ℕ, (w462224 L S b).repr (w119740 L S j).toLinear k = -m) := by
  by_cases hj : j ∈ S
  · have h0 : (w119740 L S j).toLinear = 0 := LinearMap.ext fun x => by
      rw [LieModule.Weight.toLinear_apply]
      exact w437401 L S x.2 hj
    left
    intro k
    exact ⟨0, by rw [h0]; simp⟩
  · have e : (w367139 L S).root ⟨w119740 L S j, w976506 L S j hj⟩ = (w119740 L S j).toLinear := rfl
    rcases b.root_mem_or_neg_mem ⟨w119740 L S j, w976506 L S j hj⟩ with h | h
    · rw [e] at h
      exact Or.inl (w287703 L S b _ h)
    · rw [e] at h
      right
      intro k
      obtain ⟨m, hm⟩ := w287703 L S b _ h k
      refine ⟨m, ?_⟩
      rw [map_neg, Finsupp.neg_apply] at hm
      linarith

end
end w581521.w476069

namespace w581521.w476069
open Matrix
noncomputable section
variable {n : ℕ} (L : w148367 n) (S : Set (Fin n)) [Fact (w623978 L S)]

theorem w153781 {m : Fin n} (hm : m ∈ S) {i j k : Fin n} (h : L.c i k j ≠ 0) :
    L.c m k k = L.c m i i + L.c m j j := by
  have hd := (Fact.out : w623978 L S).diag m hm
  have hj : (L.c m * L.c i - L.c i * L.c m) k j = (∑ p, L.c m p i • L.c p) k j := by rw [L.jac m i]
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.sum_apply] at hj
  simp only [Matrix.smul_apply, smul_eq_mul] at hj
  have e1 : ∑ p, L.c m k p * L.c i p j = L.c m k k * L.c i k j :=
    Finset.sum_eq_single k (fun p _ hp => by rw [hd (Ne.symm hp), zero_mul]) (by simp)
  have e2 : ∑ p, L.c i k p * L.c m p j = L.c i k j * L.c m j j :=
    Finset.sum_eq_single j (fun p _ hp => by rw [hd hp, mul_zero]) (by simp)
  have w694113 : ∑ p, L.c m p i * L.c p k j = L.c m i i * L.c i k j :=
    Finset.sum_eq_single i (fun p _ hp => by rw [hd hp, zero_mul]) (by simp)
  rw [e1, e2, w694113] at hj
  have h2 : L.c i k j * (L.c m k k - L.c m j j - L.c m i i) = 0 := by linear_combination hj
  have h3 := (mul_eq_zero.1 h2).resolve_left h
  linarith

theorem w370386 {x : Fin n → ℚ} (hx : ∀ j ∉ S, x j = 0) {i j k : Fin n} (h : L.c i k j ≠ 0) :
    w165518 L k x = w165518 L i x + w165518 L j x := by
  simp only [w165518, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : m ∈ S
  · rw [w153781 L S hm h]; push_cast; ring
  · rw [hx m hm]; ring

def w372203 [DecidablePred (· ∈ S)] : w948264 L S ≃ₗ[ℚ] ({i // i ∈ S} → ℚ) where
  toFun h i := ((h : w374715 L) : Fin n → ℚ) i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨(fun j => if hj : j ∈ S then v ⟨j, hj⟩ else 0 : Fin n → ℚ), fun j hj => by
    show (if hj : j ∈ S then v ⟨j, hj⟩ else 0) = 0
    rw [dif_neg hj]⟩
  left_inv h := by
    apply Subtype.ext
    apply w882106
    intro j
    show (if hj : j ∈ S then ((h : w374715 L) : Fin n → ℚ) j else 0) = ((h : w374715 L) : Fin n → ℚ) j
    split_ifs with hj
    · rfl
    · exact (h.2 j hj).symm
  right_inv v := by
    funext i
    show (if hj : i.1 ∈ S then v ⟨i.1, hj⟩ else 0) = v i
    rw [dif_pos i.2]

theorem w261542 [DecidablePred (· ∈ S)] :
    Module.finrank ℚ (w948264 L S) = (Finset.univ.filter (· ∈ S)).card := by
  rw [(w372203 L S).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype]

end
end w581521.w476069

namespace w581521.w476069
open Matrix
noncomputable section
variable {n : ℕ} (L : w148367 n) (S : Set (Fin n)) [Fact (w623978 L S)] [Fact ((w825663 L ℚ).det ≠ 0)]
  (b : (w367139 L S).Base)

def w628318 : ℕ := Fintype.card b.support

def w824108 : Fin (w628318 L S b) ≃ b.support := (Fintype.equivFin b.support).symm

def w847668 (j : Fin n) (k : Fin (w628318 L S b)) : ℤ :=
  ⌊(w462224 L S b).repr (w119740 L S j).toLinear (w824108 L S b k)⌋

theorem w802594 (j : Fin n) (k : Fin (w628318 L S b)) :
    (w847668 L S b j k : ℚ) = (w462224 L S b).repr (w119740 L S j).toLinear (w824108 L S b k) := by
  rcases w315085 L S b j with h | h
  · obtain ⟨m, hm⟩ := h (w824108 L S b k)
    rw [w847668, hm]
    simp
  · obtain ⟨m, hm⟩ := h (w824108 L S b k)
    have e : (-(m : ℚ)) = ((-(m : ℤ) : ℤ) : ℚ) := by push_cast; ring
    rw [w847668, hm, e, Int.floor_intCast]

theorem w059012 (i j : Fin n) (h : w847668 L S b i = w847668 L S b j) :
    (w119740 L S i).toLinear = (w119740 L S j).toLinear := by
  apply (w462224 L S b).repr.injective
  ext k
  obtain ⟨k', rfl⟩ := (w824108 L S b).surjective k
  rw [← w802594, ← w802594, h]

theorem w140465 (j : Fin n) : (w119740 L S j).toLinear = 0 ↔ j ∈ S := by
  constructor
  · intro h
    refine ((Fact.out : w623978 L S).iff j).2 fun m hm => ?_
    have h1 := LinearMap.congr_fun h ⟨w524999 L m, w513366 L S hm⟩
    rw [LieModule.Weight.toLinear_apply] at h1
    have h2 : w165518 L j (w524999 L m) = 0 := h1
    have e : w165518 L j (w524999 L m) = L.c m j j := by rw [w124686]; exact w405914 L j
    rw [e] at h2
    exact_mod_cast h2
  · intro hj
    exact LinearMap.ext fun x => by
      rw [LieModule.Weight.toLinear_apply]
      exact w437401 L S x.2 hj

theorem w571631 (j : Fin n) : w847668 L S b j = 0 ↔ j ∈ S := by
  rw [← w140465 L S j]
  constructor
  · intro h
    apply (w462224 L S b).repr.injective
    ext k
    obtain ⟨k', rfl⟩ := (w824108 L S b).surjective k
    rw [← w802594, h]
    simp
  · intro h
    funext k
    have := w802594 L S b j k
    rw [h, map_zero, Finsupp.zero_apply] at this
    rw [Pi.zero_apply]
    exact_mod_cast this

def w803805 : w692049.w555103 n (w628318 L S b) where
  L := L
  wt := w847668 L S b
  w779923 i j k h := by
    funext k'
    have e : (w119740 L S k).toLinear = (w119740 L S i).toLinear + (w119740 L S j).toLinear :=
      LinearMap.ext fun x => by
        rw [LinearMap.add_apply, LieModule.Weight.toLinear_apply, LieModule.Weight.toLinear_apply,
          LieModule.Weight.toLinear_apply]
        exact w370386 L S x.2 h
    have := w802594 L S b k k'
    rw [e, map_add, Finsupp.add_apply, ← w802594, ← w802594] at this
    rw [Pi.add_apply]
    exact_mod_cast this
  one i j h w713276 := by
    have hi : i ∉ S := fun hi => w713276 ((w571631 L S b i).2 hi)
    refine w762557 L S i j hi fun x => ?_
    have := LinearMap.congr_fun (w059012 L S b i j h) x
    rw [LieModule.Weight.toLinear_apply, LieModule.Weight.toLinear_apply] at this
    exact this
  w506135 i j h := by
    have hi : i ∈ S := (w571631 L S b i).1 h
    have hd := (Fact.out : w623978 L S).diag i hi
    rw [Submodule.mem_span_singleton]
    refine ⟨L.c i j j, ?_⟩
    funext a
    rw [w498461]
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Pi.single_apply, Matrix.map_apply, Int.cast_id]
    by_cases ha : a = j
    · subst ha; simp
    · simp [ha, hd ha]

theorem w691605 (hc : ∀ i, (L.c i).IsDiag ∨ L.c i ^ 3 = 0) : Std (w803805 L S b) where
  w825663 := (Fact.out : (w825663 L ℚ).det ≠ 0)
  w778835 i hi := by
    have e : ad (w803805 L S b).L ℤ (Pi.single i 1) = L.c i := by
      show ad L ℤ (Pi.single i 1) = L.c i
      rw [w498461]
      ext a c
      simp
    rw [e]
    rcases hc i with hd | h3
    · have h0 : L.c i = 0 := by
        ext a c
        rw [Matrix.zero_apply]
        by_cases hac : a = c
        · subst hac
          by_contra w713276
          apply hi
          have hg := (w803805 L S b).w779923 i a a w713276
          funext k
          have := congrFun hg k
          rw [Pi.add_apply] at this
          rw [Pi.zero_apply]
          linarith
        · exact hd hac
      rw [h0]
      simp
    · exact h3
  base := by
    classical
    refine ⟨fun k => ?_, fun i => ?_⟩
    · set ρ := w824108 L S b k with hρ
      have hnz : (ρ.1.1).IsNonZero := (Finset.mem_filter.1 ρ.1.2).2
      obtain ⟨j, _, hj⟩ := w661591 L S ρ.1.1 hnz
      refine ⟨j, ?_⟩
      have e : (w119740 L S j).toLinear = w462224 L S b ρ := by
        rw [w319577]
        exact LinearMap.ext fun x => by
          rw [LieModule.Weight.toLinear_apply]
          exact (hj x).symm
      funext k'
      have := w802594 L S b j k'
      rw [e, Module.Basis.repr_self, Finsupp.single_apply] at this
      show w847668 L S b j k' = (Pi.single k (1 : ℤ) : Fin (w628318 L S b) → ℤ) k'
      rw [Pi.single_apply]
      by_cases hk : k' = k
      · subst hk
        rw [if_pos rfl] at this
        rw [if_pos rfl]
        exact_mod_cast this
      · rw [if_neg (fun h => hk ((w824108 L S b).injective h).symm)] at this
        rw [if_neg hk]
        exact_mod_cast this
    · rcases w315085 L S b i with h | h
      · left
        intro k
        obtain ⟨m, hm⟩ := h (w824108 L S b k)
        have h2 : (w847668 L S b i k : ℚ) = m := (w802594 L S b i k).trans hm
        have h3 : (0 : ℚ) ≤ w847668 L S b i k := h2 ▸ Nat.cast_nonneg m
        show (0 : ℤ) ≤ w847668 L S b i k
        exact_mod_cast h3
      · right
        intro k
        obtain ⟨m, hm⟩ := h (w824108 L S b k)
        have h2 : (w847668 L S b i k : ℚ) = -m := (w802594 L S b i k).trans hm
        have h3 : (w847668 L S b i k : ℚ) ≤ 0 := by rw [h2]; exact neg_nonpos.2 (Nat.cast_nonneg m)
        show w847668 L S b i k ≤ (0 : ℤ)
        exact_mod_cast h3
  rank := by
    classical
    have hcard : ∀ (p : Fin n → Prop) [DecidablePred p], (∀ i, p i ↔ i ∈ S) →
        (Finset.univ.filter p).card = w628318 L S b := by
      intro p _ hp
      rw [Finset.filter_congr (q := (· ∈ S)) (fun i _ => hp i), ← w261542 L S,
        ← Subspace.dual_finrank_eq, Module.finrank_eq_card_basis (w462224 L S b)]
      rfl
    exact hcard _ (w571631 L S b)

end

theorem w598917 : w308775 := by
  intro n L hS hk hc
  obtain ⟨S, hdiag, hiff⟩ := hS
  haveI : Fact (w623978 L S) := ⟨⟨hdiag, hiff⟩⟩
  haveI : Fact ((w825663 L ℚ).det ≠ 0) := ⟨hk⟩
  obtain ⟨b⟩ := RootPairing.nonempty_base (w367139 L S)
  exact ⟨w628318 L S b, w803805 L S b, rfl, w691605 L S b hc⟩

end w581521.w476069
