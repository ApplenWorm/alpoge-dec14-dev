module
public import P.M25304
public import P.M13695

@[expose] public section

noncomputable section

namespace w439130.w611278.w141474

open MvPolynomial w439130.v587466 TensorProduct v160468

variable (B : Type) {K ι : Type} [CommRing B] [Field K] [Algebra B K]

def w208618 (y : ι → K) : Subalgebra B K :=
  Algebra.adjoin B (Set.range fun p : ι × ι => y p.1 / y p.2)

theorem w106943 (y : ι → K) (a c : ι) : y a / y c ∈ w208618 B y :=
  Algebra.subset_adjoin ⟨(a, c), rfl⟩

theorem w550644 (y : ι → K) (c : ι) : w667821 B y c ≤ w208618 B y :=
  Algebra.adjoin_mono (by rintro _ ⟨a, rfl⟩; exact ⟨(a, c), rfl⟩)

def w475831 {y : ι → K} (hy : ∀ a, y a ≠ 0) (o a : ι) : (w208618 B y)ˣ where
  val := ⟨y a / y o, w106943 B y a o⟩
  inv := ⟨y o / y a, w106943 B y o a⟩
  val_inv := Subtype.ext (by simp [div_mul_div_cancel₀ (hy o), hy a])
  inv_val := Subtype.ext (by simp [div_mul_div_cancel₀ (hy a), hy o])

def w950279 (y : ι → K) (c : ι) : w667821 B y c →ₐ[B] w208618 B y :=
  Subalgebra.inclusion (w550644 B y c)

def w342159 (y : ι → K) (o : ι) (m : ℕ) : w189907 B y m →ₗ[B] w208618 B y where
  toFun s := ⟨s / y o ^ m, w550644 B y o (w603308 s.2 o)⟩
  map_add' _ _ := Subtype.ext (add_div _ _ _)
  map_smul' _ _ := Subtype.ext (smul_div_assoc _ _ _)

abbrev v064536 (y : ι → K) : Ideal (MvPolynomial ι B) := RingHom.ker (aeval (R := B) y)

variable (T : Type) [CommRing T] [Algebra B T]

def w270602 {y : ι → K} (hy : ∀ a, y a ≠ 0) (o a : ι) : (T ⊗[B] w208618 B y)ˣ :=
  Units.map (Algebra.TensorProduct.includeRight (R := B) (A := T) (B := w208618 B y)).toMonoidHom
    (w475831 B hy o a)

abbrev w688765 (y : ι → K) : Ideal (MvPolynomial ι T) :=
  (v064536 B y).map (MvPolynomial.map (algebraMap B T))

def w811071 {M : Type} [AddCommGroup M] [Module B M] (l : M →ₗ[B] B) : T ⊗[B] M →ₗ[T] T :=
  (AlgebraTensorModule.rid B T T).toLinearMap ∘ₗ l.baseChange T

def w844371 (y : ι → K) : Prop :=
  ∀ a c, (1 : T) ⊗ₜ[B] (⟨_, w834210 y a c⟩ : w667821 B y c) ∈
    nonZeroDivisors (T ⊗[B] w667821 B y c)

def w391430 (y : ι → K) : Prop :=
  ∀ c, Function.Injective (Algebra.TensorProduct.map (AlgHom.id T T) (w950279 B y c))

def w786979 {y : ι → K} (hy : ∀ a, y a ≠ 0) (o : ι) (n : ℕ) : Prop :=
  ∀ m, n ≤ m → Function.Injective ((w342159 B y o m).baseChange T) ∧
    ∀ z : T ⊗[B] w208618 B y, (∀ c, (((w270602 B T hy o c)⁻¹ : (T ⊗[B] w208618 B y)ˣ) :
      T ⊗[B] w208618 B y) ^ m * z ∈ w709580 T (w270602 B T hy o) c) ↔
        z ∈ LinearMap.range ((w342159 B y o m).baseChange T)

def v407544 [LinearOrder ι] {y : ι → K} (hy : ∀ a, y a ≠ 0) (o : ι) (n : ℕ) : Prop :=
  Function.Injective (algebraMap T (T ⊗[B] w208618 B y)) ∧ w391430 B T y ∧
    w462873 (w688765 B T y) (w270602 B T hy o) ∧
    (∀ q m, n ≤ m → w365327 (w688765 B T y) q m) ∧ w786979 B T hy o n

def w678951 {A : Type} [CommRing A] {g : ℕ} (u : A) (i : Fin g) : A :=
  if (i : ℕ) = 0 then 1 else u

end w439130.w611278.w141474
