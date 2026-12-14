module
public import P.M47247

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

structure w911996 (K : Type) [Field K] [NumberField K] (n : ℕ) where
  T : Finset (FinitePlace K)
  inf : InfinitePlace K → Matrix (Fin n) (Fin n) K
  fin : FinitePlace K → Matrix (Fin n) (Fin n) K

def w911996.v703907 (A : w911996 K n) : Prop :=
  (∀ w, (A.inf w).det ≠ 0) ∧ ∀ v ∈ A.T, (A.fin v).det ≠ 0

def w911996.w539137 {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (w254510 : InfinitePlace K → Fin n → Fin R) (w461042 : FinitePlace K → Fin n → Fin R) : w911996 K n where
  T := T
  inf w := Matrix.of fun i j => L (w254510 w i) j
  fin v := Matrix.of fun i j => L (w461042 v i) j

def w107569 {R : ℕ} (L : Fin R → Fin n → K) (h₁ : ℝ) : Prop :=
  ∀ r j, IsIntegral ℤ (L r j) ∧ house (L r j) ≤ Real.exp h₁

def w111614 (K : Type) [Field K] [NumberField K] (h₁ : ℝ) : ℝ := 1 + h₁ + Real.log |(discr K : ℝ)|

def w131120 (v : FinitePlace K) : ℝ := (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)

def w502884 (A : w911996 K n) (a : FinitePlace K → Fin n → ℕ) : Set (Fin n → K) :=
  {z | (∀ j, IsIntegral ℤ (z j)) ∧
    ∀ v ∈ A.T, ∀ i, v ((A.fin v *ᵥ z) i) ≤ w131120 v ^ (-(a v i : ℤ))}

def w121485 (A : w911996 K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K) : ℝ :=
  ⨆ w : InfinitePlace K, ⨆ i : Fin n, Real.exp (-b w i) * w ((A.inf w *ᵥ z) i)

def w289223 (A : w911996 K n) (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ) : ℝ :=
  (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) -
    ∑ v ∈ A.T, ∑ i, (a v i : ℝ) * Real.log (w131120 v)

def v347674 (x : Fin n → Fin n → K) (k : ℕ) : Submodule K (Fin n → K) :=
  Submodule.span K (x '' {j | j.val < k})

def w226327 (A : w911996 K n) (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
    (x : Fin n → Fin n → K) (lam : Fin n → ℝ) : Prop :=
  LinearIndependent K x ∧ ∀ k, x k ∈ w502884 A a ∧ lam k = w121485 A b (x k) ∧
    ∀ z ∈ w502884 A a, z ∉ v347674 x k.val → lam k ≤ w121485 A b z

def w209229 (x : Fin n → Fin n → K) (k : ℕ) (hk : k ≤ n) : Fin k → Fin n → K :=
  fun a => x (Fin.castLE hk a)

abbrev w276674 (n s : ℕ) := {I : Finset (Fin n) // I.card = s}

def w637225 (n s : ℕ) : w276674 n s ≃ Fin (n.choose s) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_finset_len, Fintype.card_fin])

def w988794 (n s : ℕ) (I : Fin (n.choose s)) : Fin s → Fin n :=
  ((w637225 n s).symm I).1.orderEmbOfFin ((w637225 n s).symm I).2

def w976337 {R : Type} [CommRing R] (s : ℕ) (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n.choose s)) (Fin (n.choose s)) R :=
  fun I J => (M.submatrix (w988794 n s I) (w988794 n s J)).det

def v633096 {R : Type} [CommRing R] {s : ℕ} (u : Fin s → Fin n → R) : Fin (n.choose s) → R :=
  fun I => (Matrix.of fun a b => u b (w988794 n s I a)).det

def w291105 (U : Submodule K (Fin n → K)) : Fin (Module.finrank K U) → Fin n → K :=
  fun j => ((Module.finBasisOfFinrankEq K U rfl j : U) : Fin n → K)

def v394824 (U : Submodule K (Fin n → K)) : ℝ := v818239 (v633096 (w291105 U))

def w297561 {R k : ℕ} (L : Fin R → Fin n → K) (J : Fin k → Fin R) : Fin (n.choose k) → K :=
  v633096 fun a => L (J a)

def w190604 {R k : ℕ} (L : Fin R → Fin n → K) (om : Fin (n.choose k) → K) :
    Submodule K (Fin (n.choose k) → K) where
  carrier := {w506945 | ∀ J : Fin k → Fin R, w297561 L J ⬝ᵥ om = 0 → w297561 L J ⬝ᵥ w506945 = 0}
  add_mem' := by
    intro p q hp hq J w513829
    simp [dotProduct_add, hp J w513829, hq J w513829]
  zero_mem' := by
    intro J _
    simp
  smul_mem' := by
    intro t p hp J w513829
    simp [dotProduct_smul, hp J w513829]

def w833705 {R : ℕ} (L : Fin R → Fin n → K) (T : Submodule K (Fin n → K)) : Prop :=
  T ≠ ⊥ ∧ T ≠ ⊤ ∧ w190604 L (v633096 (w291105 T)) = Submodule.span K {v633096 (w291105 T)}

end w439130.v447140.v804606
