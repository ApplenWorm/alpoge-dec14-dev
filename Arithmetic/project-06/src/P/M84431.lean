module
public import Mathlib

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace w563048.V

section
variable (k F : Type) [Field k] [Field F] [Algebra k F]

class w523590 : Prop where
  ex : ∃ t : F, Transcendental k t ∧ FiniteDimensional k⟮t⟯ F

def v921748 := {v : Valuation F ℤᵐ⁰ //
  Function.Surjective v ∧ ∀ a : k, a ≠ 0 → v (algebraMap k F a) = 1}

abbrev w385141 := v921748 k F →₀ ℤ

variable {k F}

def v921748.v121985 (P : v921748 k F) (f : F) : ℤ := -WithZero.log (P.1 f)

abbrev v749107 (P : v921748 k F) : w385141 k F := Finsupp.single P 1

open Classical in
def v921748.ev (P : v921748 k F) (f : F) : k :=
  if h : ∃ a : k, P.1 (f - algebraMap k F a) < 1 then h.choose else 0

def v921748.u (P : v921748 k F) : F := (P.2.1 (WithZero.exp (-1))).choose

variable (k) in
open Classical in
def w269440 (f : F) : w385141 k F :=
  if h : (Function.support fun P : v921748 k F => P.v121985 f).Finite then
    Finsupp.ofSupportFinite _ h else 0

variable (k F) in
def w279957 : Submodule ℤ (w385141 k F) := .span ℤ (Set.range (w269440 k : F → w385141 k F))

def w691908 (D : w385141 k F) : Submodule k (v921748 k F → F) where
  carrier := {α | ∀ P, P.1 (α P) ≤ WithZero.exp (D P)}
  add_mem' ha hb P := Valuation.map_add_le _ (ha P) (hb P)
  zero_mem' P := by simp
  smul_mem' c α ha P := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · simpa [Algebra.smul_def, P.2.2 c hc] using ha P

def w169090 (D : w385141 k F) : Submodule k F := (w691908 D).comap (LinearMap.pi fun _ => LinearMap.id)

def v750528 (D : w385141 k F) : ℕ := finrank k (w169090 D)

variable (k F) in
def w541206 (g : ℕ) : Prop := ∃ N : ℤ, ∀ D : w385141 k F, N ≤ D.degree → (v750528 D : ℤ) + g = D.degree + 1

variable (k F) in
open Classical in
def w236986 : ℕ := if h : ∃ g, w541206 k F g then h.choose else 0

structure w028951 (ω : (v921748 k F → F) →ₗ[k] k) (W : w385141 k F) : Prop where
  const : ∀ f : F, ω (fun _ => f) = 0
  kill : ∀ D : w385141 k F, (∀ α ∈ w691908 D, ω α = 0) ↔ D ≤ W

def v410370 (W : w385141 k F) : Prop :=
  ∀ D : w385141 k F, (v750528 D : ℤ) + w236986 k F = D.degree + 1 + v750528 (W - D)

def w714403 (d : Derivation k F F) (W : w385141 k F) : Prop := ∀ P : v921748 k F, W P = -P.v121985 (d P.u)

end

@[ext] structure v838904 (k F k' E : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field E]
    [Algebra k' E] where
  φ : F →+* E
  σ : k ≃+* k'
  comm : ∀ a, φ (algebraMap k F a) = algebraMap k' E (σ a)

section
variable {k F k' E k'' G : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field E] [Algebra k' E]
  [Field k''] [Field G] [Algebra k'' G]

def v838904.comp (n : v838904 k' E k'' G) (m : v838904 k F k' E) : v838904 k F k'' G :=
  ⟨n.φ.comp m.φ, m.σ.trans n.σ, fun a => by simp [m.comm, n.comm]⟩

instance : Monoid (v838904 k F k F) where
  mul := v838904.comp
  one := ⟨RingHom.id F, RingEquiv.refl k, fun _ => rfl⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

def v838904.v957874 {E : Type} [Field E] [Algebra k E] (φ : F →ₐ[k] E) : v838904 k F k E :=
  ⟨φ, RingEquiv.refl k, φ.commutes⟩

def v838904.v957260 (m : v838904 k F k' E) : ℕ := finrank m.φ.fieldRange E

def v838904.Over (m : v838904 k F k' E) (Q : v921748 k' E) (P : v921748 k F) : Prop :=
  ∀ f, Q.1 (m.φ f) ≤ 1 ↔ P.1 f ≤ 1

def v838904.v163401 [Nonempty (v921748 k F)] (m : v838904 k F k' E) (Q : v921748 k' E) : v921748 k F :=
  Classical.epsilon (m.Over Q)

def v838904.e [Nonempty (v921748 k F)] (m : v838904 k F k' E) (Q : v921748 k' E) : ℤ := Q.v121985 (m.φ (m.v163401 Q).u)

def v838904.v961944 [Nonempty (v921748 k F)] (m : v838904 k F k' E) : Prop := ∀ Q, m.e Q = 1

def v838904.push [Nonempty (v921748 k F)] (m : v838904 k F k' E) : w385141 k' E →ₗ[ℤ] w385141 k F :=
  Finsupp.lmapDomain ℤ ℤ m.v163401

def v838904.pull [Nonempty (v921748 k F)] (m : v838904 k F k' E) : w385141 k F →ₗ[ℤ] w385141 k' E :=
  Finsupp.linearCombination ℤ fun P => ∑ᶠ (Q) (_ : m.v163401 Q = P), m.e Q • v749107 Q

def v838904.v558972 (m : v838904 k F k' E) (f : E) : F :=
  letI := m.φ.toAlgebra
  Algebra.norm F f

end

end w563048.V

end
