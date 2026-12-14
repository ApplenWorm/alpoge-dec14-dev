import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import P.M79665

namespace w403962.w732699

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

abbrev w340506 (n : Type) : Type := (n → ℝ) × (n → ℝ)

def w021954 (Ω : Matrix n n ℂ) : Prop := Ω.IsSymm ∧ (Ω.map im).PosDef

noncomputable def w244397 (t : ℂ) : ℂ := exp (Real.pi * I * t)

def w903786 (a : n → ℝ) : n → ℂ := fun i => a i

noncomputable def w635763 (Ω : Matrix n n ℂ) (a : w340506 n) : n → ℂ :=
  Ω *ᵥ w903786 a.1 + w903786 a.2

def w040172 (a b : w340506 n) : ℝ := a.1 ⬝ᵥ b.2 - a.2 ⬝ᵥ b.1

def w099752 (l : (n → ℤ) × (n → ℤ)) : w340506 n := (fun i => l.1 i, fun i => l.2 i)

def w221534 (a : w340506 n) : Prop :=
  ∃ (m : ℕ) (l : (n → ℤ) × (n → ℤ)), m ≠ 0 ∧ (m : ℝ) • a = w099752 l

def w547856 (Ω : Matrix n n ℂ) (k : ℝ) (F : w340506 n → ℂ) : Prop :=
  ∃ f : (n → ℂ) → ℂ, Differentiable ℂ f ∧ ∀ a,
    F a = w244397 (k * (w903786 a.1 ⬝ᵥ w635763 Ω a)) * f (w635763 Ω a)

noncomputable def w360844 (k : ℝ) (b : w340506 n) (F : w340506 n →
    ℂ) (a : w340506 n) : ℂ := w244397 (k * w040172 b a) * F (a + b)

noncomputable def w798998 (Ω : Matrix n n ℂ) (z : n → ℂ) : ℂ :=
  ∑' l : n → ℤ, w244397 ((fun i => (l i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => (l i : ℂ)) + 2 • z))

noncomputable def w498431 (Ω : Matrix n n ℂ) (a : w340506 n) : ℂ :=
  w244397 (w903786 a.1 ⬝ᵥ w635763 Ω a) * w798998 Ω (w635763 Ω a)

noncomputable def w680086 {m : ℕ} (b : v892385 n m) : w340506 n :=
  (fun i => (b.1 i : ℝ) / m, fun i => (b.2 i : ℝ) / m)

noncomputable def w456002 (m : ℕ) (Ω : Matrix n n ℂ) (a : w340506 n)
    (b : v892385 n m) : ℂ :=
  w360844 1 (w680086 b) (w498431 Ω) ((m : ℝ) • a)

noncomputable def w638621 (m : ℕ) (Ω : Matrix n n ℂ) (z : n →
    ℂ) (b : v892385 n m) : ℂ :=
  w244397 (w903786 (w680086 b).1 ⬝ᵥ (w635763 Ω (w680086 b) +
    (2 * m : ℂ) • z)) * w798998 Ω ((m : ℂ) • z + w635763 Ω (w680086 b))

end w403962.w732699

namespace w403962.w732699

open Matrix MvPolynomial
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k]

abbrev w882018 (n : Type) : Type := (n → ℚ) × (n → ℚ)

def w126535 (a b : w882018 n) : ℚ := a.1 ⬝ᵥ b.2 - a.2 ⬝ᵥ b.1

def w429632 (n : Type) : AddSubgroup (w882018 n) :=
  (AddSubgroup.pi Set.univ fun _ => AddSubgroup.zmultiples 1).prod
    (AddSubgroup.pi Set.univ fun _ => AddSubgroup.zmultiples 1)

def w560311 {m : ℕ} (b : v892385 n m) : w882018 n :=
  (fun i => (b.1 i : ℚ) / m, fun i => (b.2 i : ℚ) / m)

def w940000 (a : w882018 n) : w340506 n := (fun i => a.1 i, fun i => a.2 i)

structure w282979 (r : ℕ) (e : ℚ → k) (θ : w882018 n → k) : Prop where
  add : ∀ s t, e (s + t) = e s * e t
  one : e 1 = -1
  even : ∀ a, θ (-a) = θ a
  w443008 : ∀ a, ∀ l ∈ w429632 n, θ (a + l) = e (l.1 ⬝ᵥ l.2 + w126535 a l) * θ a
  w833144 : ∃ c : v892385 n r → ℚ, ∀ a : Fin (2 * r) → w882018 n,
    r ^ Fintype.card n * ∏ i, θ (a i - (r : ℚ)⁻¹ • ∑ j, a j) =
      ∑ b, e (c b + w126535 (w560311 b) (∑ j, a j)) * ∏ i,
        θ (a i + w560311 b)

def w388622 (r : ℕ) (θ : w882018 n → k) : Prop :=
  ∀ a, ∃ b, r • b ∈ w429632 n ∧ θ (a + b) ≠ 0

def w880829 (m : ℕ) (e : ℚ → k) (θ : w882018 n → k) (a : w882018 n) (b : v892385 n m) :
    k :=
  e (w126535 (w560311 b) (m • a)) * θ (m • a + w560311 b)

end w403962.w732699

namespace w403962.w732699

open Matrix CategoryTheory MonObj
section
variable {n : Type} [Fintype n] [DecidableEq n]

def w765458 {k : Type} [Field k] (E : ℚ → k) (θ : w882018 n → k) (g : k → k) (N : ℕ)
    (U : w882018 n →ₗ[ℚ] w882018 n) : Prop :=
  (∀ l ∈ w429632 n, U l ∈ w429632 n) ∧ ∀ a, N • a ∈ w429632 n →
    g (θ a) = θ (U a) ∧
    ∀ b, N • b ∈ w429632 n → g (E (w126535 a b)) = E (w126535 (U a) (U b))

end

end w403962.w732699

section
open w403962.w864268 w403962.v227629
namespace w403962.w732699

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : w982096} {e : w456366 →+* ℂ} {B : w667230 M}
    {w : B.X ⟶ B.X}
  {j : w340506 (Fin g) →+ w765524 B (e.comp (algebraMap M w456366))} {σ : RingAut ℂ}

def _root_.w403962.w393261.w081463 {k : Type} [CommRing k] (s : Matrix (Fin g) (Fin g) ℤ)
    (a : (Fin g → k) × (Fin g → k)) :
    (Fin g → k) × (Fin g → k) := (s.map (↑) *ᵥ a.1, sᵀ.map (↑) *ᵥ a.2)

end w403962.w732699

end

namespace w403962.w732699

open Matrix MvPolynomial
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k]

def w908955 (e : ℚ → k) : Prop := ∀ m : ℕ, (m : k) ≠ 0 → IsPrimitiveRoot (e (2 / m)) m

end w403962.w732699

namespace w403962.w732699

open Matrix MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {e : ℚ → k}
section

theorem w569482 {I : Type} {P : MvPolynomial (I ⊕ I) k} {s t : ℕ}
    (h : IsWeightedHomogeneous (Sum.elim (fun _ => (1, 0)) fun _ => (0, 1) : _ → ℕ × ℕ) P (s, t))
    (c : k) (u v : I → k) : eval (Sum.elim (c • u) v) P = c ^ s * eval (Sum.elim u v) P := by
  have key : ∀ m : I ⊕ I →₀ ℕ, (m.prod fun i n => Sum.elim (c • u) v i ^ n) =
      c ^ (Finsupp.weight (Sum.elim (fun _ => (1, 0)) fun _ => (0, 1) : _ → ℕ × ℕ) m).1 *
        m.prod fun i n => Sum.elim u v i ^ n := fun m => by
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add m m' a b =>
      rw [map_add, Finsupp.prod_add_index' (by simp) fun _ _ _ => pow_add _ _ _,
        Finsupp.prod_add_index' (by simp) fun _ _ _ => pow_add _ _ _, a, b, Prod.fst_add, pow_add]
      ring
    | single s n => rcases s with s | s <;> simp [Finsupp.weight_single, mul_pow]
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have := key m
  rw [h (mem_support_iff.1 hm)] at this
  exact (congrArg _ this).trans (mul_left_comm _ _ _)

end

end w403962.w732699
