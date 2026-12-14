module
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import P.M32461

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace w883580.Field
open w357961

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

def v675756 {R : Type} [CommRing R] [Module R O] (b : Module.Basis D R O) {ι κ : Type} (t : Matrix κ ι O) :
    Matrix (κ × D) (ι × D) R :=
  fun p q => b.repr (t p.1 q.1 * b q.2) p.2

def row {R : Type} [CommRing R] (b : Module.Basis D ℤ O) (f : O →+* R) : Matrix Unit D R :=
  fun _ c => f (b c)

def w264314 {R : Type} [CommRing R] (b : Module.Basis D ℤ O) (f : O →+* R) (κ : Type) [DecidableEq κ] :
    Matrix κ (κ × D) R :=
  fun k p => if k = p.1 then f (b p.2) else 0

def w660200 {L : Type} [Field L] [Algebra ℚ L] (b : Module.Basis D ℚ L) (σ : L ≃ₐ[ℚ] L) : Matrix D D ℚ :=
  fun a c => b.repr (σ (b c)) a

structure Pair (O : Type) [CommRing O] where
  P : Nat.Primes
  ι : O →+* w637941 P

def Pair.v113605 (p : Pair O) : Ideal O := RingHom.ker p.ι

theorem w575112 {P : Nat.Primes} (ι : O →+* w637941 P) : ((P : ℕ) : O) ∈ RingHom.ker ι := by
  rw [RingHom.mem_ker, map_natCast]
  exact CharP.cast_eq_zero _ _

def w767388 (L : Type) [Field L] [NumberField L] (P : Nat.Primes) : Prop :=
  ¬ ((P : ℕ) : ℤ) ∣ NumberField.discr L

def wt (L : Type) [Field L] [NumberField L] (𝔓 : Ideal (𝓞 L)) : ℝ :=
  Real.log (Ideal.absNorm 𝔓 : ℝ) / (Module.finrank ℚ L : ℝ)

def w008867 (L : Type) [Field L] [NumberField L] (P : Nat.Primes) (𝔓 : Ideal (𝓞 L)) : ℕ :=
  Nat.log P (Ideal.absNorm 𝔓)

abbrev w778835 (D : Type) (q : ℕ) : Type := D → ZMod q

def w136914 (b : Module.Basis D ℤ O) {q : ℕ} (x : w778835 D q) : O := ∑ c, ((x c).val : ℤ) • b c

def w347031 (A : v746865) : Prop :=
  ∀ (P : Nat.Primes) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (w637941 P)) (S : A.M.Sub κ),
    w322504.w553964 (M := (A.res P).M) ((A.red P S).map (t.map fun x => x ^ (P : ℕ))) =
      w322504.w553964 (M := (A.res P).M) ((A.red P S).map t)

end w883580.Field
