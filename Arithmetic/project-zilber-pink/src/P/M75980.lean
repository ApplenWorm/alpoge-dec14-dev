module

public import P.M84332

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560

def w023178.w392085 {L : Type*} [w694147 L] {f : ℝ → L} (h : w023178 f) : w560912 L := w560912.v376620 f h
@[simp] theorem w023178.w120855 {L : Type*} [w694147 L] {f : ℝ → L} (h : w023178 f) (a : ℝ) :
    h.w392085.step a = f a := rfl
namespace w904492
variable {K : Type} [Field K] {M : w322504.{0} K}

open Classical in
def w264436 {J : Type} [Fintype J] (A : J → M.Sub Unit) : M.Sub J :=
  ⨅ j, (A j).v663963 fun (_ : Unit) i => if i = j then 1 else 0
def w327685 (z : M.F) (R : ℕ) : Prop :=
  (∀ a, z.step a = z.step (⌈a⌉ : ℤ)) ∧ z.step (-R) = ⊤ ∧ z.step (R + 1) = ⊥
def w381057 (R : ℕ) (z : M.F) : M.F := (z.v311397 R).v189190 1 0 one_pos

section Ring
variable {A : Type} [CommRing A] {B : Type} [CommRing B]
def w881701 (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) : A[X] := C (g i 0) * X + C (g i 1)
def w741098 (g : Matrix (Fin 2) (Fin 2) A) (e : ℕ) : Matrix (Fin e) (Fin e) A :=
  fun i j =>
  (w881701 g 0 ^ (j : ℕ) * w881701 g 1 ^ (e - 1 - j)).coeff i
def w781849 (p : A × A) (e : ℕ) : Matrix Unit (Fin e) A :=
  fun _ i => p.1 ^ (i : ℕ) * p.2 ^ (e - 1 - i)
def w165934 (q : A[X]) (e e' : ℕ) : Matrix (Fin e') (Fin e) A :=
  fun r i => (q * X ^ (i : ℕ)).coeff r
def w271316 (α β : A) (e : ℕ) : Matrix (Fin (e + 1)) (Fin e) A := fun i j =>
  (if (i : ℕ) = j + 1 then α else 0) + if (i : ℕ) = j then β else 0
def trunc (A : Type) [CommRing A] (q e : ℕ) : Matrix (Fin q) (Fin e) A :=
  fun i j => if (i : ℕ) = j then 1 else 0
def v724479 (A : Type) [CommRing A] (e i : ℕ) : Matrix Unit (Fin e) A :=
  fun _ j => if (j : ℕ) = i then 1 else 0
end Ring
def w110438 (g : Matrix (Fin 2) (Fin 2) K) : K × K := (-g 0 1, g 0 0)
def w004295 (s : OnePoint K) : Matrix (Fin 2) (Fin 2) K :=
  s.elim !![0, 1; -1, 0] fun a => !![1, -a; 0, 1]
def v749107 (s : OnePoint K) : K × K := s.elim (1, 0) fun a => (a, 1)

def w194193 (g : Matrix (Fin 2) (Fin 2) K) (q e : ℕ) : Matrix (Fin q) (Fin e) K :=
  trunc K q e * (w741098 g e)⁻¹

structure w143928 (K : Type) [Field K] where
  q : ℕ
  q_pos : 0 < q
  φ : K ≃+* K
  w514851 : ∀ x, φ x = x ^ q
  poly : ∀ s, (X - C s) ^ q = X ^ q - C (φ s)
namespace w143928
def v122109 (K : Type) [Field K] : w143928 K := ⟨1, one_pos, RingEquiv.refl K, by simp, by simp⟩
def v254319 (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] : w143928 K :=
  ⟨p, (Fact.out : p.Prime).pos, frobeniusEquiv K p, fun _ => rfl, fun s => by
    rw [sub_pow_char, ← C_pow]; rfl⟩
variable (Λ : w143928 K)
def Q (f : ℕ) : ℝ≥0 := (Λ.q ^ f : ℕ)
def up (f : ℕ) : OnePoint K → OnePoint K := OnePoint.map Λ.φ^[f]
def v485831 (f : ℕ) : OnePoint K → OnePoint K := OnePoint.map Λ.φ.symm^[f]
theorem w955518 (f : ℕ) : 0 < Λ.Q f :=
  Nat.cast_pos.2 (pow_pos Λ.q_pos f)
@[simp] theorem w942178 (f : ℕ) : (v122109 K).Q f = 1 := by
  simp [Q, v122109]
end w143928

end w904492
end w357961
