import P.M50596

noncomputable section
namespace w439130.v648205.w540248
open MvPolynomial w439130.v648205.w626428 w439130.v648205.w519749
open scoped Polynomial

def w337433 (s t : ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ r θ : ℝ, 0 ≤ r ∧ s ≤ θ ∧ θ ≤ t ∧ z = (r * Real.cos θ, r * Real.sin θ)}

def w857601 : Prop := ∀ (s t : ℝ) (f : MvPolynomial (Fin 2) ℝ), s < t →
  Set.BijOn (fun z : ℤ × ℤ => eval ![(z.1 : ℝ), (z.2 : ℝ)] f) {z | ((z.1 : ℝ), (z.2 : ℝ)) ∈ w337433 s t}
    (Set.range (Nat.cast : ℕ → ℝ)) → f.totalDegree = 2

structure w558414 where
  (a b c d : ℤ)
  α : ℝ
  det : a * d - b * c = 1 ∨ a * d - b * c = -1
  pos : 0 < α

def w558414.set (p : w558414) : Set (ℚ × ℚ) := {z | (p.a * z.1 + p.b * z.2, p.c * z.1 + p.d * z.2) ∈ w165602 p.α}

def w556548 (S : Set (ℚ × ℚ)) : Prop := ∃ P : List w558414, P ≠ [] ∧ ∀ z, z ∈ S ↔ ∃ p ∈ P, z ∈ p.set

def w406773 (f : w260135) (S : Set (ℚ × ℚ)) : Prop :=
  Set.BijOn (val f) {z | ((z.1 : ℚ), (z.2 : ℚ)) ∈ S} (Set.range (Nat.cast : ℕ → ℚ))

def v468098 : Prop := ∀ s t : ℝ, s < t → w556548 {z | ((z.1 : ℝ), (z.2 : ℝ)) ∈ w337433 s t}

def w781205 : Prop := ∀ (f : w260135) (S : Set (ℚ × ℚ)), w556548 S → w406773 f S → 3 ≤ f.totalDegree → w731249 f S

def w907936 : Prop :=
  w415724 → v652689 → w470296 → v977017 → w869498 → w665932 → w896614 → w781205

def w059150 : Prop := ∀ (f : w260135) (S : Set (ℚ × ℚ)), w556548 S → w406773 f S → w731249 f S →
  ∃ (L : Finset (ℚ[X] × ℚ[X])) (n₀ : ℕ), ∀ n : ℕ, n₀ ≤ n → ∃ l ∈ L, ∃ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧
    val f z = n ∧ (l.1.eval (n : ℚ), l.2.eval (n : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ))

def w512640 : Prop := w048710 → w059150

def w885164 : Prop := ∀ (f : w260135) (S : Set (ℚ × ℚ)), w556548 S → w406773 f S → f.totalDegree = 2

def w781260 : Prop := w576023 → w781205 → w059150 → w885164

def w500551 : Prop := v468098 → w885164 → w857601

end w439130.v648205.w540248
