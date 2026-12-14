import P.M58505
import P.M21499

namespace w595962

open w242173.K Matrix

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

noncomputable def v615937 (Ω : Matrix ν ν ℂ) (A : Option ν → V ν) : ℂ := (of fun i j => w324956 Ω (A i) j).det

def v154270 (n : ℕ) (a a' : V ν) : Prop := ∃ l, a - a' = v422919 n l

noncomputable def w452761 (i : ν) (Ω : Matrix ν ν ℂ) : Matrix ν ν ℂ := of fun j k =>
  if j = i then (if k = i then -1 else Ω i k) / Ω i i else if k = i then Ω j i / Ω i i
  else Ω j k - Ω j i * Ω i k / Ω i i

inductive v155653 : Matrix ν ν ℂ → Matrix ν ν ℂ → Prop
  | translate (Ω : Matrix ν ν ℂ) (S : Matrix ν ν ℤ) (hS : S.IsSymm) : v155653 Ω (Ω + S.map (↑))
  | rotate (Ω : Matrix ν ν ℂ) (U : Matrix ν ν ℤ) (hU : IsUnit U.det) : v155653 Ω ((U.map (↑))ᵀ * Ω * U.map (↑))
  | invert (Ω : Matrix ν ν ℂ) (i : ν) : v155653 Ω (w452761 i Ω)

structure w618230 (ν : Type) where
  map : V ν ≃ V ν
  phase : V ν → ℂ
  w819990 : ∀ n a a', v154270 n (map a) (map a') ↔ v154270 n a a'
  map_zero : v154270 2 (map 0) 0
  w814037 : ∀ a, ‖phase a‖ = 1
  w033751 : ∀ M l, Even M → phase (v422919 M l) ^ (4 * M) = 1

def w618230.w891620 (γ : w618230 ν) (Ω Ω' : Matrix ν ν ℂ) : Prop := ∃ c : ℂ, c ≠ 0 ∧
  (∀ a, w385834 Ω a = c * γ.phase a * w385834 Ω' (γ.map a)) ∧ ∀ A, v615937 Ω A ^ 4 =
    (c ^ (Fintype.card ν + 3) * (∏ i, γ.phase (A i)) * v615937 Ω' fun i => γ.map (A i)) ^ 4

def w618230.v223920 (γ : w618230 ν) : Prop :=
  (∀ Ω, w421579 Ω → ∃ Ω', w421579 Ω' ∧ γ.w891620 Ω Ω') ∧ ∀ Ω', w421579 Ω' → ∃ Ω, w421579 Ω ∧ γ.w891620 Ω Ω'

def w034953 (ε : ℝ) (Ω : Matrix ν ν ℂ) : Prop := ∀ x : ν → ℝ, ε * (x ⬝ᵥ x) ≤ x ⬝ᵥ Ω.map Complex.im *ᵥ x

noncomputable def v348260 (M : ℕ) (ξ : Sym2 ν → ℂ) : Matrix ν ν ℂ :=
  of fun i j => M ^ 2 * (ξ s(i, j) + if i = j then 2 * ξ s(i, i) + ∑ k, ξ s(i, k) else 0)

structure w769579 (N R : ℕ) (F : Set (Matrix ν ν ℂ)) : Prop where
  w499241 : ∀ Ω ∈ F, w421579 Ω
  reduce : ∀ Ω, w421579 Ω → ∃ Ω' ∈ F, Relation.ReflTransGen v155653 Ω Ω'
  w258963 : ∀ Ω ∈ F, w034953 (2 / R) Ω
  compact : ∀ r : ℝ, ∃ K, IsCompact K ∧ (∀ Ω ∈ K, w421579 Ω) ∧ ∀ Ω ∈ F, Ω.trace.im ≤ r → Ω ∈ K
  null : ∀ Ω ∈ F, ∃ b : w529675 ν N, 1 / 2 ≤ ‖w385834 Ω (v749107 b)‖
  decay : ∃ c C s t : ℝ, 0 < c ∧ 4 ^ Fintype.card ν * s < t ∧ ∀ Ω ∈ F,
    (∀ a, ∃ I : Option ν → w529675 ν N, c * Real.exp (-s * Ω.trace.im) ≤ ‖v615937 Ω fun i => a + v749107 (I i)‖) ∧
      ∃ q, v154270 4 q 0 ∧ ∀ a, v154270 2 a q → ‖w385834 Ω a‖ ≤ C * Real.exp (-t * Ω.trace.im)
  w808836 : ∀ Ω ∈ F, ∀ (c : ℂ) (Z : Matrix ν ν ℂ), Z.IsSymm →
    (∀ b : w529675 ν N, HasDerivAt (fun t : ℂ => w385834 (Ω + t • Z) (v749107 b)) (c * w385834 Ω (v749107 b)) 0) → Z = 0

end

def w824741 : Prop := ∀ (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), w421579 Ω → ∀ a, w324956 Ω a none = w385834 Ω a ∧
  ∀ m j, w324956 Ω (a + w502884 m) j = ex (sym a (w502884 m) + (m.1 ⬝ᵥ m.2 : ℤ)) * w324956 Ω a j

def w038650 : Prop := ∀ (g : ℕ) (Ω Ω' : Matrix (Fin g) (Fin g) ℂ), w421579 Ω → Relation.ReflTransGen v155653 Ω Ω' →
  ∃ γ : w618230 (Fin g), γ.v223920 ∧ γ.w891620 Ω Ω'

def w775907 : Prop := ∀ (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), w421579 Ω → ∀ q, ∃ a, v154270 2 a q ∧ w385834 Ω a ≠ 0

def v760493 : Prop := ∃ N R : ℕ → ℕ, Computable N ∧ Computable R ∧
  ∀ g, N g ≠ 0 ∧ 8 ∣ N g ∧ R g ≠ 0 ∧ ∃ F : Set (Matrix (Fin g) (Fin g) ℂ), w769579 (N g) (R g) F

def w449432 : Prop := ∀ (g R : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), R ≠ 0 → w034953 (1 / R) Ω →
  ∀ a j, ‖w324956 Ω a j‖ ≤ (10 * R) ^ (g + 1)

def w735769 : Prop := ∀ (g M : ℕ) (b : w529675 (Fin g) M) (j : Option (Fin g)),
  w277889.w787938 {ξ | w421579 (v348260 M ξ)} (2 * g + 2) fun ξ => j.elim 1 (fun _ => (M : ℂ)) * w324956 (v348260 M ξ) (v749107 b) j

end w595962
