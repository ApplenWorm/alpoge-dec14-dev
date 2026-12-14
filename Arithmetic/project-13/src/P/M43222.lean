import P.M83699

noncomputable section
namespace w439130.w906888
open NumberField Module

section w991617
variable (F : Type) [Field F] [NumberField F]
def v436608 : ℕ := Nat.clog 2 (finrank ℚ F) + 2
def w740804 : ℝ := Real.log (3 * w640820 F) + w836812 F
end w991617

def v080867 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (c : Finset (Fin r) → ℤ) : R :=
  ∑ J, (c J : R) * w733528 s ∅ J

structure w899539 {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F) (Λ : ℝ) :
    Prop where
  lift : ∀ x : 𝓞 F, ∃ c, v080867 s c = x ∧ ∀ J, |(c J : ℝ)| ≤ Real.exp Λ * (1 + house (x : F))
  w305471 : ∀ x : Finset (Fin r) → ℝ, (∀ φ : F →+* ℂ, ∑ J,
      (x J : ℂ) * w733528 (fun i => φ (s i)) ∅ J = 0) →
    ∃ c, v080867 s c = 0 ∧ ∀ J, |x J - c J| ≤ Real.exp Λ

def w482603 : Prop := ∀ (F : Type) [Field F] [NumberField F],
    ∃ (r : ℕ) (s : Fin r → 𝓞 F), r ≤ 7 * v436608 F ∧
  (∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp (200 * v436608 F * w740804 F)) ∧
  w899539 s (10 ^ 5 * v436608 F ^ 2 * w740804 F)

def w246914 {R : Type} [CommRing R] {r m : ℕ} (s : Fin r → R)
    (g : Matrix (w489830 m r) (w489830 m r) R) (I : w489830 m r)
    (c : Finset (Fin r) → ℤ) : R := ∑ I', g I I' * ∑ J, (c J : R) * w733528 s I'.1 J

def w548576 {r : ℕ} (ℓ : ℝ) (c : Finset (Fin r) → ℤ) (B : ℝ) : Prop :=
  ∀ J, |(c J : ℝ)| * Real.exp (ℓ * J.card) ≤ B

structure w579768 {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F) (m : ℕ)
    (ℓ H E : ℝ) where
  g : Matrix (w489830 m r) (w489830 m r) (𝓞 F)
  unit : IsUnit g.det
  adapted : ∀ I I', g I I' ≠ 0 → I'.1.card ≤ I.1.card
  rank : w489830 m r → ℕ
  rank_inj : Function.Injective rank
  step : w489830 m r → 𝓞 F
  w589762 : ∀ I, step I ≠ 0 ∧ house ((step I : 𝓞 F) : F) ≤ Real.exp H
  wt : w489830 m r → ℝ
  w569586 : ∀ I, |wt I| ≤ H
  shift : ∀ I (N : ℤ), ∃ c, v080867 s c = 0 ∧ w246914 s g I c = N * step I ∧
      (∀ I', rank I < rank I' → w246914 s g I' c = 0) ∧
    w548576 ℓ c (|(N : ℝ)| * Real.exp (wt I) + Real.exp H)
  total : ∑ I, ((m : ℝ) - I.1.card) * (wt I - ℓ * I.1.card) ≤ E

structure w535074 (F : Type) [Field F] [NumberField F] (n K : ℕ) (H T : ℝ) where
  r : ℕ
  r_le : r ≤ 40 * n * v436608 F
  s : Fin r → 𝓞 F
  ℓ : ℝ
  w671160 : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ
  weight : 0 ≤ ℓ ∧ ℓ * r ≤ H
  off : ∀ i (v : ℤ), |v| ≤ K → s i ≠ v
  lift : ∀ x : 𝓞 F, ∃ c, v080867 s c = x ∧ w548576 ℓ c (Real.exp T * house (x : F) + Real.exp H)
  flag : ∀ m, m ≤ n → w579768 s m ℓ H (n ^ 5 * w740804 F + T)

def w618856 (F : Type) [Field F] [NumberField F] (n K : ℕ) : ℝ :=
  10 ^ 12 * n ^ 6 * v436608 F ^ 2 * (w740804 F + Real.log (K + 1))
def w213190 (F : Type) [Field F] [NumberField F] (n : ℕ) : ℝ := (100 * n * v436608 F) ^ (n + 3)

def w894115 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n K : ℕ), 0 < n →
  Nonempty (w535074 F n K (w618856 F n K) (w213190 F n))

end w439130.w906888
