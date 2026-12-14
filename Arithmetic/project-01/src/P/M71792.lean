import P.M43720

namespace w630365

open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain Height Module Matrix Filter

variable {K : w186652} {g h m : ℕ}

namespace w864268

variable {A : w864268 K}

abbrev v801307 (A : w864268 K) : Type := A.v294081 (RingHom.id K)

def w874488.w457520 (c : A.w874488 m) (P : A.v801307) (y : Fin m → K) : Prop :=
  ∃ j, ⊤ ≤ P.left ⁻¹ᵁ c.domain j ∧ y j ≠ 0 ∧ ∀ i, y i = y j * v080867 P.left _ (c.ratio j i)

noncomputable def w874488.v319926 [NumberField K] (c : A.w874488 m) (P : A.v801307) : ℝ :=
  sInf {t | ∃ y, c.w457520 P y ∧ t = logHeight y / finrank ℚ K}

def w874488.w938576 [NumberField K] (c : A.w874488 m) (P : A.v801307) (q : ℝ) : Prop :=
  Tendsto (fun j : ℕ => (c.v319926 (P ^ j) + c.v319926 (P ^ j)⁻¹) / (2 * j ^ 2)) atTop (nhds q)

def IsDense (S : Set A.v801307) : Prop :=
  ∀ O : A.X.left.Opens, (O : Set A.X.left).Nonempty → ∃ Q ∈ S, ⊤ ≤ Q.left ⁻¹ᵁ O

def v577469 (P : A.v801307) : Set A.v801307 := .range fun j : ℤ => P ^ j

def w324889 (P : A.v801307) : Set A.v801307 := .range fun f : A.toGrp ⟶ A.toGrp => P ≫ f.hom.hom

end w864268

open w864268

def w708679 (Λ : AddSubgroup (Fin g → ℂ)) (Ω : w137641 h) (k : ℕ) : Prop := ∃ (N : Matrix (Fin h) (Fin g) ℂ)
  (Q : Matrix (Fin g) (Fin h) ℂ), Q * N = k • 1 ∧ (∀ z ∈ Λ, N *ᵥ z ∈ v610481 Ω) ∧ ∀ z ∈ v610481 Ω, Q *ᵥ z ∈ Λ

def w990715 (c : ℕ → ℕ → ℕ)
    (p : ∀ {K : w186652} [NumberField K] {A : w864268 K}, A.v801307 → ℝ → ℕ → Prop) : Prop :=
  ∀ (K : w186652) [NumberField K] (A : w864268 K) m (X : A.w874488 m) (P : A.v801307) (q : ℝ),
    X.w938576 P q → p P q (c A.v931964 (finrank ℚ K))

def w382763 (c : ℕ → ℕ → ℕ) : Prop := w990715 c fun P q C => (∃ n, 0 < n ∧ n ≤ C ∧ P ^ n = 1) ∨ 1 ≤ C * q

def w893907 (c : ℕ → ℕ → ℕ) : Prop := w990715 c fun {_ _ A} P q C => A.v931964 ≠ 0 → IsDense (w324889 P) →
  ∃ S : Finset _, (∀ w ∉ S, A.w966096 w) ∧ 1 + ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) ≤ C * q

def w636816 (c : ℕ → ℕ → ℕ) : Prop := w990715 c fun {K _ A} P q C => A.v931964 ≠ 0 → IsDense (w324889 P) →
  ∀ σ Λ, A.w248542 σ Λ → let H := C * (q + Real.log |(discr K : ℝ)|)
    (∃ Ω : w137641 (8 * A.v931964), w957564 Λ Ω ∧ w202907 Ω C H) ∧ ∀ Ω, v665085 Λ Ω 1 → w202907 Ω C H

def w577163 (c : ℕ → ℕ → ℕ) : Prop := w990715 c fun {_ _ A} P q C => A.v931964 ≠ 0 →
  IsDense (v577469 P) → ∀ σ Λ, A.w248542 σ Λ →
    ∃ h ≤ 8 * A.v931964, ∃ (Ω : w137641 h) (k : ℕ), 0 < k ∧ k ≤ C ∧ w708679 Λ Ω k ∧ w202907 Ω C (C * q)

def w194368 : Prop := (∀ (K : w186652) [NumberField K] (A : w864268 K), (∃ m, Nonempty (A.w874488 m)) ∧
  ∀ P : A.v801307, v577469 P ⊆ w324889 P ∧ ∀ m (X : A.w874488 m), (∃ y, X.w457520 P y) ∧
    (∀ y, X.w457520 P y → X.v319926 P = logHeight y / finrank ℚ K) ∧ ∃ q, X.w938576 P q) ∧
  w307725 1 fun A => ∃ P : A.v801307, IsDense (v577469 P)

end w630365
