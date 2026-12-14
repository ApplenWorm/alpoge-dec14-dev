import P.M84867
import P.M52505

namespace w630365

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial w387988.w430892
  w387988.w607049 w439130.V.w618655

namespace w864268.w874488
variable {K : w186652} {A : w864268 K} {r : ℕ} (c : A.w874488 (r + 1))

def w534570 (g : ℕ) (θ : K) : Prop :=
  IntermediateField.adjoin ℚ {θ} = ⊤ ∧ w536890 g (fun _ : Unit => θ) ∧
    ∃ (m n : ℕ) (ρ : Fin m → MvPolynomial (Fin (r + 1)) K)
      (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) K), m + n + r ≤ g ∧ v178736 ρ ∧
      (∀ i, v686540 g θ (ρ i)) ∧ (∀ j l, ∃ q, v992012 g q ∧
        aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) q = law j l) ∧ c.w798751 Set.univ law ∧
      ∀ (f : MvPolynomial (Fin (r + 1)) K) (e : ℕ), f.IsHomogeneous e →
        ((∀ P y, c.w806029 P y → aeval y f = 0) ↔ ∀ j, ∃ N, X j ^ N * f ∈ Ideal.span (Set.range ρ))

def w635951 (a : ℕ) (H : Subgroup (A.v294081 (algebraMap K v864631))) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra v864631 L) (o : Fin (r + 1)) (b : Fin (r + 1) → L)
    (T : Finset (Fin (r + 1))), b o = 1 ∧ AlgebraicIndependent v864631 (fun t : T => b t) ∧
    (∀ l, w854558 a (fun t : T => b t) (b l)) ∧ ∀ P y, c.w806029 P y → (P ∈ H ↔
      ∀ (q : MvPolynomial (Fin (r + 1)) v864631) (e : ℕ), q.IsHomogeneous e → aeval b q = 0 → aeval y q = 0)

end w864268.w874488

def w575135 (α : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (K : w186652) [NumberField K] (θ : K) (A : w864268 K) (r : ℕ) (c : A.w874488 (r + 1)), c.w534570 g θ →
    ∀ (κ : Type) (σ : κ → MvPolynomial (Fin (r + 1)) K), v178736 σ → (∀ i, v686540 g θ (σ i)) →
    ∀ (F : w186652) [NumberField F], K ≤ F → ∀ (P : A.v294081 (algebraMap K v864631)) (x : Fin (r + 1) → v864631) (n : ℕ)
      (z : Fin (r + 1) → F), c.w806029 P x → (∀ i, aeval x (σ i) = 0) → n ≠ 0 →
      c.w806029 (P ^ n) (fun l => z l) → ∃ (H : Subgroup (A.v294081 (algebraMap K v864631)))
        (Q : A.v294081 (algebraMap K v864631)) (F' : w186652) (_ : NumberField F') (y : Fin (r + 1) → F'),
        c.w635951 (α (g + finrank ℚ F)) H ∧ F ≤ F' ∧ c.w806029 Q (fun l => y l) ∧ Q⁻¹ * P ∈ H ∧
        (∀ b ∈ H, ∀ w, c.w806029 (Q * b) w → ∀ i, aeval w (σ i) = 0) ∧
        finrank ℚ F' ≤ α (g + finrank ℚ F) ∧ logHeight y ≤ α (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w467001 (α : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (K : w186652) [NumberField K] (θ : K) (A : w864268 K) (r : ℕ) (c : A.w874488 (r + 1)), c.w534570 g θ →
    ∀ (n : ℕ) (σ : Fin n → MvPolynomial (Fin (r + 1)) K) (e : ℕ), n ≤ g → (∀ i, (σ i).IsHomogeneous e) →
    (∀ i, v686540 g θ (σ i)) → ∀ (F : w186652) [NumberField F] (h : K ≤ F) (P : A.v294081 (algebraMap K v864631))
      (z : Fin (r + 1) → F), c.w806029 P (fun l => z l) → (∃ i, eval₂ (IntermediateField.inclusion h : K →+* F) z (σ i) ≠ 0) →
      ∀ V : Finset (FinitePlace F), v231767 e z (fun i => eval₂ (IntermediateField.inclusion h : K →+* F) z (σ i)) V ≤
        (1 / (g + 1) : ℝ) * logHeight z + α g * ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) +
          α (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w574681 (α : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (K : w186652) [NumberField K] (θ : K) (A : w864268 K) (r : ℕ) (c : A.w874488 (r + 1)), c.w534570 g θ →
    ∀ (s : MvPolynomial (Fin (r + 1)) K) (e : ℕ), s.IsHomogeneous e → v686540 g θ s →
    (∃ P y, c.w806029 P y ∧ aeval y s ≠ 0) →
    (∀ (f : MvPolynomial (Fin (r + 1)) K) (m : ℕ), f.IsHomogeneous m →
      (∀ P y, c.w806029 P y → aeval y s = 0 → aeval y f = 0) → ∀ j, ∃ t : MvPolynomial (Fin (r + 1)) K,
        ∀ P y, c.w806029 P y → y j = 1 → aeval y f = aeval y (s * t)) →
    ∃ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), v686540 (α g) θ q ∧ q.IsHomogeneous m ∧
      (∃ P y, c.w806029 P y ∧ aeval y q ≠ 0) ∧ ∀ (F : w186652) [NumberField F] (h : K ≤ F)
      (P : A.v294081 (algebraMap K v864631)) (z : Fin (r + 1) → F), c.w806029 P (fun l => z l) →
      (∃ H : Subgroup (A.v294081 (algebraMap K v864631)), Infinite H ∧
        ∀ b ∈ H, ∀ y, c.w806029 (P * b) y → aeval y q = 0) ∨
        (e - 1 / (g + 1) : ℝ) * logHeight z ≤ w166684 z (eval₂ (IntermediateField.inclusion h : K →+* F) z s) e +
          α (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w640450 (α : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (K : w186652) [NumberField K] (θ : K) (A : w864268 K) (r : ℕ) (c : A.w874488 (r + 1)), c.w534570 g θ →
    ∀ (n : ℕ) (σ : Fin n → MvPolynomial (Fin (r + 1)) K) (e : ℕ), n ≤ g → (∀ i, (σ i).IsHomogeneous e) →
    (∀ i, v686540 g θ (σ i)) → ∀ W : Set A.X.left, IsClosed W →
    (∀ P y, c.w806029 P y → (∀ i, aeval y (σ i) = 0) → Set.range P.left ⊆ W) →
    (∀ Y ⊆ W, IsClosed Y → IsIrreducible Y → ∃ Y', IsClosed Y' ∧ IsIrreducible Y' ∧ Y ⊂ Y' ∧ Y' ≠ Set.univ) →
    ∃ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), v686540 (α g) θ q ∧ q.IsHomogeneous m ∧
      (∃ P y, c.w806029 P y ∧ aeval y q ≠ 0) ∧ ∀ (F : w186652) [NumberField F] (h : K ≤ F)
      (P : A.v294081 (algebraMap K v864631)) (z : Fin (r + 1) → F), c.w806029 P (fun l => z l) →
      (∃ H : Subgroup (A.v294081 (algebraMap K v864631)), Infinite H ∧
        ∀ b ∈ H, ∀ y, c.w806029 (P * b) y → aeval y q = 0) ∨
        (e - 1 / (g + 1) : ℝ) * logHeight z ≤ logHeight (fun i => eval₂ (IntermediateField.inclusion h : K →+* F) z (σ i)) +
          α (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w765730 : Prop :=
  ∀ (K : w186652) [NumberField K] (A : w864268 K) (r : ℕ) (c : A.w874488 (r + 1)) (n : ℕ)
    (σ : Fin n → MvPolynomial (Fin (r + 1)) K), ∃ g θ, c.w534570 g θ ∧ ∀ i, v686540 g θ (σ i)

end w630365
