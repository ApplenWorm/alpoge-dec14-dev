module
public import P.M07633

@[expose] public section

noncomputable section

namespace w439130.w584307

open Polynomial Real Module NumberField IsDedekindDomain w351061

def w828463 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (p : ℤ[X]) (n : ℕ) (α : Fin n → L)
    (v : HeightOneSpectrum (𝓞 L)) (i j k l : Fin n), p ≠ 0 → w905247 p α →
    v.valuation L (p.discr : L) = 1 → i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      v.valuation L (w546613 (α i) (α j) (α k) (α l)) = 1 ∧
        v.valuation L (w546613 (α i) (α j) (α k) (α l) - 1) = 1

def w014365 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (D : ℤ) (x : L), D ≠ 0 →
    (∀ v : HeightOneSpectrum (𝓞 L), v.valuation L (D : L) = 1 →
      v.valuation L x = 1 ∧ v.valuation L (x - 1) = 1) →
    w647290 x ≤ log |(D : ℝ)|

def w262868 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (σ : L →+* ℂ) (x : L),
    log ‖σ x‖ ≤ finrank ℚ L * ht x

def w004610 : Prop :=
  ∀ (p : ℤ[X]) (n : ℕ), p.natDegree = n → 1 ≤ n →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (α : Fin n → L) (σ : L →+* ℂ),
      w905247 p α ∧ IntermediateField.adjoin ℚ (Set.range α) = ⊤ ∧ finrank ℚ L ≤ n.factorial ∧
        w905247 p fun i => σ (α i)

def w536675 : Prop := ∀ (d : ℕ) (ε A A' : ℝ), w588642 d ε A → A ≤ A' → w588642 d ε A'

def w194926 : Prop :=
  ∀ (n : ℕ) (A : ℝ), 3 ≤ n → 0 ≤ A → (∀ d, 1 ≤ d → d ≤ n.factorial → w588642 d 1 A) → w947308 →
    ∀ p : ℤ[X], p.natDegree = n → p.discr ≠ 0 →
      ∃ α : Fin n → ℂ, w905247 p α ∧
        ∀ i j k l : Fin n, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
          ‖w546613 (α i) (α j) (α k) (α l)‖ ≤
            exp (n.factorial * (2 + A * n.factorial * (1 + 2 * log n.factorial)) *
              log |(p.discr : ℝ)| + n.factorial * A)

def w054008 : Prop :=
  w004610 → w603105 → w828463 → w014365 → w262868 →
    w194926

def w828717 : Prop :=
  ∀ (n : ℕ) (A : ℝ) (D : ℤ), 3 ≤ n → 0 ≤ A → D ≠ 0 →
    w136793 n (n.factorial * (2 + A * n.factorial * (1 + 2 * log n.factorial)) *
      log |(D : ℝ)| + n.factorial * A) D ≤ w041594 n A * |(D : ℝ)| ^ w215391 n A

def w751395 : Prop :=
  ∀ (n : ℕ) (A : ℝ), 3 ≤ n → 0 ≤ A → (∀ d, 1 ≤ d → d ≤ n.factorial → w588642 d 1 A) → w947308 →
    w632150 n (w041594 n A) (w215391 n A)

def w834199 : Prop := w749741 → w194926 → w828717 → w751395

def w701674 : Prop := w632150 2 1 1

def w148536 : Prop :=
  ∀ (n : ℕ) (C e C' e' : ℝ), w632150 n C e → 0 ≤ C → C ≤ C' → e ≤ e' → w632150 n C' e'

def w979813 : Prop :=
  w701674 → w536675 → w751395 → v419420 → w947308 → w120715

def w739592 : Prop :=
  w701674 → w536675 → w148536 → w751395 → w593162 → w947308 →
    w909717

end w439130.w584307
