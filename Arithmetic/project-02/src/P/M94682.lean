import P.M74189
import P.M97857

noncomputable section

namespace w439130.w618655

open MvPolynomial Module w902588 w848704 w893729
open w893729.v425721 (w691979)
open scoped Classical

def w050163 : Prop := ∀ (σ : w687479 →+* ℂ) (r m n N : ℕ) (y : ℕ → w687479), w383403 r y → v010796 r (σ ∘ y) (m + 1) n N →
  v319926 (fun i : Fin r => y (2 * i + 1)) ≤ v319926 (fun i : Fin r => y (2 * i)) +
    ht (fun i : Fin (2 * r) => y i) / (m + 1) + (N + 2).factorial

def w493557 : Prop := ∀ (P : Type) [v074912 P] (I J : P → Type) [∀ π, Finite (I π)] [∀ π, Finite (J π)]
  (R : ∀ π, (I π ⊕ J π → ℂ) → Prop) (m : P → ℕ), w133511 I → w133511 J → w065599 (fun π => I π ⊕ J π) R → w733139 m →
  ∃ C : P → ℝ, w733139 C ∧ ∀ π, (∀ (L : Subfield ℂ) (τ : ℂ), v696127 L τ → ∀ s ≠ 0, ∀ t ≠ 0, R π (Sum.elim s t) →
    v858588 L τ t ≤ v858588 L τ s) → ∀ (σ : w687479 →+* ℂ), ∀ s ≠ 0, ∀ t ≠ 0, R π (σ ∘ Sum.elim s t) →
      v319926 t ≤ v319926 s + ht (Sum.elim s t) / (m π + 1) + C π

def w210951 : Prop := ∀ (κ : Type) [Finite κ] (p : MvPolynomial (Option κ) ℤ) (σ : w687479 →+* ℂ) (a : κ → w687479)
  (y : w687479) (t : ℂ), aeval (fun o : Option κ => o.elim y a) p = 0 →
  aeval (fun o : Option κ => o.elim t (σ ∘ a)) p ≠ 0 → ht ![y] ≤ (w467944 p + 1) ^ 2 * (ht a + 1) ∧
    v010040.w066914 fun F _ _ _ => (∀ j, w231743 F (a j)) → ∃ q : Polynomial F, q ≠ 0 ∧ q.natDegree ≤ w467944 p ∧
      Polynomial.aeval y q = 0

def w640419 (p : ∀ (P : Type) [v074912 P] (V κ : P → Type) [∀ π, Finite (κ π)] (_ : ∀ π, κ π → V π),
    (∀ π, (V π → ℂ) → Prop) → Prop) : Prop := ∀ (P : Type) [v074912 P] (V κ : P → Type) [∀ π, Finite (κ π)]
  (a : ∀ π, κ π → V π) (R : ∀ π, (V π → ℂ) → Prop), w133511 κ → w065599 V R → (∀ π, v820467 (a π) (R π)) → p P V κ a R

def w573153 : Prop := w640419 fun P _ V _ _ a R => ∀ (I : P → Type) [∀ π, Finite (I π)] S, w577411 V I S →
  ∃ c : P → ℕ, w733139 c ∧ ∀ π (σ : w687479 →+* ℂ) (y : V π → w687479) v, R π (σ ∘ y) →
    ht (S π ⟨w687479, y, v⟩) ≤ c π * (ht (y ∘ a π) + 1) ∧ v010040.w066914 fun F _ _ _ => (∀ j, w231743 F (y (a π j))) → ∀ i,
      ∃ q : Polynomial F, q ≠ 0 ∧ q.natDegree ≤ c π ∧ Polynomial.aeval (show w687479 from S π ⟨w687479, y, v⟩ i) q = 0

def v462320 : Prop := w640419 fun P _ V _ _ a R => ∀ f, v174850 V f → ∃ C : P → ℝ, w733139 C ∧
  ∀ π (σ : w687479 →+* ℂ) (y : V π → w687479), R π (σ ∘ y) → v010040.w066914 fun F _ _ _ => (∀ j, w231743 F (y (a π j))) →
    ∃ M : ℕ, M ≠ 0 ∧ Real.log M ≤ finrank ℚ F * (C π * (ht (y ∘ a π) + 1)) ∧
      ∀ v : AbsoluteValue w687479 ℝ, IsNonarchimedean v → v M * f π ⟨w687479, y, v⟩ ≤ 1

def v518328 : Prop := w640419 fun P _ V _ _ a R => ∀ f (ε : P → ℝ), w540363 V f → (w733139 fun π => (ε π)⁻¹) →
  ∃ C : P → ℝ, w733139 C ∧ ∀ π, 0 < ε π → (∀ (L : Subfield ℂ) (τ : ℂ), v696127 L τ → ∀ x, R π x →
    0 ≤ v463997 fun b : w267866 L τ => f π ⟨ℂ, x, w691979 b.1⟩) → ∀ (σ : w687479 →+* ℂ) (y : V π → w687479), R π (σ ∘ y) →
      v010040.w066914 fun E _ _ _ => ∀ T : Ext E, (∀ v, w231743 E (y v)) → v999155.v869863 T (fun v => f π ⟨w687479, y, v⟩) ∧
        -(finrank ℚ E * (ε π * ht (y ∘ a π) + C π)) ≤ T.v333875 fun v => f π ⟨w687479, y, v⟩

def w696709 : Prop := v425721.v768034 → v425721.Integral → w634652 → w992787
def w402948 : Prop := v010040.w110534 → v999155.v866444 → w634652 → w050163
def w066444 : Prop := v010040.w110534 → w959077 → w081967 → w285275 → v046268 → w634652 → w050163 → w493557
def w229476 : Prop := v010040.w110534 → v999155.v866444 → w210951
def w063110 : Prop := v010040.w110534 → v999155.v850939 → w081967 → w285275 → v352400 → w210951 → w573153
def w317058 : Prop := v010040.w110534 → v425721.w338622 → w983855 → w573153 → v462320
def w276543 : Prop := w900823 → v010040.w110534 → v999155.v866444 → w081967 → w285275 → w983855 → w493557 →
  w573153 → v518328

end w439130.w618655
