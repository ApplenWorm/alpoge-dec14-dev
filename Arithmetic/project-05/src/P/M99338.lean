import P.M87456
import P.M26525
import P.M56513

namespace w630365

open CategoryTheory AlgebraicGeometry MonObj w387988.w430892 MvPolynomial

def w698173 : Prop :=
  ∀ (K : w186652) (A : w864268 K) (r : ℕ) (c : A.w874488 (r + 1)),
    (∀ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), q.IsHomogeneous m → ∃ Z : Set A.X.left, IsClosed Z ∧
      ∀ P y, c.w806029 P y → (Set.range P.left ⊆ Z ↔ aeval y q = 0)) ∧
    ∀ Y Z : Set A.X.left, IsClosed Y → IsClosed Z →
      (∀ P : A.v294081 (algebraMap K v864631), Set.range P.left ⊆ Y → Set.range P.left ⊆ Z) → Y ⊆ Z

def w743285 : Prop := w351732 → v897773 → w698173 → w570587 →
  w387988.w430892.w849153 → w630365.w849153

def w493976 : Prop := w351732 → w675249 → v897773 → w698173 → w570587 →
  w387988.w430892.w600196 → w630365.w600196

end w630365
