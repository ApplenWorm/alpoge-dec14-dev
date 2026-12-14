module
public import P.M24409

@[expose] public section

noncomputable section

namespace w387988.w206840

open NumberField IsDedekindDomain Module Polynomial w351061 w439130.V.w618655

def w124789 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (P : F[X]) (n : ℕ) (b : ℝ) (x : F), P.natDegree ≤ n →
    (∀ k, ht (P.coeff k) ≤ b) → ht (P.eval x) ≤ n * ht x + (n + 1) * (b + 1)

def w379277 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q : ℚ) (g : ℕ),
    (w684569 g q → ht (q : F) ≤ g) ∧ (ht (q : F) ≤ g → w684569 (3 ^ g) q)

def w133961 : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (P : F[X])
    (n : ℕ) (b : ℝ) (ρ : L), P ≠ 0 → P.natDegree ≤ n → (∀ k, ht (P.coeff k) ≤ b) →
      aeval ρ P = 0 → ht ρ ≤ 2 * (n + 1) * b + 1

def w276216 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (Y : Finset F) (b : ℝ), (∀ y ∈ Y, ht y ≤ b) →
    ∃ S : Finset (HeightOneSpectrum (𝓞 F)), w698540 S ≤ 2 * Y.card * b ∧
      ∀ v ∉ S, ∀ y ∈ Y, y ≠ 0 → v.valuation F y = 1

def w657313 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ]
    (M : Matrix ι κ F) (c : ι → F) (b : ℝ), 0 ≤ b → (∀ i j, ht (M i j) ≤ b) →
      (∀ i, ht (c i) ≤ b) → (∃ x, M.mulVec x = c) → ∃ x, M.mulVec x = c ∧
        ∀ j, ht (x j) ≤ (8 * ((Fintype.card κ : ℝ) + 1)) ^ Fintype.card ι * (b + 1)

def w651457 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (s : Multiset F) (b : ℝ), 0 ≤ b → (∀ r ∈ s, ht r ≤ b) →
    ∀ k, ht ((s.map fun r => X - C r).prod.coeff k) ≤ 2 ^ s.card * (b + 1)

def w957452 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι]
    (p : ι → MvPolynomial (Fin 2) F) (n : ℕ) (b : ℝ), 0 ≤ b → (∀ j, (p j).totalDegree ≤ n) →
      (∀ j m, ht ((p j).coeff m) ≤ b) → Real.log (max (Height.mulHeightBound p) 1) ≤
        finrank ℚ F * (((n : ℝ) + 1) ^ 2 * (1 + Fintype.card ι * b))

def w819450 (G : ℕ → ℕ) : Prop :=
  ∀ (g k : ℕ) (F : Type) [Field F] [NumberField F] (A B D : F[X]), k ≤ g → w499515 g A →
    w499515 g B → w499515 g D →
    (∃ u v : F[X], u.natDegree ≤ k ∧ v.natDegree ≤ k ∧ u * A + v * B = D) →
      ∃ u v : F[X], u.natDegree ≤ k ∧ v.natDegree ≤ k ∧ w499515 (G g) u ∧
        w499515 (G g) v ∧ u * A + v * B = D

def w246625 : Prop := ∀ G G', Lift G G' → w657313 → w819450 G'

def w820417 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (A B : F[X]), w499515 g A →
    w499515 g B → IsCoprime A B →
      ∃ u v : F[X], w499515 (G g) u ∧ w499515 (G g) v ∧ u * A + v * B = 1

def w995485 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (A q : F[X]), A ≠ 0 → w499515 g A →
    w499515 g (A * q) → w499515 (G g) q

def w944590 : Prop :=
  ∀ G G', Lift G G' → w819450 G → w820417 G' ∧ w995485 G'

def w878810 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (P Q : F[X]), P ≠ 0 → w499515 g P →
    Q.Monic → Q ∣ P → w499515 (G g) Q

def w328014 : Prop :=
  ∀ G G', Lift G G' → w133961 → w651457 → w878810 G'

def w891078 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (α : F), finrank ℚ F ≤ g → ht α ≤ g →
    ∃ (f : ℤ[X]) (c : ℚ), c ≠ 0 ∧ w694128 (G g) f ∧
      f.map (Int.castRingHom ℚ) = C c * minpoly ℚ α

def w357917 : Prop := ∀ G G', Lift G G' → w891078 G'

def w016402 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (P : F[X]), finrank ℚ F ≤ g →
    w499515 g P → P.Separable → ∃ f : ℤ[X], w694128 (G g) f ∧
      (f.map (Int.castRingHom ℚ)).Separable ∧ P ∣ f.map (Int.castRingHom F)

def w243638 : Prop :=
  ∀ G G', Lift G G' → w133961 → w891078 G → w016402 G'

def w689394 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
    {x : F | ht x ≤ g}.encard ≤ G g

def w322523 : Prop := ∀ G G', Lift G G' → w891078 G → w689394 G'

def w068268 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (P : MvPolynomial (Fin 2) F)
    (Q : Fin 2 → MvPolynomial (Fin 2) F), w602223 g P → (∀ i, w602223 g (Q i)) →
      w602223 (G g) (MvPolynomial.bind₁ Q P)

def w224610 : Prop := ∀ G G', Lift G G' → w068268 G'

def w274777 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (Q : MvPolynomial (Fin 2) ℚ), Q ≠ 0 → Q.totalDegree ≤ g →
    (∀ m, w684569 g (Q.coeff m)) → ∀ t : Fin 2 → ℚ, MvPolynomial.eval t Q = 0 →
      w536890 (G g) t

def w984918 : Prop := ∀ G G', Lift G G' → w274777 G'

def w682805 (F : Type) [Field F] [NumberField F] (G : ℕ → ℕ) (g₀ : ℕ) : Prop :=
  ∀ (g : ℕ) (P : F[X]), g₀ ≤ g → w499515 g P → P.Separable → ∀ x : F, P.eval x ≠ 0 →
    ((P.natDegree : ℝ) - 1 - 1 / ((g : ℝ) + 1)) * ht x ≤ w654998 P x + G g

def w658957 : Prop :=
  ∀ G G', Lift G G' → w124789 → w133961 → w016402 G → w995485 G →
    ∀ (F : Type) [Field F] [NumberField F] (g₀ : ℕ), finrank ℚ F ≤ g₀ → w755757 F G g₀ →
      w682805 F G' g₀

def w429915 (F : Type) [Field F] [NumberField F] (G : ℕ → ℕ) (g₀ : ℕ) : Prop :=
  ∀ (g : ℕ) (R : Finset F), g₀ ≤ g → R.card ≤ g → (∀ ρ ∈ R, ht ρ ≤ g) → ∀ x ∉ R,
    ((R.card : ℝ) - 1 - 1 / ((g : ℝ) + 1)) * ht x ≤ w757555 R x + G g

def w066739 : Prop :=
  ∀ G G', Lift G G' → w651457 → ∀ (F : Type) [Field F] [NumberField F] (g₀ : ℕ),
    w682805 F G g₀ → w429915 F G' g₀

def w716668 : Prop :=
  ∀ A : ℕ → ℕ → ℕ → ℕ → ℕ,
    (Computable fun p : ℕ × ℕ × ℕ × ℕ => A p.1 p.2.1 p.2.2.1 p.2.2.2) → Computable (w034933 A)

def w975052 : Prop :=
  ∀ G : ℕ → ℕ, Computable G → (∀ k, Computable (w128037 G k)) ∧ Computable (w126701 G)

end w387988.w206840
