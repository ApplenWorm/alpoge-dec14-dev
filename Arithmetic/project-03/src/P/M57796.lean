import P.M48523

namespace w595962

open w807688 AlgebraicGeometry CategoryTheory NumberField Height

structure w874488 {K : Type} [Field K] (X : Over (Spec (.of K))) (ι : Type) where
  domain : ι → X.left.Opens
  ratio : ∀ j, ι → Γ(X.left, domain j)
  affine : ∀ j, IsAffineOpen (domain j)
  cover : ⨆ j, domain j = ⊤
  w614925 : ∀ j, ratio j j = 1
  inf_eq : ∀ i j, domain j ⊓ domain i = X.left.basicOpen (ratio j i)
  ratio_mul : ∀ (R : Type) [CommRing R] (P : Spec (.of R) ⟶ X.left) i j k, ⊤ ≤ P ⁻¹ᵁ domain i →
    ⊤ ≤ P ⁻¹ᵁ domain j → ev P (domain j) (ratio j k) = ev P (domain j) (ratio j i) * ev P (domain i) (ratio i k)
  generate : ∀ j (s : Γ(X.left, domain j)), ∃ p : MvPolynomial ι K, ∀ (R : Type) [CommRing R]
    (e : K →+* R) (P : spec e ⟶ X), ⊤ ≤ P.left ⁻¹ᵁ domain j →
      ev P.left (domain j) s = p.eval₂ e fun i => ev P.left (domain j) (ratio j i)

def w874488.w375031 {K : Type} [Field K] {X : Over (Spec (.of K))} {ι : Type} (c : w874488 X ι) {R : Type}
    [CommRing R] (P : Spec (.of R) ⟶ X.left) (x : ι → R) : Prop :=
  ∃ j, ⊤ ≤ P ⁻¹ᵁ c.domain j ∧ IsUnit (x j) ∧ ∀ i, x i = x j * ev P (c.domain j) (c.ratio j i)

def w990486 (H : ℕ) (R : List (List ℤ)) {K : Type} [Field K] [NumberField K] (x : K) : Prop :=
  logHeight₁ x ≤ H ∧ ∃ l ∈ R, (∃ a ∈ l, a ≠ 0) ∧ l.foldr (fun (a : ℤ) s => a + x * s) 0 = 0

def w811898 (H : ℕ) {K : w870640} (p : K → Prop) (A : w589644 K) : Prop :=
  ∃ m ≤ H, ∃ d ≤ H, ∃ (c : w874488 A.X (Fin m)) (o : Fin m → K) (S : Set ((Fin d → Fin m) → K)),
    c.w375031 (0 : w207321 A).v207258 (fun i => o i) ∧ (∀ i, p (o i)) ∧ (∀ Q ∈ S, ∀ μ, p (Q μ)) ∧
      ∀ y : Fin m → w340002, (∃ P : w207321 A, c.w375031 P.v207258 y) ↔
        y ≠ 0 ∧ ∀ Q ∈ S, ∑ μ, (Q μ : w340002) * ∏ j, y (μ j) = 0

def w816734 (β : ℕ → ℕ) : Prop := ∃ (H : ℕ → ℕ) (R : ℕ → List (List ℤ)), Computable H ∧ Computable R ∧
  ∀ (n : ℕ) (K : w870640) [NumberField K] (A : w589644 K), Module.finrank ℚ K ≤ β n → dim A ≤ β n →
    Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → (∀ (w : w793557 K) (E : v200799 w), n < E.p → w966096 A w) →
      w811898 (H n) (w990486 (H n) (R n)) A

def w674200 : Prop := ∀ (K : w870640) (A B : w589644 K) (ι : Type) (c : w874488 A.X ι) (c' : w874488 B.X ι) (o : ι → w340002),
  (∀ y : ι → w340002, (∃ P : w207321 A, c.w375031 P.v207258 y) ↔ ∃ Q : w207321 B, c'.w375031 Q.v207258 y) →
    c.w375031 (0 : w207321 A).v207258 o → c'.w375031 (0 : w207321 B).v207258 o → w926949 A B

def w237076 : Prop :=
  (w313156.v878938 → ∀ b, w816734 fun _ => b) ∧ (w313156.w547078 → w816734 id) ∧ w674200

end w595962
