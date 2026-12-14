import P.M48523

namespace w595962

open Matrix w807688 NumberField CategoryTheory AlgebraicGeometry

abbrev w200342 : Type := ∀ N : ℕ+, ZMod N

abbrev v589840 (g : ℕ) : Type := Fin g ⊕ Fin g

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {G : Type} [Group G]

structure w223412 (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) (k : ℕ) : Prop where
  alternating : Eᵀ = -E
  positive : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef
  exponent : ∃ E' : Matrix κ κ ℤ, E' * E = k • 1

def w071226 (j : Matrix κ κ ℝ) (d : ℕ) : Prop :=
  ∀ φ : w731685 j →+ ℤ, ∃ b : w731685 j, ∀ a : w731685 j, (a * b : Matrix κ κ ℤ).trace = d * φ a

def v551114 (j j' : Matrix κ κ ℝ) (a : Matrix κ κ ℤ) : Prop := a.map (↑) * j = j' * a.map (↑)

def w290905 (r r' : Matrix κ κ w200342) (a a' : Matrix κ κ ℤ) : Prop := r' * a.map (↑) = a'.map (↑) * r

def w403993 (r : Matrix κ κ w200342) (c : w200342) (E E' : Matrix κ κ ℤ) : Prop :=
  rᵀ * E'.map (↑) * r = c • E.map (↑)

def w130651 (j : Matrix κ κ ℝ) (ρ : G →* Matrix κ κ w200342) (χ : G →* w200342) (E : Matrix κ κ ℤ) : Prop :=
  (∀ s, ∃ E' : Matrix κ κ ℤ, E'ᵀ = -E' ∧ (jᵀ * E'.map ((↑) : ℤ → ℝ)).PosDef ∧ w403993 (ρ s) (χ s) E E') ∧
    ∀ s, (ρ s).map (· 16) = 1 → χ s 16 = 1 → w403993 (ρ s) (χ s) E E

end

def w063272 {K : w870640} (χ : v419327 K →* w200342) : Prop :=
  ∀ (s : v419327 K) (N : ℕ+) (ζ : w340002), ζ ^ (N : ℕ) = 1 → s.1 ζ = ζ ^ (χ s N).val

structure w683817 {K : w870640} (A : w589644 K) (e : w340002 →+* ℂ) (g : ℕ) where
  w667821 : A.X.left.Opens
  parameter : Fin g → Γ(A.X.left, w667821)
  exp : (Fin g → ℂ) →+ w300491 A (e.comp (algebraMap K w340002))
  period : Matrix (Fin g) (v589840 g) ℂ
  complex : Matrix (v589840 g) (v589840 g) ℝ
  torsion : (v589840 g → ℚ) →+ w207321 A
  law : v419327 K →* Matrix (v589840 g) (v589840 g) w200342
  dim_eq : dim A = g
  w930496 : w236420 parameter exp
  w154870 : w836993 period complex
  kernel : ∀ z, exp z = 0 ↔ ∃ m : v589840 g → ℤ, z = period *ᵥ fun i => (m i : ℂ)
  map_torsion : ∀ q, w300491.map A e rfl (torsion q) = exp (period *ᵥ fun i => (q i : ℂ))
  w151986 : ∀ (s : v419327 K) (N : ℕ+) (m m' : v589840 g → ℤ),
    s • torsion (fun i => m i / N) = torsion (fun i => m' i / N) ↔
      (law s).map (· N) *ᵥ (fun i => (m i : ZMod N)) = fun i => (m' i : ZMod N)

def w506796 : Prop := ∀ (K : w870640) [NumberField K], (∃ χ : v419327 K →* w200342, w063272 χ) ∧
  ∀ (A : w589644 K) (e : w340002 →+* ℂ), Nonempty (w683817 A e (dim A)) ∧ ∀ g (F : w683817 A e g) (N : ℕ+),
    ∃ Z : Finset w340002, ∀ s : v419327 K, (∀ z ∈ Z, s.1 z = z) → (F.law s).map (· N) = 1

def v314152 : Prop := ∀ (K : w870640) [NumberField K] (A B : w589644 K) (e : w340002 →+* ℂ) (g : ℕ) (F : w683817 A e g)
  (F' : w683817 B e g) (a : Matrix (v589840 g) (v589840 g) ℤ), v551114 F.complex F'.complex a →
    (∀ s, ∃ a', v551114 F.complex F'.complex a' ∧ w290905 (F.law s) (F'.law s) a a') ∧
      (IsUnit a → (∀ s, w290905 (F.law s) (F'.law s) a a) → ∃ (f : A.X ≅ B.X) (φ : w207321 A →+ w207321 B),
        (∀ P, (φ P).hom = P.hom ≫ f.hom) ∧ ∀ q, φ (F.torsion q) = F'.torsion (a.map (↑) *ᵥ q))

def w637974 : Prop := ∀ (K : w870640) [NumberField K] (A : w589644 K) (e : w340002 →+* ℂ) (g : ℕ) (F : w683817 A e g) χ,
  w063272 χ → ∀ E k, w223412 F.complex E k → w130651 F.complex F.law χ E

def w002739 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
  [Fintype G] (j : Matrix κ κ ℝ) (α : G →* RingAut (w731685 j)) (E : G → Matrix κ κ ℤ) (t : ℕ), Fintype.card κ ≤ t →
  Fintype.card G ≤ t → w071226 j t.factorial → (∀ s, w223412 j (E s) t.factorial) →
  (∀ s a, (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace) →
  (∀ γ s u (a b : w731685 j), E u * b = (a : Matrix κ κ ℤ)ᵀ * E s →
    E (γ * u) * α γ b = (α γ a : Matrix κ κ ℤ)ᵀ * E (γ * s)) →
  ∃ (r : ℕ) (y : Fin r → w731685 j),
    w223412 j (∑ k, ∑ s, (α s (y k) : Matrix κ κ ℤ)ᵀ * E s * α s (y k)) (H t).factorial

def v434344 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
  (j : Matrix κ κ ℝ) (ρ : G →* Matrix κ κ w200342) (χ : G →* w200342) (E : Matrix κ κ ℤ) (t : ℕ),
  Fintype.card κ ≤ t → w071226 j t.factorial → w223412 j E t.factorial → w130651 j ρ χ E →
  (∀ s a, v551114 j j a → ∃ a', v551114 j j a' ∧ w290905 (ρ s) (ρ s) a a') →
  ∃ E', w223412 j E' (H t).factorial ∧ ∀ s, w403993 (ρ s) (χ s) E' E'

def w789507 : Prop := ∃ B : ℕ → ℕ, Computable B ∧ ∀ (n : ℕ) (K : w870640) [NumberField K] (G : Type) [Monoid G]
  [Fintype G], Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → Fintype.card G ≤ n →
  ∃ S : Finset (v419327 K →* G), S.card ≤ B n ∧ ∀ ρ : v419327 K →* G,
    (∃ Z : Finset w340002, ∀ s : v419327 K, (∀ z ∈ Z, s.1 z = z) → ρ s = 1) →
    (∀ (w : w793557 K) (E : v200799 w) (s : v419327 K), n < E.p → w963085 E.e 1 s.1 → ρ s = 1) → ρ ∈ S

end w595962
