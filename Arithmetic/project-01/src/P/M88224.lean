import P.M18848
import P.M68135

namespace w595962

open w242173.K Matrix w807688 NumberField MvPolynomial

def w696800 (ζ : w340002) {g N M s : ℕ} (w : w529675 (Fin g) s → w529675 (Fin g) N → w340002) : Prop := ∃ (e : w340002 →+* ℂ) (Ω : _) (κ : ℂ),
  e ζ = ex (1 / M ^ 2) ∧ w421579 Ω ∧ κ ≠ 0 ∧ ∀ l b, v779970 N Ω (v422919 M (w561525.up l)) b = κ * e (w l b)

abbrev w920138 (g k : ℕ) : Type := w529675 (Fin g) (16 * k * w019135 g k)

def w289046 (g q d : ℕ) : ℕ := w100696 g (16 * q) * d + 8 * d + d * d + 1

namespace w838412
variable {g k m m' : ℕ} (c : w838412 g k m) (c' : w838412 g k m')

structure w514595 (ζ : w340002) (q R : ℕ) : Prop where
  dvd : q * q * R.factorial ∣ k
  exponent : ∀ a, (∃ t, w561525.up a = q • t) → a ∈ c.classes
  table : w696800 ζ (M := w019135 g k) c.table

def w231021 (q d : ℕ) (S : Set (w920138 g k × w920138 g k)) : Prop :=
  (∀ l, (∃ t, w561525.up l = q • t) → ∃ l', (l, l') ∈ S) ∧ ∃ G : Fin m' → (Fin d → Fin m) → w340002,
    (∃ i, ∑ μ, G i μ * ∏ t, c.origin (μ t) ≠ 0) ∧ ∀ p ∈ S, ∀ i j,
      (∑ μ, G i μ * ∏ t, c.value (μ t) p.1) * c'.value j p.2 = (∑ μ, G j μ * ∏ t, c.value (μ t) p.1) * c'.value i p.2

def w891620 (s : RingAut w340002) (l l' : w920138 g k) : Prop :=
  ∀ i j, s (c.value i l) * c.value j l' = s (c.value j l) * c.value i l'

structure v926264 (K : w870640) (q d : ℕ) (S : Set (w920138 g k × w920138 g k)) : Prop where
  zero : ∃ p ∈ S, w561525.up p.1 = 0 ∧ w561525.up p.2 = 0
  double : ∀ p ∈ S, ∃ p' ∈ S, (∃ t, w561525.up p'.1 = 2 • (w561525.up p.1 + (8 * k * w019135 g k) • t)) ∧
    ∃ t, w561525.up p'.2 = 2 • (w561525.up p.2 + (8 * k * w019135 g k) • t)
  w050415 : ∀ s : v419327 K, ∀ p ∈ S, ∃ p' ∈ S, c.w891620 s.1 p.1 p'.1 ∧ c'.w891620 s.1 p.2 p'.2
  forward : c.w231021 c' q d S
  backward : c'.w231021 c q d (Prod.swap ⁻¹' S)

def w403563 (K : w870640) (q d : ℕ) : Prop := ∃ S, c.v926264 c' K q d S

end w838412

def w710810 : Prop := ∀ (K : w870640) [NumberField K] n n' g k m m' q d ζ (c : w838412 g k m)
  (c' : w838412 g k m') (A B : w589644 K), c.v225906 K n → c'.v225906 K n' → c.w514595 ζ q (w289046 g q d) →
    c'.w514595 ζ q (w289046 g q d) → c.w012522 A → c'.w012522 B → c.w403563 c' K q d → w926949 A B

variable (β : ℕ → ℕ)

def w350811 (H : ℕ → ℕ → ℕ) : Prop := ∀ n k, w418149 (β n) n fun {K A e g} F =>
  ∀ (B : w589644 K) (F' : w683817 B e g) χ E E', w063272 χ → w223412 F.complex E k.factorial →
    w223412 F'.complex E' k.factorial → (∀ s, w403993 (F.law s) (χ s) E E) →
    (∀ s, w403993 (F'.law s) (χ s) E' E') → w926949 A B → ∃ a : Matrix (v589840 g) (v589840 g) ℤ, IsUnit a ∧
      v551114 F.complex F'.complex a ∧ (∀ s, w290905 (F.law s) (F'.law s) a a) ∧
        (F.complexᵀ * (H n k • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef ∧
          (F.complexᵀ * (H n k • (aᵀ * E' * a) - E).map ((↑) : ℤ → ℝ)).PosSemidef

def w073910 (D : ℕ → ℕ → ℕ) : Prop := ∀ (K : w870640) [NumberField K] n r r' g k m m' q R ζ (c : w838412 g k m)
  (c' : w838412 g k m') (A B : w589644 K), Module.finrank ℚ K ≤ min (β n) n → (discr K).natAbs ≤ n → g ≤ β n →
    w205631 (β n) n A → c.v225906 K r → c'.v225906 K r' → c.w514595 ζ q R → c'.w514595 ζ q R → c.w012522 A → c'.w012522 B →
      w926949 A B → c.w403563 c' K q (D n q)

def w591331 (q : ℕ → ℕ) (H : ℕ → ℕ → ℕ) : Prop := ∀ (K : w870640) [NumberField K] n (A : w589644 K) k R ζ, 2 ≤ n →
  Module.finrank ℚ K ≤ min (β n) n → (discr K).natAbs ≤ n → w205631 (β n) n A → k ≠ 0 →
    q n * q n * R.factorial ∣ k → IsPrimitiveRoot ζ (2 * w019135 (dim A) k ^ 2) →
      ∃ m, ∃ c : w838412 (dim A) k m, c.v225906 K n ∧ c.v721114 (H n k) ∧ c.w012522 A ∧ c.w514595 ζ (q n) R

structure w051455 (g q m : ℕ) (C : Type) [AddCommGroup C] (Γ : Subgroup (RingAut ℂ)) where
  cover : v748001 g q C ⊥
  ψ : Fin m → V (Fin g) → ℂ
  action : Γ →* Module.End ℤ C
  w175774 : cover.w528823 ψ
  conjugate : ∀ σ a a', action σ (cover.map a) = cover.map a' →
    ∃ c : ℂ, ∀ i, σ.1 (ψ i (16 • a)) = c * ψ i (16 • a')

namespace w051455
variable {g q k m m' : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C'] {Γ : Subgroup (RingAut ℂ)}
  (Y : w051455 g q m C Γ) (Y' : w051455 g q m' C' Γ)

def w817967 (a : V (Fin g)) (i : Fin m) : ℂ := Y.ψ i (16 • a)

def w124139 (e : w340002 →+* ℂ) (c : w838412 g k m) : Prop :=
  ∀ i l, Y.ψ i (v422919 (w019135 g k) (w561525.up l)) = e (c.value i l)

structure w920197 (U : V (Fin g) →ₗ[ℝ] V (Fin g)) : Prop where
  linear : ∃ T : Matrix (Fin g) (Fin g) ℂ, ∀ a, w443008 Y'.cover.Ω (U a) = T *ᵥ w443008 Y.cover.Ω a
  kernel : ∀ a, Y.cover.map a = 0 → Y'.cover.map (U a) = 0
  action : ∀ σ (n : ℕ) a a', n ≠ 0 → Y.cover.map (n • a) = 0 → Y.action σ (Y.cover.map a) = Y.cover.map a' →
    Y'.action σ (Y'.cover.map (U a)) = Y'.cover.map (U a')

def w581457 (d : ℕ) (S : Set (C × C')) (G : Fin m' → MvPolynomial (Fin m) ℂ) : Prop :=
  (∀ i, (G i).IsHomogeneous d) ∧ (∃ i, eval (Y.w817967 0) (G i) ≠ 0) ∧
    ∀ a a', (Y.cover.map a, Y'.cover.map a') ∈ S → ∃ c : ℂ, ∀ i, eval (Y.w817967 a) (G i) = c * Y'.w817967 a' i

def IsDense (R : ℕ) (S : Set C) : Prop := ∀ r ≤ R, ∀ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous r →
  (∀ a, Y.cover.map a ∈ S → eval (Y.w817967 a) Q = 0) → ∀ a, eval (Y.w817967 a) Q = 0

structure w127666 (d : ℕ) (S : Set (C × C')) : Prop where
  zero : 0 ∈ S
  double : ∀ p ∈ S, 2 • p ∈ S
  w050415 : ∀ σ, ∀ p ∈ S, (Y.action σ p.1, Y'.action σ p.2) ∈ S
  dense : Y.IsDense (w289046 g q d) (Prod.fst '' S)
  w898501 : ∃ G, Y.w581457 Y' d S G

def v076777 (U : V (Fin g) →ₗ[ℝ] V (Fin g)) : Set (C × C') := Set.range fun a => (Y.cover.map a, Y'.cover.map (U a))

end w051455

variable {K : w870640} {A : w589644 K} {e : w340002 →+* ℂ} {g q m : ℕ} (F : w683817 A e g)

def w683817.w528823 (Y : w051455 g q m (w300491 A (e.comp (algebraMap K w340002))) (v050344 (e '' K))) : Prop :=
  (∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ ∀ a, Y.cover.map a = F.exp (N *ᵥ w443008 Y.cover.Ω a)) ∧
    ∀ σ P, (Y.action σ P).v207258 = CategoryTheory.CategoryStruct.comp (w756521 (σ.1 : ℂ →+* ℂ)) P.v207258

structure w683817.w232148 (Ω N : Matrix (Fin g) (Fin g) ℂ) (T : (v589840 g → ℝ) ≃ₗ[ℝ] V (Fin g))
    (E : Matrix (v589840 g) (v589840 g) ℤ) : Prop where
  linear : ∀ x, N *ᵥ w443008 Ω (T x) = F.period *ᵥ fun i => (x i : ℂ)
  integral : ∀ x : v589840 g → ℤ, ∃ l, T (fun i => x i) = w502884 l
  form : ∀ x y, sym (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y

end w595962
