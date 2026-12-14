import P.M14733

noncomputable section

open MvPolynomial w439130.V.w618655
open scoped LaurentSeries

namespace w439130.w705092.w541206
open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

def ex (s : ℕ) : ℕ := (s + 2) ^ (s + 2)

def w488775 (ν : RingSeminorm R) (s : ℕ) (y : R⸨X⸩) : Prop :=
  (∀ n < -(s : ℤ), y.coeff n = 0) ∧ ∀ w : ℕ, ν (y.coeff ((w : ℤ) - s)) ≤ 2 ^ (s * (w + 1))

def w723258 (a b : ℕ) (F : MvPolynomial (Fin 2) R) : Prop := ∀ m ∈ (F - X 1 ^ a + X 0 ^ b).support, m 0 * a + m 1 * b < a * b

def w331596 (a b : ℕ) (y z : R⸨X⸩) (F : MvPolynomial (Fin 2) R) : Prop := w723258 a b F ∧
  ∀ i j : ℕ, (aeval ![y, z] F).coeff (-(i * a + j * b : ℕ) : ℤ) = 0

structure w569116.w184553 (C : w569116 R g) : Prop where
  base : C.f 0 = 1 ∧ (∀ j ∈ C.w658876, C.f j = 0) ∧ C.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1
  chain : ∀ j ∈ Set.Icc (2 * g) (4 * g), w371391 (j + 1) (C.f (j + 1)) ∧ ∃ F, w707149 j (j + 1) (C.f j) (C.f (j + 1)) F
  low : ∀ h < 2 * g, w371391 (2 * g + 1) (C.f (2 * g + 1) + C.f h) ∧
    ∃ F, w707149 (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1) + C.f h) F
  high : ∀ j > 4 * g + 1, C.f j = C.f (2 * g) * C.f (j - 2 * g) -
    ∑ l ∈ Finset.range j, (C.f (2 * g) * C.f (j - 2 * g)).coeff (-(l : ℤ)) • C.f l

def w569116.w433116 (C : w569116 R g) (i j : ℕ) : R⸨X⸩ :=
  C.f i * C.f j - ∑ l ∈ Finset.range (8 * g + 3), (C.f i * C.f j).coeff (-(l : ℤ)) • C.f l

def w569116.w764988 (C : w569116 R g) (t : R) (b : Fin (4 * g + 2) → ℕ) (b' : Fin (4 * g + 3) → ℕ) (d : R) : Prop :=
  ∃ (F₁ F₂ F₃ : MvPolynomial (Fin 2) R) (y : R⸨X⸩), w331596 (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1)) F₁ ∧
    w331596 (4 * g + 2) (4 * g + 3) (C.v688623 fun h => b h) (C.v688623 fun h => b' h) F₂ ∧
    y = t • aeval ![C.f (2 * g), C.f (2 * g + 1)] (pderiv 1 F₁) ∧ w331596 (4 * g ^ 2 - 1) (13 * (4 * g ^ 2 - 1) + 1) y
      (aeval ![C.v688623 fun h => b h, C.v688623 fun h => b' h] (pderiv 1 F₂) + y * C.f (12 * (4 * g ^ 2 - 1) + 1)) F₃ ∧
    d = F₃.coeff 0

def w876302 : Prop := (∀ (R σ : Type) [CommRing R] (γ : σ → R), Function.Surjective (aeval γ : MvPolynomial σ ℤ → R) →
    ∃ ν : RingSeminorm R, ν 1 ≤ 1 ∧ (∀ i, ν (γ i) ≤ 2) ∧
      ∀ (a : R) (s : ℕ), ν a ≤ 2 ^ s → ∃ P, v992012 (s + 1) P ∧ aeval γ P = a) ∧
  ∀ (σ : Type) (N s : ℕ) (P : MvPolynomial (Option σ) ℤ), v992012 s P → ∃ P₀ : MvPolynomial σ ℤ, v992012 (s * (N + 1)) P₀ ∧
    ∀ (R : Type) [CommRing R] (x : σ → R) (t : R), N * t = 1 → aeval x P₀ = N ^ s * aeval (fun o => o.elim t x) P

def w899759 : Prop := ∀ (R : Type) [CommRing R] (ν : RingSeminorm R), ν 1 ≤ 1 →
  (∀ (s : ℕ) (n : ℤ) (a : R), -(s : ℤ) ≤ n → ν a ≤ 2 ^ s → w488775 ν s (single n a)) ∧
  (∀ s y, w488775 ν s y → (∀ s' ≥ s, w488775 ν s' y) ∧ w488775 ν s (-y) ∧ w488775 ν (2 * s + 1) (LaurentSeries.derivative R y) ∧
    (∀ a : R, ν a ≤ 2 ^ s → w488775 ν (2 * s) (a • y)) ∧ (∀ z, w488775 ν s z → w488775 ν (2 * s + 1) (y * z)) ∧
    ∀ n ≤ (s : ℤ), ν (y.coeff n) ≤ 2 ^ ex s) ∧
  (∀ (ι : Type) (A : Finset ι) (y : ι → R⸨X⸩) (s : ℕ), A.card ≤ 2 ^ s → (∀ i ∈ A, w488775 ν s (y i)) →
    w488775 ν (2 * s) (∑ i ∈ A, y i)) ∧
  (∀ (s : ℕ) y z (F : MvPolynomial (Fin 2) R), w488775 ν s y → w488775 ν s z → F.totalDegree ≤ s → (∀ m, ν (F.coeff m) ≤ 2 ^ s) →
    w488775 ν (ex (ex s)) (aeval ![y, z] F)) ∧
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R) (s : ℕ), Fintype.card ι ≤ s → (∀ i j, ν (M i j) ≤ 2 ^ s) →
    ν M.det ≤ 2 ^ ex s ∧ ∀ i j, ν (M.adjugate i j) ≤ 2 ^ ex s

def w411010 : Prop := ∀ (R : Type) [CommRing R] (a b : ℕ) (y z : R⸨X⸩), 0 < a → 0 < b → a.Coprime b → w371391 a y →
  w371391 b z → (∃! F, w331596 a b y z F) ∧ ∀ F, w331596 a b y z F →
    (∀ (R' : Type) [CommRing R'] (ρ : R →+* R') (y' z' : R'⸨X⸩), w371391 a y' → w371391 b z' → (∀ w ≤ a * b,
      y'.coeff ((w : ℤ) - a) = ρ (y.coeff ((w : ℤ) - a)) ∧ z'.coeff ((w : ℤ) - b) = ρ (z.coeff ((w : ℤ) - b))) →
        w331596 a b y' z' (map ρ F)) ∧
    (∀ t : R, a * t = 1 → w371391 ((a - 1) * b) (t • aeval ![y, z] (pderiv 1 F))) ∧
    ∀ (ν : RingSeminorm R) (s : ℕ), ν 1 ≤ 1 → w488775 ν s y → w488775 ν s z → a * b ≤ s → ∀ m, ν (F.coeff m) ≤ 2 ^ ex^[3] s

def w679426 : Prop := ∀ (R : Type) [CommRing R] (a b : ℕ) (t : R) (y : R⸨X⸩) (F : MvPolynomial (Fin 2) R), 0 < a →
  0 < b → a * t = 1 → w371391 a y → w723258 a b F → (∃! z, w371391 b z ∧ w707149 a b y z F) ∧
    ∀ z (ν : RingSeminorm R) (s : ℕ), w371391 b z → w707149 a b y z F → ν 1 ≤ 1 → ν t ≤ 2 ^ s → w488775 ν s y → a * b ≤ s →
      (∀ m, ν (F.coeff m) ≤ 2 ^ s) → w488775 ν (ex^[3] s) z

def w200779 : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (S : Finset ℕ) (t : R) (x : ℕ × ℤ → R), 0 < g → w147810 g S →
  small g * t = 1 → ∃ C : w569116 R g, C.w658876 = S ∧ (∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), (C.map ρ).w184553 ∧
      ∀ C' : w569116 R' g, IsDomain R' → C'.v225906 → C'.v645707 → C'.w658876 = S → (∀ p ∈ w740608 g, C'.c p.1 p.2 = ρ (x p)) →
        C.map ρ = C') ∧
    ∀ ν : RingSeminorm R, ν 1 ≤ 1 → ν t ≤ 2 → (∀ p, ν (x p) ≤ 2) → ∀ j, w488775 ν (ex^[20 * (g + j + 1)] g) (C.f j)

def v642739 : Prop := ∀ (L ι : Type) [Field L] [Fintype ι] (m : ι → L⸨X⸩) (w : ι → ℕ) (h : L⸨X⸩) (e : ℕ)
  (A : Matrix ι ι L⸨X⸩), (∃ i, m i ≠ 0) → (∀ i, h * m i = ∑ j, A i j * m j) →
  (∀ i j n, (A i j).coeff n ≠ 0 → (w j : ℤ) - w i - e ≤ n ∧ n ≤ 0) → h.order ≤ Fintype.card ι * e

def w980052 : Prop := ∀ (L : Type) [Field L] (g : ℕ) (C : w569116 L g), 0 < g → C.w184553 →
  ∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, (C.w433116 i j).order ≤ ex (ex (4 * g))

def v695077 : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : w569116 R g), 0 < g → w147810 g C.w658876 → C.w184553 →
  (∀ j ≤ 4 * g + 1, ∀ i ≤ 4 * g + 1, j ∉ C.w658876 → i ∉ C.w658876 → (C.f j).coeff (-(i : ℤ)) = if i = j then 1 else 0) →
  (∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, C.w433116 i j = 0) → C.v225906

def w941872 : Prop := ∀ (g N : ℕ) (S : Finset ℕ) (co : Fin N → ℕ × ℤ), 0 < g → w147810 g S →
  Set.range co = w740608 g → ∃ (R : Type) (_ : CommRing R) (t : R) (C : w569116 R g), small g * t = 1 ∧ C.v225906 ∧ C.w658876 = S ∧
    Function.Surjective (aeval (fun o : Option (Fin N) => o.elim t (C.v812463 co)) : MvPolynomial _ ℤ → R) ∧
    (∀ (L : Type) [Field L] (D : w569116 L g), (small g : L) ≠ 0 → D.v225906 → D.v645707 → D.w658876 = S → ∃ ρ, C.map ρ = D) ∧
    ∀ (R' : Type) [CommRing R'] (ρ : R →+* R') (ν : RingSeminorm R'), ν 1 ≤ 1 → ν (ρ t) ≤ 2 →
      (∀ p, ν (ρ (C.v812463 co p)) ≤ 2) → ∀ j, w488775 ν (ex^[20 * (g + j + 1)] g) ((C.map ρ).f j)

def w848910 : Prop := ∀ (R : Type) [CommRing R] (ν : RingSeminorm R) (a s : ℕ) (t : R) (y z : R⸨X⸩)
  (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), 0 < a → a ≤ s → a * t = 1 → ν 1 ≤ 1 → ν t ≤ 2 ^ s → w575226 1 Φ → Φ y = single (-(a : ℤ)) 1 →
    w488775 ν s y → w488775 ν s z → w488775 ν (ex^[6] s) (Φ z)

def w893685 : Prop := ∀ (R : Type) [CommRing R] (ν : RingSeminorm R) (g s : ℕ) (t : R) (C C' : w569116 R g)
  (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), ν 1 ≤ 1 → 4 * g + 2 ≤ s → C.v225906 → C'.v225906 → C.v463352 C' 1 Φ → C.w635591 Φ C'.w658876 * t = 1 →
  ν t ≤ 2 ^ s → (∀ j ≤ 4 * g + 1, w488775 ν s (Φ (C.f j))) →
    (∀ j ≤ 4 * g + 1, w488775 ν (ex^[9 * (g + 1)] s) (C'.f j)) ∧ ν C'.v511422 ≤ 2 ^ ex^[9 * (g + 2)] s

def w528800 : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L] (g : ℕ) (C : w569116 L g) (t : L), 0 < g →
  (small g : L) ≠ 0 → (2 * g : ℕ) * t = 1 → C.v225906 → (IsIntegrallyClosed C.ring ↔ ∃ b b' d,
    (∀ h, b h ≤ (4 * g + 2) ^ 4) ∧ (∀ h, b' h ≤ (4 * g + 2) ^ 4) ∧ C.w764988 t b b' d ∧ d ≠ 0)

def w531275 (g : ℕ) : ℕ := ex^[ex^[9] g] g

def w910764 (P : ∀ (g : ℕ) {N : ℕ}, Finset ℕ → (Fin N → ℕ × ℤ) → Prop) : Prop :=
  ∀ (g N : ℕ) (S : Finset ℕ) (co : Fin N → ℕ × ℤ), 0 < g → w147810 g S → Function.Injective co →
    Set.range co = w740608 g → P g S co

def w671680 : Prop := w910764 fun g {N} S co => ∃ E : Fin (w531275 g) → MvPolynomial (Fin N) ℤ,
  (∀ i, v992012 (w531275 g) (E i)) ∧ ∀ (L : Type) [Field L] [CharZero L] (x : Fin N → L),
    (∀ i, aeval x (E i) = 0) ↔ ∃ C : w569116 L g, C.w232148 S ∧ C.v812463 co = x

def w845378 : Prop := w910764 fun g {N} S co => ∃ δ : Fin (w531275 g) → MvPolynomial (Fin N) ℤ,
  (∀ l, v992012 (w531275 g) (δ l)) ∧ ∀ (R : Type) [CommRing R] (D : w569116 R g), IsUnit (small g : R) → D.v225906 → D.v645707 →
    D.w658876 = S → D.w184541 fun l => aeval (D.v812463 co) (δ l)

def w893322 : Prop := w910764 fun g {N} S₀ co => ∀ S, w147810 g S →
  ∃ P : Fin (w531275 g) → MvPolynomial (Fin N ⊕ Fin N ⊕ Fin (2 * g + 3)) ℤ, (∀ i, v992012 (w531275 g) (P i)) ∧
    ∀ (L R : Type) [Field L] [CharZero L] [CommRing R] (ρ : L →+* R) (C : w569116 L g), C.w232148 S₀ →
      ∀ (z : Fin N → R) (b : Fin (2 * g) → R),
        ((∃ D, (C.map ρ).w869807 S b D ∧ D.v812463 co = z) ↔
          ∃ u : Fin 3 → R, ∀ i, aeval (Sum.elim (ρ ∘ C.v812463 co) (Sum.elim z (Fin.append b u))) (P i) = 0) ∧
        {u : Fin 3 → R | ∀ i, aeval (Sum.elim (ρ ∘ C.v812463 co) (Sum.elim z (Fin.append b u))) (P i) = 0}.Subsingleton

end w439130.w705092.w541206
