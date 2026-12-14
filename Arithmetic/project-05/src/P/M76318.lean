module
public import P.M57681

@[expose] public section

noncomputable section

namespace w387988.w703637

open Polynomial Finset Real NumberField IsDedekindDomain Module w351061 w387988

def w790225 (X₀ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ), Squarefree (F.map (Int.castRingHom ℚ)) →
    ∀ e H : ℕ, w841495 e H F → ∀ k : ℕ, 2 ≤ k → ∀ (a b : ℕ) (X : ℝ), (X₀ n e H k a b : ℝ) ≤ X →
      ∀ lo hi : Fin n → ℤ, w915541 X (1 / ((a : ℝ) + 1)) lo hi →
        |(w485428 F k lo hi : ℝ) - w491412 F k * #(Icc lo hi)| ≤
          #(Icc lo hi) / ((b : ℝ) + 1)

def w103054 : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, w123754 C → w790225 (w934461 C)

def w538461 : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, Computable (fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) →
    Computable (fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      w934461 C x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)

def w063681 : Prop :=
  ∀ (n : ℕ) (P Q : MvPolynomial (Fin n) ℤ) (e₁ e₂ H₁ H₂ : ℕ), w841495 e₁ H₁ P → w841495 e₂ H₂ Q →
    w841495 (e₁ + e₂) ((e₁ + 1) ^ n * H₁ * H₂) (P * Q)

def w836877 : Prop :=
  ∀ (n : ℕ) (F A B : MvPolynomial (Fin n) ℤ) (e H : ℕ), F = A * B → F ≠ 0 → w841495 e H F →
    w841495 e (w924002 n e H) A

def w629299 : Prop :=
  ∀ (n : ℕ) (A B : MvPolynomial (Fin (n + 1)) ℤ) (e H : ℕ), w456105 ![A, B] →
    w841495 e H A → w841495 e H B →
      ∃ (α β : MvPolynomial (Fin (n + 1)) ℤ) (R : MvPolynomial (Fin n) ℤ), R ≠ 0 ∧
        α * A + β * B = MvPolynomial.rename Fin.succ R ∧
        w841495 (w133703 e) (w760634 n e H) R

def w542336 : Prop := w063681 → w629299

def w967755 : Prop :=
  ∀ (n s : ℕ) (G : Fin s → MvPolynomial (Fin (n + 1)) ℤ) (e H : ℕ), w456105 G →
    (∀ i, w841495 e H (G i)) →
      ∃ (u : Fin s → MvPolynomial (Fin (n + 1)) ℤ) (R : MvPolynomial (Fin n) ℤ), R ≠ 0 ∧
        ∑ i, u i * G i = MvPolynomial.rename Fin.succ R ∧
        w841495 (w986041 s e) (w599867 s n e H) R

def w348957 : Prop :=
  w063681 → w836877 → w629299 → w967755

open scoped Classical in
def w602761 : Prop :=
  ∀ (n : ℕ) (R : MvPolynomial (Fin n) ℤ) (e : ℕ), R ≠ 0 → R.totalDegree ≤ e →
    (∀ (p : ℕ) (lo hi : Fin n → ℤ), p.Prime → R.map (Int.castRingHom (ZMod p)) ≠ 0 →
      (∀ i, (p : ℝ) ≤ ((hi i - lo i : ℤ) : ℝ)) →
        (#{y ∈ Icc lo hi | (p : ℤ) ∣ MvPolynomial.eval y R} : ℝ) ≤
          w272659 n e * #(Icc lo hi) / p) ∧
    (∀ (lo hi : Fin n → ℤ) (L : ℝ), 0 < L → (∀ i, L ≤ ((hi i - lo i : ℤ) : ℝ)) →
      (#{y ∈ Icc lo hi | MvPolynomial.eval y R = 0} : ℝ) ≤ w272659 n e * #(Icc lo hi) / L)

open scoped Classical in
def w388828 : Prop :=
  ∀ (n : ℕ) (R : MvPolynomial (Fin n) ℤ) (G : MvPolynomial (Fin (n + 1)) ℤ) (E w619460 e : ℕ),
    R ≠ 0 → w841495 E w619460 R → G.totalDegree ≤ e → ∀ a z : ℕ, 1 ≤ z → ∀ X : ℝ,
      (w425729 n E w619460 a z : ℝ) ≤ X → ∀ lo hi : Fin (n + 1) → ℤ,
        w915541 X (1 / ((a : ℝ) + 1)) lo hi →
          (#{x ∈ Icc lo hi | ∃ p : ℕ, p.Prime ∧ z < p ∧
              (p : ℤ) ∣ MvPolynomial.eval (Fin.tail x) R ∧
              (∃ j, ¬ (p : ℤ) ∣
                MvPolynomial.eval (Fin.tail x) ((MvPolynomial.finSuccEquiv ℤ n G).coeff j)) ∧
              (p : ℤ) ∣ MvPolynomial.eval x G} : ℝ) ≤
            w558849 n E w619460 e a / z * #(Icc lo hi)

def w717879 : Prop := w602761 → w388828

def w741013 (n : ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ)
    (X₀ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (s : ℕ) (G : Fin s → MvPolynomial (Fin n) ℤ) (e H : ℕ), w456105 G →
    (∀ i, w841495 e H (G i)) → ∀ a z : ℕ, 1 ≤ z → ∀ X : ℝ, (X₀ s e H a z : ℝ) ≤ X →
      ∀ lo hi : Fin n → ℤ, w915541 X (1 / ((a : ℝ) + 1)) lo hi →
        (w505408 G z lo hi : ℝ) ≤ (C s e H a : ℝ) / z * #(Icc lo hi)

def w104090 : Prop :=
  ∀ n, w741013 n (w707188 n) (w957334 n)

def w312240 : Prop :=
  w741013 0 (w707188 0) (w957334 0)

def w147546 : Prop :=
  ∀ n, w741013 n (w707188 n) (w957334 n) →
    w741013 (n + 1) (w707188 (n + 1)) (w957334 (n + 1))

def w313160 : Prop :=
  w967755 → w388828 → w147546

def w194910 : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin (n + 1)) ℤ) (e H : ℕ),
    Squarefree (F.map (Int.castRingHom ℚ)) → w841495 e H F →
      ∃ (c : MvPolynomial (Fin n) ℤ) (F₁ : MvPolynomial (Fin (n + 1)) ℤ),
        F = MvPolynomial.rename Fin.succ c * F₁ ∧ Squarefree (c.map (Int.castRingHom ℚ)) ∧
        Squarefree (F₁.map (Int.castRingHom ℚ)) ∧
        w456105 ![MvPolynomial.rename Fin.succ c, F₁] ∧
        (∀ q : MvPolynomial (Fin n) ℚ,
          MvPolynomial.rename Fin.succ q ∣ F₁.map (Int.castRingHom ℚ) → IsUnit q) ∧
        w841495 e (w924002 (n + 1) e H) c ∧ w841495 e (w924002 (n + 1) e H) F₁

def w824879 : Prop := w836877 → w194910

def w540531 : Prop :=
  ∀ (n : ℕ) (F₁ : MvPolynomial (Fin (n + 1)) ℤ) (e H : ℕ),
    Squarefree (F₁.map (Int.castRingHom ℚ)) →
    (∀ q : MvPolynomial (Fin n) ℚ,
      MvPolynomial.rename Fin.succ q ∣ F₁.map (Int.castRingHom ℚ) → IsUnit q) → w841495 e H F₁ →
    ∃ (U V : Polynomial (MvPolynomial (Fin n) ℤ)) (D : MvPolynomial (Fin n) ℤ), D ≠ 0 ∧
      U * MvPolynomial.finSuccEquiv ℤ n F₁ + V * derivative (MvPolynomial.finSuccEquiv ℤ n F₁) =
        Polynomial.C D ∧
      w456105 ![MvPolynomial.rename Fin.succ
        ((MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff * D), F₁] ∧
      w841495 (w700048 e) (w140487 n e H) ((MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff * D)

def w830505 : Prop := w063681 → w540531

def w037394 (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (s J : ℕ) (K : Type) [Field K] [NumberField K], finrank ℚ K = s →
    ∀ (x : K) (I : Finset ℕ) (P : ℝ), (J : ℝ) < P → I ⊆ range J → (∀ i < J, x ≠ (i : K)) →
      (∀ i ∈ I, ∃ (p : ℕ) (w : HeightOneSpectrum (𝓞 K)), p.Prime ∧ P ≤ p ∧
        (p : 𝓞 K) ∈ w.asIdeal ∧ w.valuation K (x - i) ≤ WithZero.exp (-2)) →
      (#I : ℝ) * log P / s ≤
        3 * ht x + J * log (2 * J) + log |(discr K : ℝ)| / s + w202822 C s J

def w076152 : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, w123754 C → w037394 C

def w806681 : Prop :=
  ∀ (r A : ℕ) (K : Type) [Field K] [NumberField K] (α : K) (f : ℤ[X]) (X : ℝ),
    2 ≤ X → f ≠ 0 → f.natDegree ≤ r → (∀ i, |(f.coeff i : ℝ)| ≤ X ^ A) → aeval α f = 0 →
      ht α ≤ w945748 r A * log X

def w665820 : Prop :=
  ∀ (r A : ℕ) (K : Type) [Field K] [NumberField K] (α : K) (f : ℤ[X]) (X : ℝ),
    2 ≤ X → f ≠ 0 → f.natDegree ≤ r → (∀ i, |(f.coeff i : ℝ)| ≤ X ^ A) → aeval α f = 0 →
      IntermediateField.adjoin ℚ {α} = ⊤ → log |(discr K : ℝ)| ≤ w620742 r A * log X

open scoped Classical in
def w536545 (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (r A a J : ℕ) (X : ℝ), (w355191 C r a J : ℝ) ≤ X →
    ∀ (f u v : ℤ[X]) (D m : ℤ), f ≠ 0 → f.natDegree ≤ r → (∀ i, |(f.coeff i : ℝ)| ≤ X ^ A) →
      u * f + v * derivative f = Polynomial.C D → |(m : ℝ)| ≤ 2 * X →
      (∀ i < J, f.eval (m + i) ≠ 0) →
        #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ X ^ (1 / ((a : ℝ) + 1) / 2) < p ∧
          ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval (m + i)} ≤ w841892 r A a

def w131102 : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, w823836 → w271153 → w037394 C →
    w806681 → w665820 → w536545 C

open scoped Classical in
def w423387 (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (r A a b z : ℕ), w870271 r b ≤ z → ∀ X : ℝ,
    (w675055 C r A a b z : ℝ) ≤ X →
    ∀ (f u v : ℤ[X]) (D t₀ : ℤ) (H : ℕ), f ≠ 0 → f.natDegree ≤ r →
      (∀ i, |(f.coeff i : ℝ)| ≤ X ^ A) → u * f + v * derivative f = Polynomial.C D →
      -X ≤ (t₀ : ℝ) → (t₀ : ℝ) + H ≤ X → X ^ (1 / ((a : ℝ) + 1)) ≤ H →
        (#{m ∈ Ioc t₀ (t₀ + H) | ∃ p : ℕ, p.Prime ∧ z < p ∧ ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧
          (p : ℤ) ^ 2 ∣ f.eval m} : ℝ) ≤ H / ((b : ℝ) + 1)

def w286532 : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, w332282 → w014649 →
    w536545 C → w423387 C

def w626709 (n : ℕ) (z₀ X₀ : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : MvPolynomial (Fin n) ℤ), Squarefree (F.map (Int.castRingHom ℚ)) → ∀ e H : ℕ,
    w841495 e H F → ∀ (a b : ℕ) (X : ℝ), (X₀ e H a b : ℝ) ≤ X →
      ∀ lo hi : Fin n → ℤ, w915541 X (1 / ((a : ℝ) + 1)) lo hi →
        (w384475 F (z₀ e H a b) lo hi : ℝ) ≤ #(Icc lo hi) / ((b : ℝ) + 1)

def w110338 : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, w123754 C →
    ∀ n, w626709 n (w060991 n) (w315261 C n)

def w205136 : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, w626709 0 (w060991 0) (w315261 C 0)

def w148357 (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n, w626709 n (w060991 n) (w315261 C n) →
    w626709 (n + 1) (w060991 (n + 1)) (w315261 C (n + 1))

def w074754 : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, w104090 → w423387 C →
    w194910 → w540531 → w148357 C

def w558360 : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (k z : ℕ) (δ η X₁ : ℝ), 2 ≤ k → 0 < η → η ≤ 1 →
    (∀ X ≥ X₁, ∀ lo hi : Fin n → ℤ, w915541 X η lo hi →
      (w384475 F z lo hi : ℝ) ≤ δ * #(Icc lo hi)) →
    0 ≤ w659851 F k z - w491412 F k ∧
      w659851 F k z - w491412 F k ≤ δ

def w290823 : Prop :=
  w553130 → w911348 → w558360 → w110338 →
    w103054

end w387988.w703637
