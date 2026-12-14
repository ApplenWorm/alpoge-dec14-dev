module
public import P.M85517

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

def w887072 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r k : ℕ) (a : Fin r → K) (β : Fin r → Fin k → Kˣ),
    w607184 {n | w289890 a β n = 0}

def w794194 : Prop := w296925 → w887072

def w904656 (B : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (s L D H : ℕ) (q : Fin s → ℕ) (C : Fin L → Fin s → ℤ) (C' : Fin L → Fin D → ℤ)
    (b : Fin L → ℤ), (∀ i, (q i).Prime) → (∀ i, q i ≤ H) → (∀ r i, |C r i| ≤ H) →
    (∀ r d, |C' r d| ≤ H) → (∀ r, |b r| ≤ H) → ∀ (n : Fin s → ℕ) (z : Fin D → ℤ),
      w714771 q C C' b n z → ∃ (n' : Fin s → ℕ) (z' : Fin D → ℤ),
        w714771 q C C' b n' z' ∧ (∀ i, n' i ≤ B s L D H) ∧ ∀ d, |z' d| ≤ B s L D H

def w561803 : Prop := ∃ B : ℕ → ℕ → ℕ → ℕ → ℕ, w904656 B

def w913409 : Prop := w117711 → w561803

def w250879 (A : ℕ → ℕ) : Prop := w780637 A → w904656 (w451601 A)

def w149941 : Prop :=
  ∀ s L D : ℕ, ComputablePred fun x : (Fin s → ℕ) × (Fin L → Fin s → ℤ) × (Fin L → Fin D → ℤ) ×
      (Fin L → ℤ) =>
    (∀ i, (x.1 i).Prime) ∧ ∃ (n : Fin s → ℕ) (z : Fin D → ℤ),
      w714771 x.1 x.2.1 x.2.2.1 x.2.2.2 n z

def w429768 : Prop := w793161 → w149941

def w218381 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N k m : ℕ) (B : Fin (k + 1) → Matrix (Fin N) (Fin N) K)
    (A : Fin k → (Matrix (Fin N) (Fin N) K)ˣ) (G : Fin m → MvPolynomial (Fin N × Fin N) K),
    (∀ i, w196806 (A i : Matrix (Fin N) (Fin N) K)) →
      w607184 {n | ∀ l, MvPolynomial.eval (fun x => w043302 B A n x.1 x.2) (G l) = 0}

def w901359 : Prop := w296925 → w218381

def w043152 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (B : ℝ), {x : Fin m → K | w819823 x ≤ B}.Finite

def w855915 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] (γ : ι → Kˣ),
    ∃ T : Finset (FinitePlace K), ∀ e : ι → ℤ, w610528 T ((∏ i, γ i ^ e i : Kˣ) : K)

def w310015 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (T : Finset (FinitePlace K)) (r : ℕ) (a : Fin r → K)
    (I : Finset (Fin r)) (j₀ : Fin r), j₀ ∈ I →
      {x : Fin r → K | x j₀ = 1 ∧ (∀ j, j ∉ I → x j = 1) ∧ (∀ j ∈ I, w610528 T (x j)) ∧
        w057332 (fun j => a j * x j) I}.Finite

def w611955 : Prop := w296925 → w043152 → w310015

def w467826 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r k : ℕ) (a : Fin r → K) (β : Fin r → Fin k → Kˣ)
    (I : Finset (Fin r)) (j₀ : Fin r), j₀ ∈ I →
      {ρ : Fin r → K | ∃ n : Fin k → ℤ,
        w057332 (fun j => a j * (w759223 (β j) n : K)) I ∧
          ρ = w179551 β I j₀ n}.Finite

def w802005 : Prop := w855915 → w310015 → w467826

def w534574 : Prop :=
  ∀ (R : Type) [AddCommGroup R] (ι : Type) [Fintype ι] [DecidableEq ι] (y : ι → R),
    ∑ i, y i = 0 → ∃ P : Finset (Finset ι), (∀ I ∈ P, w057332 y I) ∧
      (∀ I ∈ P, ∀ J ∈ P, I ≠ J → Disjoint I J) ∧ ∀ i, y i ≠ 0 → ∃ I ∈ P, i ∈ I

def w621736 : Prop :=
  (∀ (G : Type) [CommGroup G] (k m : ℕ) (γ : Fin m → Fin k → G) (c : Fin m → G),
    w607184 {n : Fin k → ℤ | ∀ l, ∏ i, γ l i ^ n i = c l}) ∧
  (∀ (k : ℕ) (ι : Type) [Finite ι] (E : ι → Set (Fin k → ℤ)),
    (∀ i, w607184 (E i)) → w607184 (⋃ i, E i)) ∧
  ∀ (k : ℕ) (ι : Type) [Finite ι] (E : ι → Set (Fin k → ℤ)),
    (∀ i, w607184 (E i)) → w607184 (⋂ i, E i)

def w797410 : Prop :=
  w534574 → w467826 → w621736 → w887072

def w284796 : Prop :=
  ∀ (L D H : ℕ) (C' : Fin L → Fin D → ℤ), (∀ r d, |C' r d| ≤ H) →
    ∃ M : ℤ, M ≠ 0 ∧ |M| ≤ w776621 L H ∧
      ∀ (v : Fin L → ℤ) (V : ℕ), (∀ r, |v r| ≤ V) →
        (∃ t : Fin D → ℚ, ∀ r, (v r : ℚ) = ∑ d, (C' r d : ℚ) * t d) →
          ∃ y : Fin D → ℤ, (∀ r, ∑ d, C' r d * y d = M * v r) ∧
            ∀ d, |y d| ≤ L * w776621 L H * V

def w036020 : Prop :=
  ∀ (L D H : ℕ) (C' : Fin L → Fin D → ℤ), (∀ r d, |C' r d| ≤ H) →
    ∃ f : Fin L → Fin L → ℤ, (∀ l r, |f l r| ≤ w776621 L H) ∧
      ∀ v : Fin L → ℤ, (∀ l, ∑ r, f l r * v r = 0) ↔
        ∃ t : Fin D → ℚ, ∀ r, (v r : ℚ) = ∑ d, (C' r d : ℚ) * t d

def w795214 : Prop :=
  ∀ (L D H : ℕ) (C' : Fin L → Fin D → ℤ), (∀ r d, |C' r d| ≤ H) →
    ∃ (M : ℤ) (f : Fin L → Fin L → ℤ), M ≠ 0 ∧ |M| ≤ w776621 L H ∧
      (∀ l r, |f l r| ≤ w776621 L H) ∧
      (∀ w : Fin L → ℤ, (∃ z : Fin D → ℤ, ∀ r, ∑ d, C' r d * z d = w r) ↔
        (∀ l, ∑ r, f l r * w r = 0) ∧ ∃ z : Fin D → ℤ, ∀ r, M ∣ w r - ∑ d, C' r d * z d) ∧
      ∀ (w : Fin L → ℤ) (W : ℕ), (∀ r, |w r| ≤ W) →
        (∃ z : Fin D → ℤ, ∀ r, ∑ d, C' r d * z d = w r) →
          ∃ z : Fin D → ℤ, (∀ r, ∑ d, C' r d * z d = w r) ∧
            ∀ d, |z d| ≤ w776621 L H +
              L * w776621 L H * (W + D * (H + 1) * w776621 L H)

def w527533 : Prop := w284796 → w036020 → w795214

def w159165 : Prop :=
  ∀ (q M : ℤ) (F : ℕ), M ≠ 0 → |M| ≤ F → ∀ n t : ℕ, F ≤ n →
    M ∣ q ^ (n + t * F.factorial) - q ^ n

def w221782 (A : ℕ → ℕ) : Prop :=
  ∀ (s G P : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι ≤ s + 1 →
    ∀ (c : ι → ℤ) (p e : ι → ℕ) (I : Finset ι), (∀ i, |c i| ≤ G) →
      (∀ i, p i = 1 ∨ (p i).Prime) → (∀ i, p i ≤ P) →
      w057332 (fun i => c i * (p i : ℤ) ^ e i) I →
        ∀ i ∈ I, ∀ j ∈ I, i ≠ j → p i ≠ 1 →
          (p i ≠ p j → e i < w150389 A s G P) ∧ (p i = p j → e i < e j + w150389 A s G P)

def w143903 (A : ℕ → ℕ) : Prop := w780637 A → w221782 A

def w442208 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (p e : ι → ℕ) (𝓑 : Finset (Finset ι)) (B m₀ P : ℕ),
    0 < P →
    (∀ I ∈ 𝓑, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → p i ≠ 1 →
      (p i ≠ p j → e i < B) ∧ (p i = p j → e i < e j + B)) →
    ∃ e' : ι → ℕ, (∀ i, e' i ≤ e i ∧ P ∣ e i - e' i ∧ (e' i < e i → m₀ ≤ e' i ∧ p i ≠ 1)) ∧
      (∀ i, p i ≠ 1 → e' i ≤ m₀ + P + Fintype.card ι * B) ∧
      ∀ I ∈ 𝓑, ∃ δ : ℕ, ∀ i ∈ I, e i = e' i + δ ∧ (0 < δ → ∀ j ∈ I, p j = p i)

def w841788 (A : ℕ → ℕ) : Prop :=
  ∀ (s L D H : ℕ) (q : Fin s → ℕ) (C : Fin L → Fin s → ℤ) (C' : Fin L → Fin D → ℤ)
    (b : Fin L → ℤ), (∀ i, (q i).Prime) → (∀ i, q i ≤ H) → (∀ r i, |C r i| ≤ H) →
    (∀ r d, |C' r d| ≤ H) → (∀ r, |b r| ≤ H) → ∀ (n : Fin s → ℕ) (z : Fin D → ℤ),
      w714771 q C C' b n z → ∃ (n' : Fin s → ℕ) (z' : Fin D → ℤ),
        w714771 q C C' b n' z' ∧ ∀ i, n' i ≤ w942959 A s L H

def w166759 (A : ℕ → ℕ) : Prop :=
  w795214 → w159165 → w534574 → w221782 A → w442208 →
    w841788 A

def w291862 (A : ℕ → ℕ) : Prop :=
  w841788 A → w795214 → w904656 (w451601 A)

def w433304 : Prop :=
  ∀ B : ℕ × ℕ × ℕ × ℕ → ℕ, Computable B →
    w904656 (fun s L D H => B (s, L, D, H)) → w149941

def w790522 : Prop :=
  ∀ A : ℕ → ℕ, Computable A →
    Computable fun x : ℕ × ℕ × ℕ × ℕ => w451601 A x.1 x.2.1 x.2.2.1 x.2.2.2

def w787658 : Prop :=
  ∀ (K : Type) [Field K] (k : ℕ),
    (∀ c : K, w606810 (fun _ : Fin k → ℤ => c)) ∧
    (∀ (i : Fin k) (μ : Kˣ), w606810 (fun n : Fin k → ℤ => ((μ ^ n i : Kˣ) : K))) ∧
    (∀ f g : (Fin k → ℤ) → K, w606810 f → w606810 g → w606810 (f + g)) ∧
    ∀ f g : (Fin k → ℤ) → K, w606810 f → w606810 g → w606810 (f * g)

def w717354 : Prop :=
  ∀ (K : Type) [Field K] (N k : ℕ) (B : Fin (k + 1) → Matrix (Fin N) (Fin N) K)
    (A : Fin k → (Matrix (Fin N) (Fin N) K)ˣ),
    (∀ i, w196806 (A i : Matrix (Fin N) (Fin N) K)) →
      ∀ G : MvPolynomial (Fin N × Fin N) K,
        w606810 fun n => MvPolynomial.eval (fun x => w043302 B A n x.1 x.2) G

def w263180 : Prop := w787658 → w717354


def w973220 (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), Module.finrank ℚ K = d →
    ∀ (T : Finset (FinitePlace K)) (r k : ℕ) (a : Fin r → K) (β : Fin r → Fin k → Kˣ),
    (∀ j i, w610528 T (β j i : K)) → ∀ n, w289890 a β n = 0 →
      ∃ P : Finset (Finset (Fin r)),
        (∀ I ∈ P, w057332 (fun j => a j * (w759223 (β j) n : K)) I) ∧
        (∀ I ∈ P, ∀ J ∈ P, I ≠ J → Disjoint I J) ∧ (∀ j, a j ≠ 0 → ∃ I ∈ P, j ∈ I) ∧
        ∀ I ∈ P, ∀ j₀ ∈ I, ∀ j ∈ I,
          w819823 ![((w759223 (β j) n / w759223 (β j₀) n : Kˣ) : K)] ≤
            A (I.card - 1) d * (1 + ∑ j' ∈ I, w819823 ![a j' / a j₀] +
              Real.log |(discr K : ℝ)| + Real.log (w285502 T))

def w665815 (A : ℕ → ℕ → ℕ) : Prop := w576968 A → w973220 A

def w578107 (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), Module.finrank ℚ K = d →
    ∀ (T : Finset (FinitePlace K)) (r : ℕ) (a x : Fin r → K) (I : Finset (Fin r)) (j₀ : Fin r),
    j₀ ∈ I → x j₀ = 1 → (∀ j ∈ I, w610528 T (x j)) →
    w057332 (fun j => a j * x j) I → ∀ j ∈ I,
      w819823 ![x j] ≤ A (I.card - 1) d * (1 + ∑ j' ∈ I, w819823 ![a j' / a j₀] +
        Real.log |(discr K : ℝ)| + Real.log (w285502 T))

def w328538 (A : ℕ → ℕ → ℕ) : Prop := w576968 A → w578107 A

def w239410 (A : ℕ → ℕ → ℕ) : Prop :=
  w534574 → w578107 A → w973220 A

end w439130.v447140.v804606
