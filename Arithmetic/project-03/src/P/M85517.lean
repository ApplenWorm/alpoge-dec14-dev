module
public import P.M44426

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606

section w768171

variable {K : Type} [Field K] {k r : ℕ}

def w759223 (γ : Fin k → Kˣ) (n : Fin k → ℤ) : Kˣ := ∏ i, γ i ^ n i

def w289890 (a : Fin r → K) (β : Fin r → Fin k → Kˣ) (n : Fin k → ℤ) : K :=
  ∑ j, a j * (w759223 (β j) n : K)

def w179551 (β : Fin r → Fin k → Kˣ) (I : Finset (Fin r)) (j₀ : Fin r) (n : Fin k → ℤ) :
    Fin r → K :=
  fun j => if j ∈ I then ((w759223 (β j) n / w759223 (β j₀) n : Kˣ) : K) else 1

def w606810 (f : (Fin k → ℤ) → K) : Prop :=
  ∃ (r : ℕ) (a : Fin r → K) (β : Fin r → Fin k → Kˣ), ∀ n, f n = w289890 a β n

end w768171

def w607184 {k : ℕ} (E : Set (Fin k → ℤ)) : Prop :=
  ∃ (m : ℕ) (c : Fin m → Fin k → ℤ) (H : Fin m → AddSubgroup (Fin k → ℤ)),
    E = {x | ∃ l, x - c l ∈ H l}

def w057332 {ι R : Type} [AddCommMonoid R] (y : ι → R) (I : Finset ι) : Prop :=
  2 ≤ I.card ∧ (∀ i ∈ I, y i ≠ 0) ∧ ∑ i ∈ I, y i = 0 ∧ ∀ J ⊂ I, J.Nonempty → ∑ i ∈ J, y i ≠ 0

def w714771 {s L D : ℕ} (q : Fin s → ℕ) (C : Fin L → Fin s → ℤ) (C' : Fin L → Fin D → ℤ)
    (b : Fin L → ℤ) (n : Fin s → ℕ) (z : Fin D → ℤ) : Prop :=
  ∀ r, ∑ i, C r i * (q i : ℤ) ^ n i + ∑ d, C' r d * z d = b r

def w776621 (L H : ℕ) : ℕ := L.factorial * (H + 1) ^ L

def w806717 (L H : ℕ) : ℕ := (L + 1) * w776621 L H * (H + 1)

def w124475 (A : ℕ → ℕ) (s : ℕ) : ℕ := ∑ m ∈ Finset.range (s + 1), A m

def w150389 (A : ℕ → ℕ) (s G P : ℕ) : ℕ :=
  (2 * G ^ (s + 1) * P ^ (s + 1)) ^ w124475 A s * G

def w942959 (A : ℕ → ℕ) (s L H : ℕ) : ℕ :=
  w776621 L H + (w776621 L H).factorial + (s + 2) * w150389 A s (w806717 L H) (H + 1)

def w577844 (A : ℕ → ℕ) (s L H : ℕ) : ℕ := (H + 1) + s * (H + 1) * (H + 1) ^ w942959 A s L H

def w451601 (A : ℕ → ℕ) (s L D H : ℕ) : ℕ :=
  w942959 A s L H + w776621 L H +
    L * w776621 L H * (w577844 A s L H + D * (H + 1) * w776621 L H)

section w406757

variable {K : Type} [Field K] {N k : ℕ}

def w196806 (A : Matrix (Fin N) (Fin N) K) : Prop :=
  ∃ (P : (Matrix (Fin N) (Fin N) K)ˣ) (μ : Fin N → K),
    A = (P : Matrix (Fin N) (Fin N) K) * Matrix.diagonal μ *
      ((P⁻¹ : (Matrix (Fin N) (Fin N) K)ˣ) : Matrix (Fin N) (Fin N) K)

def w043302 (B : Fin (k + 1) → Matrix (Fin N) (Fin N) K)
    (A : Fin k → (Matrix (Fin N) (Fin N) K)ˣ) (n : Fin k → ℤ) : Matrix (Fin N) (Fin N) K :=
  B 0 * (List.ofFn fun i : Fin k =>
    ((A i ^ n i : (Matrix (Fin N) (Fin N) K)ˣ) : Matrix (Fin N) (Fin N) K) * B i.succ).prod

end w406757

end w439130.v447140.v804606
