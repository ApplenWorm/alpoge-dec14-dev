module
public import P.M24331
public import P.M51566
public import P.M61271
public import P.M03602
public import P.M93135
public import P.M00268
public import P.M98793

@[expose] public section

noncomputable section

namespace w439130.w611278

open w357961 w357961.w560388.w846893 MvPolynomial w439130

def w147369 (T C : ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : v897773 ι) (s : ℕ), V.w016848 s →
    ∀ (K : Type) [Field K] (f : MvPolynomial ι K),
      (∀ (S : Type) [Field S] [Algebra K S] (x : ι → S), (∀ i, aeval x (V.eqn i) = 0) →
        aeval x V.Δ ≠ 0 → aeval x f = 0) →
      ∃ c : V.dependent → MvPolynomial ι K,
        (∀ i, (c i).totalDegree ≤ C s * (f.totalDegree + 1)) ∧
        map (Int.castRingHom K) V.Δ ^ (T s * (f.totalDegree + 1)) * f =
          ∑ i, c i * map (Int.castRingHom K) (V.eqn i)

def w857580 : Prop :=
  w298279 → ∀ G : ℕ → ℕ, w439130.w364882.v334149 G →
    w147369 (fun s => G (2 * s) + 1) (fun s => G (2 * s) + (G (2 * s) + 1) * s)

def w229181 (T k₁ p₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : v897773 ι) (s k : ℕ), V.w016848 s →
    ∀ (p : ℕ) [Fact p.Prime], p₀ s k < p →
    ∀ A : v129527 (w080701.w702044 p) (fun _ : ι => 2), A ∈ w271546 p _ _ 1 k →
      (∀ (S : Type) [Field S] [Algebra (w080701.w702044 p) S] (x : w300491 p ι S), V.w884527 x →
        ev (w080701.w702044 p) _ x A = 0) →
      ∃ B : V.dependent → Fin 2 → v129527 (w080701.w702044 p) (fun _ : ι => 2),
        (∀ i j, B i j ∈ w271546 p _ _ 1 (k₁ s k)) ∧
        V.w647281 p ^ T s k * A = ∑ i, ∑ j, B i j * (V.v064536 p i).coeff j

def w645302 : Prop :=
  ∀ T C : ℕ → ℕ, w147369 T C →
    w229181 (w549131 T) (w360374 T C)
      (fun _ _ => 0)

def w149461 (J₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : v897773 ι) (N k n : ℕ),
    V.w016848 N → 0 < k → k ≤ N →
    ∀ (J : ℝ) (z : ι → ℤ) (τ : ι → ℝ) (u : ι) (γ : ℝ) (M : ℤ),
      (J₀ N n : ℝ) ≤ J → (∀ l, v023688 (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
      (∀ i, eval z (V.eqn i) = 0) → 0 < z u → 0 ≤ γ → M ≠ 0 → eval z V.Δ ∣ M → v023688 M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
        ∃ P R : v129527 (w080701.w702044 p) (fun _ : ι => 2),
          P ∈ w271546 p _ _ 1 k ∧ R ∈ w271546 p _ _ 1 k ∧ P ∈ w271546 p _ _ τ γ ∧
          ev (w080701.w702044 p) _ (w664217 p (w080701.w702044 p) z) P ≠ 0 ∧
          ∀ (S : Type) [Field S] [Algebra (w080701.w702044 p) S] (x : w300491 p ι S), V.w884527 x →
            ev (w080701.w702044 p) _ x P = ev (w080701.w702044 p) _ x (w199037 p _ _ (X u) * R)) →
      v023688 (z u) ≤ (γ + 1 / (n + 1 : ℝ)) * J

def w761403 (T k₁ : ℕ → ℕ → ℕ) (N : ℕ) : ℕ := N + 1 + T N (N + 1) + k₁ N (N + 1)

def w254311 (C₀ : ℕ → ℕ) (T k₁ : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  (C₀ (w761403 T k₁ N) + 1) * (n + 1) + 1

def w430535 (T k₁ p₀ : ℕ → ℕ → ℕ) (C₀ p₁ : ℕ → ℕ) (k' : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  N + k' (w761403 T k₁ N) (w254311 C₀ T k₁ N n) + w254311 C₀ T k₁ N n +
    p₀ N (N + 1) + p₁ (w761403 T k₁ N) + 2 * N + 2

def w796410 (B : ℕ → ℕ) (T k₁ p₀ : ℕ → ℕ → ℕ) (C₀ p₁ : ℕ → ℕ)
    (k' : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  B (w430535 T k₁ p₀ C₀ p₁ k' N n) * (N + 1) + 1

def w512203 : Prop :=
  ∀ (B : ℕ → ℕ) (T k₁ p₀ : ℕ → ℕ → ℕ) (C₀ p₁ : ℕ → ℕ) (k' : ℕ → ℕ → ℕ),
    w109773 B → w229181 T k₁ p₀ → w638799 C₀ p₁ k' →
      w149461 (w796410 B T k₁ p₀ C₀ p₁ k')

def w988167 (g : ℕ) : ℕ := 2 ^ g + 2 * g

def w284441 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : w439130.w250134.w618655.v810778 ι) (g : ℕ), 𝒟.v686540 g →
    ∃ V : v897773 ι, V.w016848 (w988167 g) ∧ V.Δ = 𝒟.E ∧
      Ideal.span (Set.range V.eqn) = Ideal.span (Set.range 𝒟.rel)

def w224481 (w517287 : ℕ → ℕ) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ)
    (D : MvPolynomial ι ℤ) (N : ℕ), w299498 ρ N → D.totalDegree ≤ N →
    (∀ a, |D.coeff a| ≤ N) → ∀ z : ι → ℤ, (∀ j, eval z (ρ j) = 0) → eval z D ≠ 0 →
    ∃ V : v897773 ι, V.w016848 (w517287 N) ∧ (∀ i, eval z (V.eqn i) = 0) ∧ eval z V.Δ ≠ 0 ∧
      ∀ (R : Type) [CommRing R] (x : ι → R), (∀ i, aeval x (V.eqn i) = 0) →
        IsUnit (aeval x V.Δ) → (∀ j, aeval x (ρ j) = 0) ∧ IsUnit (aeval x D)

def w310269 (N : ℕ) : ℕ := N * N + 2 * N + 2

def w969047 (G₁ G₂ T : ℕ → ℕ) (N : ℕ) : ℕ :=
  w988167 (G₁ (w310269 N)) +
    G₂ ((T (w988167 (G₁ (w310269 N))) * (N + 1) + 1) *
        (w988167 (G₁ (w310269 N)) + 1) * (w310269 N + 1) + 2) ^ N *
      2 ^ w988167 (G₁ (w310269 N))

def w673046 : Prop :=
  ∀ (G₁ G₂ T C : ℕ → ℕ), w439130.w250134.w618655.w815477 G₁ → w284441 →
    w147369 T C → w439130.w364882.v129817 G₂ →
      w224481 (w969047 G₁ G₂ T)

def w102716 (w517287 : ℕ → ℕ) (J₀ : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  J₀ (w517287 N + N + 1) n + 8 * (w517287 N + 1) ^ 2

def w630442 : Prop :=
  ∀ (w517287 : ℕ → ℕ) (J₀ : ℕ → ℕ → ℕ), w224481 w517287 → w149461 J₀ →
    w649690 (w102716 w517287 J₀)


def w732099 (J₀ : ℕ → ℕ → ℕ) (F : ℕ → ℕ → ℕ → ℕ) (a' p₀ : ℕ → ℕ → ℕ) (a₁ : ℕ → ℕ)
    (w873598 : ℕ → ℕ → ℕ → ℕ → ℕ) (w609625 : ℕ → ℕ) (N d n : ℕ) : ℕ :=
  let N' := N + d
  let a := a₁ n + 1
  let b' := a' N' a
  let c := w873598 N' n a b' + 1
  let f := F N' a b'
  let k := 1 + a * N + b' + 2 + N + p₀ N' a + f + f * (f + 1)
  let j := J₀ (k + f) (64 * c * (n + 1)) + 4 * (n + 1) * b' * c + 1
  (c + 1) * (N' + 1) * (N' * j + w609625 N' + 1)

def w617777 : Prop :=
  ∀ (J₀ : ℕ → ℕ → ℕ) (F : ℕ → ℕ → ℕ → ℕ) (a' p₀ : ℕ → ℕ → ℕ) (a₁ : ℕ → ℕ)
    (w873598 : ℕ → ℕ → ℕ → ℕ → ℕ) (w609625 : ℕ → ℕ),
    w649690 J₀ → w922907 → w134858 F → w029791 →
    w710036 a' p₀ → w760198 → w097960 →
    w904445 → w891959 a₁ w873598 → w065085 →
    w203428 w609625 → w371875 (w732099 J₀ F a' p₀ a₁ w873598 w609625)

def w760517 (G M₀ : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → 0 < M₀ g ∧ ∀ M : ℕ, 0 < M → M₀ g ∣ M →
    ∃ 𝒞 : Cone, ∃ b ≤ G (g + M), 𝒞.v907411 g M ∧ 𝒞.w016848 (G (g + M)) ∧
      𝒞.w276765 g (g * w277345 g - 2) b fun _ => G (g + M)

def w555207 (G F : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ) (g n M d : ℕ) : ℕ :=
  d * C (G (g + M) + g + g * G (g + M) + 1) (F (G (g + M)) * d) n

def w422780 : Prop :=
  ∀ (G M₀ F : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ), w760517 G M₀ → w371875 C →
    w417328 F → w134122 →
      w817843 M₀ (w555207 G F C)

end w439130.w611278
