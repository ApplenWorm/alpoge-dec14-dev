module
public import P.M93139
public import P.M90796
public import P.M59555

@[expose] public section

noncomputable section
namespace w439130.w966260.w738162
open w357961 w357961.w560388.w846893 MvPolynomial NumberField w439130.w966260.Core

abbrev w241067 (B : Type) (s A : ℕ) := B × Fin 3 × (Fin s → Set.Icc (-(A : ℤ)) A)

variable {γ Φ B : Type} {s A : ℕ}

def w241067.w891010 (f : w241067 B s A) (i : Fin s) : ℤ := (f.2.2 i).1

def w241067.v874003 (f : w241067 B s A) : ℕ := if f.2.1 = 0 then 0 else 1

def w241067.w168884 (l c W : ℕ) (f : w241067 B s A) : ℕ :=
  if f.2.1 = 0 then (if f.w891010 = 0 then 0 else min (l + c + ∑ i, (f.w891010 i).natAbs) W) else W

abbrev w891346 (γ Φ B : Type) (s A : ℕ) :=
  w851393 γ (Fin s ⊕ w241067 B s A × Bool) (Φ ⊕ Unit ⊕ Fin s) (Option (Fin s)) (w241067 B s A)

def w950545 (𝓜 : v827334 γ s Φ B) (l c W D₀ : ℕ) (𝒜 : w891346 γ Φ B s A) : Prop :=
  let w876644 := (rename (Sum.map id Sum.inl) :
    MvPolynomial (γ ⊕ Fin s) ℤ →ₐ[ℤ] MvPolynomial (γ ⊕ (Fin s ⊕ w241067 B s A × Bool)) ℤ).toRingHom
  (∀ f, 𝒜.w598983 f = false ↔ f.2.1 = 0) ∧ 𝒜.W = 𝓜.W.map w876644 ∧ (∀ f, 𝒜.w646542 f none = Polynomial.X ∧ 𝒜.w456816 f none = 0) ∧
  (∀ f i, 𝒜.w646542 f (some i) = (𝓜.mp (𝓜.fr f.1 i)).map w876644 ∧ 𝒜.w456816 f (some i) = (𝓜.el (𝓜.fr f.1 i)).map w876644) ∧
  ∀ (κ : γ → ℤ) (S : Type) [CommRing S] (x : Fin s ⊕ w241067 B s A × Bool → S) (Θ : S),
    let D := w294026 κ x 𝒜.D
    let dl := w294026 κ (fun i => x (.inl i)) 𝓜.dl
    let el := fun a => w634623 κ (fun i => x (.inl i)) Θ (𝓜.el a)
    (IsUnit D ↔ IsUnit dl ∧ ∀ v, IsUnit (x (.inr v))) ∧ ∀ f,
      let u := x (.inr (f, false))
      let ϖ := x (.inr (f, true))
      (∀ a, dl * w634623 κ x Θ (𝒜.y f (.inl a)) = D * ϖ * el a) ∧ w634623 κ x Θ (𝒜.y f (.inr (.inl ()))) = D * ϖ ∧
      (∀ i, dl * u ^ (-(f.w891010 i + f.v874003)).toNat * w634623 κ x Θ (𝒜.y f (.inr (.inr i))) =
        D * u ^ (f.w891010 i + f.v874003).toNat * el (𝓜.inv (𝓜.fr f.1 i))) ∧
      dl ^ l * ϖ ^ D₀ * u ^ f.w168884 l c W * w634623 κ x Θ (𝒜.be f) = D * el (𝓜.w353116 f.1) ^ l ∧
      w634623 κ x 0 (𝒜.w476996 f none) = D * u ∧
      ∀ i Ξ, dl * u ^ (f.w891010 i).toNat * w634623 κ x Ξ (𝒜.w476996 f (some i)) = D * u ^ (-f.w891010 i).toNat * Ξ

def w217488 : Prop := ∀ (γ Φ B : Type) [Fintype B] (s A l c W D₀ : ℕ) (𝓜 : v827334 γ s Φ B) (w379032 : w241067 B s A),
  ∃ 𝒜 : w891346 γ Φ B s A, 𝒜.inf = w379032 ∧ w950545 𝓜 l c W D₀ 𝒜

def w641791 : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : v827334 γ s Φ B),
  ∃ g : ℕ, 0 < g ∧ ∀ c : γ → ℤ, 𝓜.w165908 c → ∃ (𝒜 : Type) (_ : CommRing 𝒜) (M : w875186 ℤ 𝒜 s g 𝓜.W.natDegree Φ B),
    (∀ β i, M.fr β i = 𝓜.fr β i) ∧ M.root = 𝓜.root ∧ (∀ β, M.v054334 β = M.gen (𝓜.w353116 β)) ∧
    ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] (T : Fin s → TruncatedWittVector p n S)
      (Θ : TruncatedWittVector p n S), IsUnit (w294026 c T 𝓜.dl) → w634623 c T Θ 𝓜.W = 0 →
      ∃ χ : 𝒜 →+* TruncatedWittVector p n S, (∀ i, χ (M.gen (𝓜.fr 𝓜.root i)) = T i) ∧
        ∀ f, w294026 c T 𝓜.dl * χ (M.gen f) = w634623 c T Θ (𝓜.el f)

def w698235 : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : v827334 γ s Φ B), 0 < s →
  ∃ c D₀ : ℕ, 0 < c ∧ ∀ (l A : ℕ) (𝒜 : w891346 γ Φ B s A), w950545 𝓜 l c (2 ^ l * s * (l + c) + c) D₀ 𝒜 →
    ∀ κ, 𝓜.w165908 κ → ∀ (p : ℕ) [Fact p.Prime], 2 * 2 ^ l ≤ p → A < p →
      ∃ (Q₀ : v129527 (w080701.w702044 p) fun _ : Fin s => 2 ^ l + 1)
        (R : w241067 B s A → v129527 (w080701.w702044 p) fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => 2 ^ l + 1),
        Q₀ ≠ 0 ∧ Q₀ ∈ w271546 p _ _ 1 (4 * (2 ^ l * s * (l + c) + c) : ℕ) ∧
        ∀ f, R f ∈ w271546 p _ _ 1 (D₀ + 4 * (2 ^ l * s * (l + c) + c) : ℕ) ∧
          R f ∈ w271546 p _ _ (Sum.elim 0 1) (4 * (2 ^ l * s * (l + c) + c) : ℕ) ∧
          𝒜.w042895 κ p (2 ^ l + 1) f Q₀ (R f)

def w807530 : Prop := w641791 → (∀ (p : ℕ) [Fact p.Prime], w865998 p (w080701.w702044 p)) → w698235

def w874400 : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 : v827334 γ s Φ B) (k : ℕ), 0 < k →
  ∃ C₁ J₁ : ℕ, ∀ (J : ℝ) (κ : γ → ℤ) (t : Fin s → ℚ) (L : Type) [Field L] [NumberField L] (ϑ : L), J₁ ≤ J →
    (∀ g, v023688 (κ g) ≤ J) → 𝓜.w165908 κ → (∀ i, Height.logHeight₁ (t i) ≤ k * J) → w294026 κ t 𝓜.dl ≠ 0 →
    w634623 κ (fun i => (t i : L)) ϑ 𝓜.W = 0 →
    ∃ v : ℤ, v ≠ 0 ∧ v023688 v ≤ C₁ * J ∧ ∀ a, IsIntegral ℤ ((v : L) * 𝓜.val κ t ϑ a) ∧
      ∀ τ : L →+* ℂ, ‖τ (𝓜.val κ t ϑ a)‖ ≤ Real.exp (C₁ * J)

open Classical in
def w915604 : Prop := ∀ (Φ B : Type) [Fintype B] (s A l c W D₀ w189078 δ : ℕ) (L : Type) [Field L] [NumberField L]
  [IsGalois ℚ L] (x : Φ → L) (inv : Φ → Φ) (fr : B → Fin s → Φ) (w353116 : B → Φ) (w : Nat.Primes → w682678 L) (β : Nat.Primes → B)
  (τ : L →+* ℂ) (βi : B) (v E : ℤ) (H : ℝ), 0 < s → 0 < W → W + w189078 ≤ A → v ≠ 0 → E ≠ 0 → v023688 v ≤ H →
  (∀ a, x a * x (inv a) = 1 ∧ IsIntegral ℤ ((v : L) * x a) ∧ ‖τ (x a)‖ ≤ Real.exp H) →
  (∀ q : Nat.Primes, Over (w q) q ∧ (¬ ((q : ℕ) : ℤ) ∣ E → ∀ i, w581013 (w q) (x (fr (β q) i)))) →
  ∃ (a : w241067 B s A × Bool → ℚ) (Ps : Finset Nat.Primes) (cls : Nat.Primes → w241067 B s A)
    (w379032 : w241067 B s A),
    let u := fun f => ((a (f, false) : ℚ) : L)
    let ϖ := fun f => ((a (f, true) : ℚ) : L)
    let b := fun f : w241067 B s A => x (w353116 f.1) ^ l / (ϖ f ^ D₀ * u f ^ f.w168884 l c W)
    let All := fun (f : w241067 B s A) (P : L → Prop) => (∀ y, P (ϖ f * x y)) ∧ P (ϖ f) ∧ P (u f) ∧
      ∀ i, P (u f ^ (f.w891010 i + f.v874003) * x (inv (fr f.1 i))) ∧ P (x (fr f.1 i) * u f ^ (-f.w891010 i))
    (∀ n, a n ≠ 0 ∧ Height.logHeight₁ (a n) ≤ 2 * H + 1) ∧ (∀ q : Nat.Primes, q ∈ Ps ↔ ((q : ℕ) : ℤ) ∣ v) ∧
    (∀ q ∈ Ps, (cls q).1 = β q ∧ All (cls q) (fun y => (w q).valuation L y ≤ 1) ∧
      ((cls q).2.1 = 0 → δ < (q : ℕ) ∧ ¬ ((q : ℕ) : ℤ) ∣ E)) ∧
    All w379032 (fun y => ‖τ y‖ ≤ 1) ∧
    l * ((∑ᶠ q : Nat.Primes, (w628036 (w q) q (x (w353116 (β q))) -
          if ∀ i, (w q).valuation L (x (fr (β q) i)) = 1 then 0 else 1) * Real.log (q : ℕ)) -
        Real.log ‖τ (x (w353116 βi))‖) - (2 * D₀ + c + s + 3) * H - D₀ - W - A * (v023688 E + δ ^ 2) ≤
      (∑ q ∈ Ps, (w628036 (w q) q (b (cls q)) - 1 - if (cls q).2.1 = 0 then 0 else (w189078 : ℝ)) * Real.log (q : ℕ)) -
        Real.log ‖τ (b w379032)‖

def w184548 : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : w682678 L) (q : ℕ) (v : ℤ) (y y' : L), Over w q → v ≠ 0 →
  y * y' = 1 → IsIntegral ℤ ((v : L) * y) → IsIntegral ℤ ((v : L) * y') → |w628036 w q y| ≤ padicValInt q v

def w566276 : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : w682678 L) (q : ℕ), Over w q →
  (∀ a : ℚ, a ≠ 0 → w628036 w q (a : L) = padicValRat q a) ∧
  (∀ y y' : L, y ≠ 0 → y' ≠ 0 → w628036 w q (y * y') = w628036 w q y + w628036 w q y') ∧
  ∀ y : L, y ≠ 0 → (w.valuation L y ≤ 1 ↔ 0 ≤ w628036 w q y) ∧ (w.valuation L y = 1 ↔ w628036 w q y = 0)

def w322188 : Prop := ∀ (a lam n : ℝ) (W : ℕ), 0 < W → |a| ≤ n → n < W * lam →
  ∃ e : ℤ, |e| ≤ W ∧ 0 ≤ a - e * lam ∧ a - e * lam < lam

def w784899 : Prop := ∀ (φ : Type) [DecidableEq φ] (v : ℤ) (cls : Nat.Primes → φ) (w433707 : Nat.Primes → ℕ), v ≠ 0 →
  (∀ q : Nat.Primes, ((q : ℕ) : ℤ) ∣ v → w433707 q ≤ 2 * padicValInt q v) →
  ∃ (Ps : Finset Nat.Primes) (u : φ → ℕ), (∀ q, q ∈ Ps ↔ ((q : ℕ) : ℤ) ∣ v) ∧
    ∑ q ∈ Ps, (padicValInt q v : ℝ) * Real.log (q : ℕ) = v023688 v ∧
    (∀ f, 0 < u f ∧ Real.log (u f) ≤ 2 * v023688 v) ∧ ∀ q ∈ Ps, padicValNat q (u (cls q)) = w433707 q

def w891615 : Prop := ∀ (v E : ℤ) (A δ : ℕ) (Ps : Finset Nat.Primes), v ≠ 0 → E ≠ 0 → 0 < A →
  (∀ q ∈ Ps, A < padicValInt q v ∨ ((q : ℕ) : ℤ) ∣ E ∨ (q : ℕ) ≤ δ) →
  ∑ q ∈ Ps, Real.log (q : ℕ) ≤ v023688 v / A + v023688 E + δ ^ 2

def w888770 : Prop := ∀ (Φ : Type) (s W D₀ l : ℕ) (L : Type) [Field L] [NumberField L] (x : Φ → L) (inv : Φ → Φ)
  (ξ : Fin s → Φ) (φ : Φ) (τ : L →+* ℂ) (H : ℝ), 0 < W → 0 ≤ H → (∀ a, x a * x (inv a) = 1 ∧ ‖τ (x a)‖ ≤ Real.exp H) →
  ∃ (u ϖ : ℚ) (e : Fin s → ℤ), u ≠ 0 ∧ ϖ ≠ 0 ∧ Height.logHeight₁ u ≤ 2 * H + 1 ∧ Height.logHeight₁ ϖ ≤ 2 * H + 1 ∧
    (∀ i, |e i| ≤ W) ∧ (∀ a, ‖τ ((ϖ : L) * x a)‖ ≤ 1) ∧ ‖τ (ϖ : L)‖ ≤ 1 ∧ ‖τ (u : L)‖ ≤ 1 ∧
    (∀ i, ‖τ ((u : L) ^ (e i + 1) * x (inv (ξ i)))‖ ≤ 1 ∧ ‖τ (x (ξ i) * (u : L) ^ (-e i))‖ ≤ 1) ∧
    -(l * Real.log ‖τ (x φ)‖) - D₀ * (H + 1) - H - W ≤ -Real.log ‖τ (x φ ^ l / ((ϖ : L) ^ D₀ * (u : L) ^ W))‖

def w281920 : Prop := w322188 → w888770

def w458346 : Prop := w864755 → w184548 → w566276 → w322188 → w784899 → w891615 → w888770 → w915604

def w064311 : Prop := w217488 → w698235 → w874400 → w915604 → w784899 → w761190 → w950512

end w439130.w966260.w738162
