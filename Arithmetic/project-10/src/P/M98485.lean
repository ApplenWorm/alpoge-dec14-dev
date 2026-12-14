module
public import P.M74175
public import P.M24050

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.Core
open w357961 w357961.w560388.w846893 MvPolynomial NumberField IsDedekindDomain

abbrev w682678 (L : Type) [Field L] [NumberField L] := HeightOneSpectrum (𝓞 L)
section
variable {L : Type} [Field L] [NumberField L]
def v121985 (w : w682678 L) (y : L) : ℤ := -WithZero.log (w.valuation L y)
def Over (w : w682678 L) (q : ℕ) : Prop := q.Prime ∧ (q : 𝓞 L) ∈ w.asIdeal
def w628036 (w : w682678 L) (q : ℕ) (y : L) : ℝ := (v121985 w y : ℝ) / (v121985 w (q : L) : ℝ)
def w827422 (w : w682678 L) (g : L ≃ₐ[ℚ] L) : Prop := ∀ y : L, w.valuation L y ≤ 1 → w.valuation L (g y - y) < 1
def w581013 (w : w682678 L) (y : L) : Prop := ∀ g, w827422 w g → g y = y
end

def w294026 {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) : MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim (fun g => (c g : S)) x)
def w634623 {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S :=
  a.eval₂ (w294026 c x) Θ
def w647678 {p : ℕ} {S : Type} (n : ℕ) (a b : WittVector p S) : Prop := ∀ j < n, a.coeff j = b.coeff j
def v667774 {σ : Type} (κ m : ℕ) (J : ℝ) (t : σ → ℚ) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ v665907 κ m J H ∧ aeval t H = 0

def w049283 (p : ℕ) [Fact p.Prime] {σ ν ζ : Type} (n : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ) (b : ζ → MvPolynomial (σ ⊕ ν) ℤ) (i : ν)
    (Q₀ : v129527 (w080701.w702044 p) fun _ : σ => n) (R : v129527 (w080701.w702044 p) fun _ : ζ => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (w080701.w702044 p) S] (x : w300491 p (σ ⊕ ν) S) (y : w300491 p ζ S),
    IsUnit ((aeval x D).coeff 0) → (∀ w, w647678 n (aeval x D * y w) (aeval x (b w))) →
    ev (w080701.w702044 p) _ (fun l => x (.inl l)) Q₀ = (x (.inr i)).coeff 0 ^ p ^ (n - 1) * ev (w080701.w702044 p) _ y R
def w679151 (σ ν ζ φ : Type) (n k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (t : σ ⊕ ν → ℚ) (D : MvPolynomial (σ ⊕ ν) ℤ) (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν)
    (cls : Nat.Primes → φ) (M : ℤ), J₀ ≤ J → (∀ l, Height.logHeight₁ (t l) ≤ k * J) → v665907 k Q J D → (∀ f w, v665907 k Q J (b f w)) →
    aeval t D ≠ 0 → (∀ f, t (.inr (bi f)) ≠ 0) →
    (∀ (q : Nat.Primes) w, 0 ≤ padicValRat q (aeval t (b (some (cls q)) w) / aeval t D)) →
    (∀ w, Q * Real.log (max 1 |((aeval t (b none w) / aeval t D : ℚ) : ℝ)|) ≤ J) →
    J / k ≤ (∑ᶠ q : Nat.Primes, (padicValRat q (t (.inr (bi (some (cls q))))) : ℝ) * Real.log (q : ℕ)) -
      Real.log |(t (.inr (bi none)) : ℝ)| →
    M ≠ 0 → v023688 M ≤ k * J →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
      ∃ (Q₀ : v129527 (w080701.w702044 p) fun _ : σ => n) (R : Option φ → v129527 (w080701.w702044 p) fun _ : ζ => n), Q₀ ≠ 0 ∧
        Q₀ ∈ w271546 p _ _ 1 k ∧ ∀ f, R f ∈ w271546 p _ _ 1 k ∧ w049283 p n D (b f) (bi f) Q₀ (R f)) →
    v667774 κ m J fun l => t (.inl l)
def w682469 : Prop :=
  ∀ (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (n k : ℕ), 0 < n → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q, w679151 σ ν ζ φ n k κ m J₀ Q

structure w851393 (γ ι η ζ φ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  y : φ → η → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  be : φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  w456816 : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  w646542 : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  w476996 : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  w598983 : φ → Bool
  inf : φ
  monic : W.Monic ∧ ∀ f i, (w646542 f i).Monic
namespace w851393
variable {γ σ ν η ζ φ : Type} (𝒜 : w851393 γ (σ ⊕ ν) η ζ φ) (c : γ → ℤ)
def w165908 : Prop := ∀ (S : Type) [CommRing S] (x : σ ⊕ ν → S) (Θ : S), IsUnit (w294026 c x 𝒜.D) → w634623 c x Θ 𝒜.W = 0 →
  IsUnit (w634623 c x Θ (Polynomial.derivative 𝒜.W)) ∧ ∀ f i, w634623 c x (w634623 c x Θ (𝒜.w456816 f i)) (𝒜.w646542 f i) = 0
def w042895 (p : ℕ) [Fact p.Prime] (n : ℕ) (f : φ) (Q₀ : v129527 (w080701.w702044 p) fun _ : σ => n)
    (R : v129527 (w080701.w702044 p) fun _ : η ⊕ ζ => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (w080701.w702044 p) S] (x : w300491 p (σ ⊕ ν) S) (Θ : WittVector p S) (Y : η → S)
    (Z : w300491 p ζ S) (β : S), IsUnit ((w294026 c x 𝒜.D).coeff 0) → w647678 n (w634623 c x Θ 𝒜.W) 0 →
    (∀ i, (w294026 c x 𝒜.D).coeff 0 * Y i = (w634623 c x Θ (𝒜.y f i)).coeff 0) →
    (∀ i, w647678 n (w294026 c x 𝒜.D * Z i) (w634623 c x (w634623 c x Θ (𝒜.w456816 f i)) (𝒜.w476996 f i))) →
    (w294026 c x 𝒜.D).coeff 0 * β = (w634623 c x Θ (𝒜.be f)).coeff 0 →
    ev (w080701.w702044 p) _ (fun l => x (.inl l)) Q₀ =
      β ^ p ^ (n - 1) * ev (w080701.w702044 p) _ (Sum.elim (fun i => WittVector.teichmuller p (Y i)) Z) R
variable {L : Type} [Field L] [NumberField L] (t : σ ⊕ ν → ℚ) (ϑ : L)
def v749107 (t : σ ⊕ ν → ℚ) (L : Type) [Field L] [NumberField L] : σ ⊕ ν → L := fun l => (t l : L)
def w491099 (f : φ) (i : η) : L := w634623 c (v749107 t L) ϑ (𝒜.y f i) / w294026 c (v749107 t L) 𝒜.D
def v996149 (f : φ) : L := w634623 c (v749107 t L) ϑ (𝒜.be f) / w294026 c (v749107 t L) 𝒜.D
def w139685 (f : φ) (i : ζ) : L := w634623 c (v749107 t L) ϑ (𝒜.w456816 f i)
def w011396 (f : φ) (i : ζ) : L := w634623 c (v749107 t L) (𝒜.w139685 c t ϑ f i) (𝒜.w476996 f i) / w294026 c (v749107 t L) 𝒜.D
end w851393
def w761190 : Prop :=
  ∀ (δ n : ℕ), 0 < n → ∃ C : ℕ, ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] [Fintype φ]
    (𝒜 : w851393 γ (σ ⊕ ν) η ζ φ) (w568087 k : ℕ), 0 < k → 𝒜.W.natDegree ≤ δ → (∀ f i, (𝒜.w646542 f i).natDegree ≤ δ) →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (M : ℤ), J₀ ≤ J → (∀ g, Q * v023688 (c g) ≤ J) → 𝒜.w165908 c →
      (∀ l, Height.logHeight₁ (t l) ≤ k * J) → w294026 c t 𝒜.D ≠ 0 → (∀ f i, ((𝒜.w646542 f i).map (w294026 c t)).Separable) →
      M ≠ 0 → v023688 M ≤ k * J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (Ps : Finset Nat.Primes) (cls : Nat.Primes → φ)
        (w : Nat.Primes → w682678 L) (τ : L →+* ℂ), Nat.card (L ≃ₐ[ℚ] L) ≤ δ → (𝒜.W.map (w294026 c (w851393.v749107 t L))).Splits →
        (∀ f i, ((𝒜.w646542 f i).map (w294026 c (w851393.v749107 t L))).Splits) → w634623 c (w851393.v749107 t L) ϑ 𝒜.W = 0 → (∀ f, 𝒜.v996149 c t ϑ f ≠ 0) →
        (∀ q ∉ Ps, ∀ l, 0 ≤ padicValRat (q : ℕ) (t (.inl l))) → ∑ q ∈ Ps, Real.log (q : ℕ) ≤ k * J →
        (∀ q ∈ Ps, Over (w q) q ∧ (∀ i, (w q).valuation L (𝒜.w491099 c t ϑ (cls q) i) ≤ 1) ∧
          (∀ i, (w q).valuation L (𝒜.w011396 c t ϑ (cls q) i) ≤ 1) ∧
          (𝒜.w598983 (cls q) = false → δ < (q : ℕ) ∧ ∀ i, w581013 (w q) (𝒜.w139685 c t ϑ (cls q) i))) →
        (∀ i, Q * Real.log (max 1 ‖τ (𝒜.w491099 c t ϑ 𝒜.inf i)‖) ≤ J) → (∀ i, Q * Real.log (max 1 ‖τ (𝒜.w011396 c t ϑ 𝒜.inf i)‖) ≤ J) →
        J / k ≤ (∑ q ∈ Ps, (w628036 (w q) q (𝒜.v996149 c t ϑ (cls q)) - 1 - if 𝒜.w598983 (cls q) then (C * (w568087 + 1) : ℝ) else 0) *
          Real.log (q : ℕ)) - Real.log ‖τ (𝒜.v996149 c t ϑ 𝒜.inf)‖ →
        (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
          ∃ (Q₀ : v129527 (w080701.w702044 p) fun _ : σ => n) (R : φ → v129527 (w080701.w702044 p) fun _ : η ⊕ ζ => n), Q₀ ≠ 0 ∧
            Q₀ ∈ w271546 p _ _ 1 k ∧ ∀ f, R f ∈ w271546 p _ _ 1 k ∧
              R f ∈ w271546 p _ _ (Sum.elim 0 1) w568087 ∧ 𝒜.w042895 c p n f Q₀ (R f)) →
        v667774 κ m J fun l => t (.inl l)

structure v827334 (γ : Type) (s : ℕ) (Φ B : Type) where
  dl : MvPolynomial (γ ⊕ Fin s) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  el : Φ → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  mp : Φ → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  inv : Φ → Φ
  fr : B → Fin s → Φ
  root : B
  par : B → B
  rk : B → ℕ
  pos : B → Fin s
  P : B → MvPolynomial (γ ⊕ Option (Fin s)) ℤ
  u : B → Φ
  u' : B → Φ
  w353116 : B → Φ
  monic : W.Monic ∧ ∀ f, (mp f).Monic
  w768924 : ∀ β, rk β ≤ s
  w947049 : rk root = 0
  step : ∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, fr (par β) i = fr β i
namespace v827334
variable {γ Φ B : Type} {s : ℕ} (𝓜 : v827334 γ s Φ B) (c : γ → ℤ)
def arg {S : Type} (v : Φ → S) (β : B) : Option (Fin s) → S := fun o => o.elim (v (𝓜.fr (𝓜.par β) (𝓜.pos β))) fun i => v (𝓜.fr β i)
def w165908 : Prop := ∀ (S : Type) [CommRing S] (T : Fin s → S) (Θ : S) (v : Φ → S), IsUnit (w294026 c T 𝓜.dl) →
  w634623 c T Θ 𝓜.W = 0 → (∀ f, w294026 c T 𝓜.dl * v f = w634623 c T Θ (𝓜.el f)) →
  IsUnit (w634623 c T Θ (Polynomial.derivative 𝓜.W)) ∧
  (∀ f, v f * v (𝓜.inv f) = 1 ∧ w634623 c T (w634623 c T Θ (𝓜.el f)) (𝓜.mp f) = 0) ∧
  (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.w353116 𝓜.root) = ∏ i, T i ∧
  ∀ β ≠ 𝓜.root, w294026 c (𝓜.arg v β) (𝓜.P β) = 0 ∧ v (𝓜.u β) * w294026 c (𝓜.arg v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
    v (𝓜.u' β) * w294026 c (𝓜.arg v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
    v (𝓜.w353116 β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) = -(v (𝓜.w353116 (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))
variable {L : Type} [Field L] [NumberField L]
def val (t : Fin s → ℚ) (ϑ : L) (f : Φ) : L :=
  w634623 c (fun i => (t i : L)) ϑ (𝓜.el f) / w294026 c (fun i => (t i : L)) 𝓜.dl
open Classical in
def v874003 (t : Fin s → ℚ) (ϑ : L) (w : w682678 L) (β : B) : ℝ := if ∀ i, w.valuation L (𝓜.val c t ϑ (𝓜.fr β i)) = 1 then 0 else 1
end v827334
def w950512 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : v827334 γ s Φ B) (k : ℕ), 0 < s → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : Fin s → ℚ) (E : ℤ), J₀ ≤ J → (∀ g, Q * v023688 (c g) ≤ J) → 𝓜.w165908 c →
      (∀ i, Height.logHeight₁ (t i) ≤ k * J) → w294026 c t 𝓜.dl ≠ 0 → (∀ f, ((𝓜.mp f).map (w294026 c t)).Separable) →
      E ≠ 0 → Q * v023688 E ≤ J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (w : Nat.Primes → w682678 L) (β : Nat.Primes → B)
        (τ : L →+* ℂ) (βi : B), Nat.card (L ≃ₐ[ℚ] L) ≤ k → (𝓜.W.map (w294026 c fun i => (t i : L))).Splits →
        (∀ f, ((𝓜.mp f).map (w294026 c fun i => (t i : L))).Splits) → w634623 c (fun i => (t i : L)) ϑ 𝓜.W = 0 →
        (∀ q : Nat.Primes, Over (w q) q ∧ (¬ ((q : ℕ) : ℤ) ∣ E → ∀ i, w581013 (w q) (𝓜.val c t ϑ (𝓜.fr (β q) i)))) →
        J / k ≤ (∑ᶠ q : Nat.Primes, (w628036 (w q) q (𝓜.val c t ϑ (𝓜.w353116 (β q))) - 𝓜.v874003 c t ϑ (w q) (β q)) * Real.log (q : ℕ)) -
          Real.log ‖τ (𝓜.val c t ϑ (𝓜.w353116 βi))‖ →
        v667774 κ m J t

end w439130.w966260.Core
