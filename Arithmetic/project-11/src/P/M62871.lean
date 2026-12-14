import P.M28137
import P.M27402
import P.M30371

section

noncomputable section

namespace w403962.w494645

open w357961 w357961.w560388.w846893 Polynomial

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ)

def w714333 {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (k : ℝ) :
    Submodule K S :=
  (w271546 p (fun _ : η => n) K 1 k).map (ev K _ x).toLinearMap

def w685856 {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (c : ℝ)
    (a : WittVector p S) : Prop :=
  ∀ j < n, a.coeff j ∈ w714333 p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n)

end

def w923000 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S),
    Monotone (w714333 p K n x) ∧ (1 : S) ∈ w714333 p K n x 0 ∧
    (∀ a b y z, y ∈ w714333 p K n x a → z ∈ w714333 p K n x b → y * z ∈ w714333 p K n x (a + b)) ∧
    (∀ l, w685856 p K n x 1 (x l)) ∧ (∀ m : ℤ, w685856 p K n x 0 m) ∧
    (∀ (c : ℕ) a b, w685856 p K n x c a → w685856 p K n x c b →
      w685856 p K n x c (a + b) ∧ w685856 p K n x c (-a)) ∧
    (∀ (c c' : ℕ) a b, w685856 p K n x c a → w685856 p K n x c' b →
      w685856 p K n x (c + c' : ℕ) (a * b)) ∧
    ∀ (η' : Type) (y : η' → WittVector p S) (c : ℕ) (k : ℝ), (∀ l, w685856 p K n x c (y l)) →
      w714333 p K n y k ≤ w714333 p K n x (c * k)

def w688792 : Prop := ∀ G c n : ℕ, ∃ c' : ℕ,
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type) [CommRing S]
      [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S)
      (u : S),
    g.natDegree ≤ G → (∀ k, w685856 p K n x c (g.coeff k)) → g.eval θ = 0 →
    u * ((derivative g).eval θ).coeff 0 = 1 →
    w685856 p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
    w685856 p K n x c (WittVector.teichmuller p u) → w685856 p K n x c' θ

def w823928 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S) (v u : S) (c k : ℕ),
    0 < n → v * u = 1 →
    w685856 p K n x c (WittVector.teichmuller p v) →
    ∀ y ∈ w714333 p K n (fun o : Option η => o.elim (WittVector.teichmuller p u) x) k,
      v ^ (k * p ^ (n - 1)) * y ∈ w714333 p K n x ((c + 1) * k : ℕ)

def w152110 {S : Type} [CommRing S] {N : ℕ} (ε : Fin N → S) (i : Fin N) : S :=
  (derivative (∏ j, (X - C (ε j)))).eval (ε i) * ε i

def w156565 : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [CharP Ω p] [IsAlgClosed Ω]
  (W : (WittVector p Ω)[X]), W.Monic → (W.map WittVector.constantCoeff).Separable →
    ∃ Θ : Fin W.natDegree → WittVector p Ω, W = ∏ i, (X - C (Θ i)) ∧
      Function.Injective fun i => (Θ i).coeff 0

theorem w759709 : w156565 := fun _ _ _ _ _ _ W hW hs =>
  w403962.v608917.w205556 W hW hs

def w895891 : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : w413887 γ (σ ⊕ ν) ζ φ) (p : ℕ)
  [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (w080701.w702044 p)) (f : φ)
  (Q₀ : v129527 (w080701.w702044 p) fun _ : σ => n) (k : ℝ), 0 < n → 𝒜.W = X →
    (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (w080701.w702044 p) Ω] (x : w300491 p (σ ⊕ ν) Ω)
      (β : WittVector p Ω) (Z : w300491 p ζ Ω),
      let c' := fun g => WittVector.map (algebraMap (w080701.w702044 p) Ω) (c g)
      Function.Injective (ev (w080701.w702044 p) (fun _ : σ ⊕ ν => n) x) →
      (w002467 c' x 𝒜.D).coeff 0 ≠ 0 →
      (∀ i, w002467 c' x 𝒜.D * Z i = w678977 c' x 0 (𝒜.z f i)) →
      w002467 c' x 𝒜.D * β = w678977 c' x 0 (𝒜.β f) →
      ∃ y ∈ w714333 p (w080701.w702044 p) n Z k,
        ev (w080701.w702044 p) _ (fun l => x (.inl l)) Q₀ = β.coeff 0 ^ p ^ (n - 1) * y) →
    ∃ R ∈ w271546 p _ (w080701.w702044 p) 1 k, 𝒜.w215566 p n c f Q₀ R

abbrev w594081 (N M : ℕ) (ζ : Type) : Type := Fin N ⊕ Option ζ × Fin (M + 1) ⊕ Unit

structure w608149 {γ σ ν ζ φ : Type} (𝒜 : w413887 γ (σ ⊕ ν) ζ φ) (M : ℕ)
    (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ)
    (ℬ : w413887 γ (σ ⊕ Option ν) (w594081 𝒜.W.natDegree M ζ) φ) : Prop where
  trivial : ℬ.W = X
  values : ∀ (S : Type) [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S), IsUnit (w002467 c x
      ℬ.D) →
    let χ := w002467 c (x ∘ Sum.map id some)
    let ϑ := x (.inr none)
    ∃ u : S, u * (derivative (𝒜.W.map χ)).eval ϑ = 1 ∧ IsUnit (χ 𝒜.D) ∧ ∀ f,
        IsUnit (((𝒜.β f).map χ).eval ϑ) ∧
      let η := (𝒜.W.map χ).eval ϑ * u
      (∀ β, w002467 c x ℬ.D * β = w678977 c x 0 (ℬ.β f) → χ 𝒜.D * β = ((𝒜.β f).map
          χ).eval ϑ) ∧
      ∀ Z : w594081 𝒜.W.natDegree M ζ → S,
          (∀ w, w002467 c x ℬ.D * Z w = w678977 c x 0 (ℬ.z f w)) →
        (∀ j, Z (.inl j) = (-1) ^ (𝒜.W.natDegree - j) *
          (hasseDeriv (𝒜.W.natDegree - j) (𝒜.W.map χ)).eval ϑ * η ^ (𝒜.W.natDegree - j - 1) * u) ∧
        (∀ i j, χ 𝒜.D * Z (.inr (.inl (some i, j))) =
          (hasseDeriv j ((𝒜.z f i).map χ)).eval ϑ * (-η) ^ (j : ℕ)) ∧
        (∀ j, ((𝒜.β f).map χ).eval ϑ * Z (.inr (.inl (none, j))) =
          (hasseDeriv j ((𝒜.β f).map χ)).eval ϑ * (-η) ^ (j : ℕ)) ∧
        MvPolynomial.aeval (fun j => Z (.inl j)) τ * Z (.inr (.inr ())) = 1
  ne_zero : ∀ (F : Type) [Field F] (c : γ → F) (x : σ ⊕ Option ν → F),
    let χ := w002467 c (x ∘ Sum.map id some)
    let ϑ := x (.inr none)
    χ 𝒜.D ≠ 0 → (𝒜.W.map χ).eval ϑ = 0 → (derivative (𝒜.W.map χ)).eval ϑ ≠ 0 →
      (∀ f, ((𝒜.β f).map χ).eval ϑ ≠ 0) →
      MvPolynomial.aeval (fun j : Fin 𝒜.W.natDegree =>
          if (j : ℕ) + 1 = 𝒜.W.natDegree then (-1 : F) else 0) τ ≠ 0 →
      w002467 c x ℬ.D ≠ 0

def w754724 {N : ℕ} (E : ℕ) (τ : MvPolynomial (Fin N) ℤ) : Prop :=
  ∀ (S : Type) [CommRing S] (ε : Fin N → S),
    MvPolynomial.aeval (fun j : Fin N => (∏ i, (X - C (ε i))).coeff j) τ = ∑ i, w152110 ε i ^ E

def w022963 {γ σ ν ζ φ : Type} (𝒜 : w413887 γ (σ ⊕ ν) ζ φ) (p : ℕ) [Fact p.Prime] (n k :
    ℕ)
    (c : γ → WittVector p (w080701.w702044 p)) (f : φ)
    (Q₀ : v129527 (w080701.w702044 p) fun _ : σ => n) : Prop :=
  ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (w080701.w702044 p) S] (x : w300491 p (σ ⊕ ν) S),
    let c' := fun g => WittVector.map (algebraMap (w080701.w702044 p) S) (c g)
    (w002467 c' x 𝒜.D).coeff 0 ≠ 0 → ∃ R ∈ w271546 p (fun _ : ζ => n) (w080701.w702044 p) 1 k,
      ∀ (Θ β : WittVector p S) (Z : w300491 p ζ S), w678977 c' x Θ 𝒜.W = 0 →
        (∀ i, w002467 c' x 𝒜.D * Z i = w678977 c' x Θ (𝒜.z f i)) →
        w002467 c' x 𝒜.D * β = w678977 c' x Θ (𝒜.β f) →
        ev (w080701.w702044 p) _ (fun l => x (.inl l)) Q₀ = β.coeff 0 ^ p ^ (n - 1) * ev
            (w080701.w702044 p) _ Z R

end w403962.w494645
