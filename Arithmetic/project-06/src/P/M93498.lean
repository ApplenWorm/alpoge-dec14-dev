module
public import P.M09399

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130
open w357961 w357961.w560388.w846893 MvPolynomial NumberField

def w921185 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (ι : Type) (d n : ℕ) (c : Fin d → Fin d → WittVector p K) :
    v129527 K (fun _ : ι × Fin d => n) →ₐ[K] v129527 K (fun _ : ι × Fin d => n) :=
  ev K (fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d,
    WittVector.map (C : K →+* v129527 K (fun _ : ι × Fin d => n)) (c q.2 a) * w317477 p (fun _ : ι × Fin d => n) K (q.1, a))

def w185250 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (d n : ℕ) (c : Fin d → Fin d → WittVector p K)
    (ω : ι → ℝ) (a : v174850 (fun _ : ι × Fin d => n)),
    w921185 p K ι d n c (monomial a 1) ∈ w548977 p (fun _ : ι × Fin d => n) K (fun q => ω q.1) (v957260 p (fun q => ω q.1) a)

def w430231 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (d n : ℕ) (c : Fin d → Fin d → WittVector p K)
    (S : Type) [CommRing S] [Algebra K S] (z : w300491 p (ι × Fin d) S),
    (ev K (fun _ : ι × Fin d => n) z).comp (w921185 p K ι d n c) =
      ev K (fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d, WittVector.map (algebraMap K S) (c q.2 a) * z (q.1, a))

def w926291 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) (q : ι × Fin d),
    w921185 p K ι d n c (w199037 p (fun _ : ι × Fin d => n) K (X q)) =
      w199037 p (fun _ : ι × Fin d => n) K (∑ a : Fin d, C (((c q.2 a).coeff 0) ^ p ^ (n - 1)) * X (q.1, a))

def w318627 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν κ κ' φ : Type) (n k k' s : ℕ)
    (ψ : v129527 K (fun _ : ν => n) →ₐ[K] v129527 K (fun _ : ν => n)) (r : w300491 p κ (v129527 K fun _ : ν => n))
    (r' : w300491 p κ' (v129527 K fun _ : ν => n)) (τ τ' : ν → ℝ) (γ γ' : ℕ → ℝ) (U U' : ℕ → φ → v129527 K fun _ : ν => n),
    (w271546 p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤ w271546 p (fun _ : ν => n) K 1 k' →
    (∀ j < s, (w271546 p (fun _ : ν => n) K 1 k ⊓ w271546 p (fun _ : ν => n) K τ (γ j)).map ψ.toLinearMap ≤
      w271546 p (fun _ : ν => n) K 1 k' ⊓ w271546 p (fun _ : ν => n) K τ' (γ' j)) →
    (w783971 p K n k r).map ψ.toLinearMap ≤ w783971 p K n k' r' →
    (∀ j < s, ∀ f, ψ (U j f) ∈ Submodule.span K {U' j f}) →
    (null p K n k r τ γ U s).map ψ.toLinearMap ≤ null p K n k' r' τ' γ' U' s

def w066906 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν : Type) (n k : ℕ) (τ : ν → ℝ) (δ γ : ℝ), 0 ≤ δ →
    w271546 p (fun _ : ν => n) K 1 k ⊓ w271546 p (fun _ : ν => n) K τ γ ≤
      w271546 p (fun _ : ν => n) K (fun l => τ l + δ) (γ + δ * k)

def w478317 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν κ : Type) (d n k : ℕ)
    (ψ : v129527 K (fun _ : ν => n) →ₐ[K] v129527 K (fun _ : ν => n)) (e : Fin d → Fin d → WittVector p K)
    (r r' : w300491 p (κ × Fin d) (v129527 K fun _ : ν => n)),
    (∀ i q, ∀ j < n, (WittVector.map ψ.toRingHom (r (i, q))).coeff j =
      (∑ b : Fin d, WittVector.map (C : K →+* v129527 K (fun _ : ν => n)) (e q b) * r' (i, b)).coeff j) →
    (w783971 p K n k r).map ψ.toLinearMap ≤ w783971 p K n k r'

def w083777 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (ι κ : Type) (n k : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ)
    (co : 𝓞 F →+ (Fin d → ℤ)) (ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ) (ρ : κ → MvPolynomial ι (𝓞 F))
    (p : ℕ) [Fact p.Prime] (σ : Fin d → (𝓞 F →+* WittVector p (w080701.w702044 p))),
    w942775 F d θ f Δ co → ¬ (p : ℤ) ∣ Δ → (∀ i, (ρ i).totalDegree ≤ k) →
    (∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
        aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (w475112 (Δ : 𝓞 F) (k + 1) (ρ i))) →
    ∀ i q, ∀ j < n,
      (WittVector.map (w921185 p (w080701.w702044 p) ι d n
          (fun q a => Ring.inverse (Δ : WittVector p (w080701.w702044 p)) * σ q (θ ^ (a : ℕ)))).toRingHom
        (eval₂ ((WittVector.map C).comp (σ q))
          (fun l => w317477 p (fun _ : ι × Fin d => n) (w080701.w702044 p) (l, q)) (ρ i))).coeff j =
      (∑ b : Fin d, WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) (fun _ : ι × Fin d => n))
          (Ring.inverse (Δ : WittVector p (w080701.w702044 p)) ^ (k + 1) * σ q (θ ^ (b : ℕ))) *
        aeval (w317477 p (fun _ : ι × Fin d => n) (w080701.w702044 p)) (ρ' (i, b))).coeff j

def w918721 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ))
    (Nf : MvPolynomial (Fin d) ℤ) (p : ℕ) [Fact p.Prime] (σ : Fin d → (𝓞 F →+* WittVector p (w080701.w702044 p))),
    w942775 F d θ f Δ co → (∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ))) →
    (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (w080701.w702044 p))) →
    ∏ i : Fin d, ∑ a : Fin d, C (σ i (θ ^ (a : ℕ))) * X a = map (Int.castRingHom _) Nf

def w287446 : Prop :=
  w185250 → w430231 → w926291 → w318627 → w066906 → w478317 → w083777 → w918721 → w101390

def w641066 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (f : Polynomial ℤ) (a : w080701.w702044 p), f.Monic → Polynomial.aeval a f = 0 →
    Polynomial.aeval a (Polynomial.derivative f) ≠ 0 →
    ∃ α : WittVector p (w080701.w702044 p), Polynomial.aeval α f = 0 ∧ α.coeff 0 = a

def w866732 : Prop := w641066 → w039734

end w439130
