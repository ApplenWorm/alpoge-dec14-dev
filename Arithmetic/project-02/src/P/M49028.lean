import P.M92201

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w735106.v105787
open w357961 w357961.w560388.w846893 MvPolynomial

def w704695 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν ν' κ κ' φ : Type) (n k k' s : ℕ)
    (ψ : v129527 K (fun _ : ν => n) →ₐ[K] v129527 K (fun _ : ν' => n)) (r : w300491 p κ (v129527 K fun _ : ν => n))
    (r' : w300491 p κ' (v129527 K fun _ : ν' => n)) (τ : ν → ℝ) (τ' : ν' → ℝ) (γ γ' : ℕ → ℝ)
    (U : ℕ → φ → v129527 K fun _ : ν => n) (U' : ℕ → φ → v129527 K fun _ : ν' => n),
    (w271546 p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤ w271546 p (fun _ : ν' => n) K 1 k' →
    (∀ j < s, (w271546 p (fun _ : ν => n) K 1 k ⊓ w271546 p (fun _ : ν => n) K τ (γ j)).map ψ.toLinearMap ≤
      w271546 p (fun _ : ν' => n) K 1 k' ⊓ w271546 p (fun _ : ν' => n) K τ' (γ' j)) →
    (w783971 p K n k r).map ψ.toLinearMap ≤ w783971 p K n k' r' →
    (∀ j < s, ∀ f, Submodule.span K {ψ (U j f)} * (w271546 p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤
      (Submodule.span K {U' j f} ⊔ w783971 p K n k' r') * w271546 p (fun _ : ν' => n) K 1 k') →
    (null p K n k r τ γ U s).map ψ.toLinearMap ≤ null p K n k' r' τ' γ' U' s

def w181620 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' : Type) (n : ℕ) (f : ι → ι') (ω : ι → ℝ) (ω' : ι' → ℝ)
    (c γ : ℝ), 0 ≤ c → (∀ l, ω' (f l) = c * ω l) →
    (w271546 p (fun _ : ι => n) K ω γ).map (w385978 K n f).toLinearMap ≤ w271546 p (fun _ : ι' => n) K ω' (c * γ) ∧
    (w360719 p (fun _ : ι => n) K ω γ).map (w385978 K n f).toLinearMap ≤ w360719 p (fun _ : ι' => n) K ω' (c * γ)

def w838964 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (S : Type) [CommRing S] [Algebra K S] (ι ι' : Type) (n : ℕ)
    (f : ι → ι') (z : w300491 p ι' S) (G : v129527 K fun _ : ι => n),
    ev K (fun _ : ι' => n) z (w385978 K n f G) = ev K (fun _ : ι => n) (fun l => z (f l)) G

def w272497 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' : Type) (n : ℕ) (f : ι → ι') (l : ι),
    w385978 K n f (w199037 p (fun _ : ι => n) K (X l)) = w199037 p (fun _ : ι' => n) K (X (f l))

def w384853 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι ι' : Type) (n : ℕ) (f : ι → ι') (P : MvPolynomial ι (v608917 p)),
    eval₂ (WittVector.map C) (w317477 p (fun _ : ι' => n) (w080701.w702044 p)) (rename f P) =
      WittVector.map (w385978 (w080701.w702044 p) n f).toRingHom
        (eval₂ (WittVector.map C) (w317477 p (fun _ : ι => n) (w080701.w702044 p)) P)

def w848554 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' κ κ' : Type) (n k k' : ℕ) (f : ι → ι') (e : κ → κ')
    (r : w300491 p κ (v129527 K fun _ : ι => n)) (r' : w300491 p κ' (v129527 K fun _ : ι' => n)), k ≤ k' →
    (∀ i, r' (e i) = WittVector.map (w385978 K n f).toRingHom (r i)) →
    (w783971 p K n k r).map (w385978 K n f).toLinearMap ≤ w783971 p K n k' r'

def w491026 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ν κ : Type) (n k k' g : ℕ) (r : w300491 p κ (v129527 (w080701.w702044 p) fun _ : ν => n)) (i : κ)
    (m : v608917 p) (a b c : ν), 0 < n → IsUnit m → g ≤ k → 3 * k ≤ k' →
    r i = eval₂ (WittVector.map C) (w317477 p (fun _ : ν => n) (w080701.w702044 p)) (C m * X a - X b * X c) →
    Submodule.span (w080701.w702044 p) {w199037 p (fun _ : ν => n) (w080701.w702044 p) (X a) ^ g} *
        w271546 p (fun _ : ν => n) (w080701.w702044 p) 1 k ≤
      (Submodule.span (w080701.w702044 p) {w199037 p (fun _ : ν => n) (w080701.w702044 p) (X b) ^ g} ⊔
        w783971 p (w080701.w702044 p) n k' r) * w271546 p (fun _ : ν => n) (w080701.w702044 p) 1 k'

def w444034 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι κ : Type) (n s k k' : ℕ) (z : ι → v608917 p) (ρ : κ → MvPolynomial ι (v608917 p))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (U V m : Fin s → v608917 p),
    0 < n → 3 * k ≤ k' → (∀ j, IsUnit (m j)) → (∀ j < s, g j ≤ k) →
    w546075 p n s k' (w751433 z U V) (w170455 ρ u m) (w903972 u s) g (w418742 τ) (fun j => γ j / 2) →
    w546075 p n s k z ρ u g τ γ

end w439130.w906888.w735106.v105787
