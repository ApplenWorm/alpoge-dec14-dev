import P.M08416

open scoped BigOperators
noncomputable section
namespace w439130.Flat
open w357961 w357961.w560388.w846893 MvPolynomial NumberField v896959 w439130.w906888 Module
open w357961.w080701 (w702044)

def v748001.w744949 {F : Type} [Field F] [NumberField F] {n k : ℕ} {ι κ Φ Ψ : Type} (c : v748001 F n k ι κ Φ Ψ)
    (x : Fin 2 → ι) : Prop := (∀ i, c.w (x i) = 1) ∧ 8 * w399445 n F ≤ c.θ ∧
  (∀ v : InfinitePlace F, Real.exp (c.θ - 5) ≤ max (v (c.z (x 0))) (v (c.z (x 1)))) ∧
  4 * Real.log (Ideal.absNorm (Ideal.span {c.z (x 0), c.z (x 1)})) ≤ finrank ℚ F * c.θ
def w953520 (E n a : ℕ) (C : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype ι] [Fintype κ] [Fintype Φ] [Fintype Ψ] (k : ℕ)
    (c : v748001 F n k ι κ Φ Ψ) (x : Fin 2 → ι), Fintype.card ι ≤ a → Fintype.card κ ≤ a →
    Fintype.card Φ * (Fintype.card Ψ + 1) ≤ a → a ≤ k → c.w744949 x →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ∃ (h : MvPolynomial (Fin 2) (w702044 p)) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ k ∧
      w199037 p (fun _ : ι => n) (w702044 p) (rename x h) ∈ Submodule.span (w702044 p) {P | c.w779492 p P} * w271546 p _ (w702044 p) 1 k) →
    c.θ < C k * (1 + Real.log (finrank ℚ F)) ^ E
def w182017 : Prop := ∀ (E n a : ℕ) (B : ℕ → ℕ), 0 < E → 0 < n → 3 ≤ a → w806389 E n (7 * a) B →
  w953520 E n a (w965443 B)

def w423241 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b Δ : 𝓞 F) (θ : ℝ), Δ ≠ 0 → w168457 a ≤ θ → w168457 b ≤ θ →
  32 * (w168457 Δ + Real.log (3 * w640820 F)) ≤ θ → 320 ≤ θ → (∀ v : InfinitePlace F, Real.exp (θ - 5) ≤ max (v a) (v b)) →
  4 * Real.log (Ideal.absNorm (Ideal.span {a, b})) ≤ finrank ℚ F * θ → ∃ (j : ℕ) (M : 𝓞 F), j ≤ 4 * finrank ℚ F ∧ M ≠ 0 ∧
    Δ ∣ M ∧ 3 * w168457 M ≤ θ ∧ (∀ v : InfinitePlace F, Real.exp (θ - 9) ≤ finrank ℚ F * v ((a + j * b : 𝓞 F) : F)) ∧
    ∀ N : ℕ, Real.exp (3 * θ) ≤ N → ∃ s t : 𝓞 F, Δ ∣ s ∧ Δ ∣ t ∧ N * M = s * (a + j * b) + t * b ∧
      w168457 s ≤ Real.log N - θ / 2 ∧ w168457 t ≤ Real.log N - θ / 2
def w865493 : Prop := ∀ (p : ℕ) [Fact p.Prime] (n k : ℕ) (ι ι' κ κ' : Type) (f : ι → ι') (g : κ → κ')
  (ρ : κ → MvPolynomial ι ℤ) (ρ' : κ' → MvPolynomial ι' ℤ) (u : ι) (u' : ℕ → ι') (e : ℕ → ℕ) (τ' : ι' → ℝ) (γ : ℕ → ℝ),
  (∀ i, ρ' (g i) = rename f (ρ i)) → u' 0 = f u → e 0 = 1 →
  let φ := ev (w702044 p) (fun _ : ι => n) fun l => w317477 p (fun _ : ι' => n) (w702044 p) (f l)
  (∀ P ∈ w712334 p n k ρ, φ P ∈ w712334 p n k ρ') ∧ (∀ x, φ (w899055 p n x) = w899055 p n (rename f x)) ∧
  (∀ (D : ℝ), ∀ P ∈ w271546 p (fun _ : ι => n) (w702044 p) 1 D, φ P ∈ w271546 p (fun _ : ι' => n) (w702044 p) 1 D) ∧
  ∀ P ∈ w793878 p n k (fun i => map (Int.castRingHom (v608917 p)) (ρ i)) (fun _ => u) (fun _ => 1) (τ' ∘ f) (fun _ => γ 0) 1,
    φ P ∈ w793878 p n k (fun i => map (Int.castRingHom (v608917 p)) (ρ' i)) u' e τ' γ 1
def w720693 : Prop := ∀ (p : ℕ) [Fact p.Prime] (n k k₁ k' G j δ : ℕ) (ι κ : Type) (x : Fin 6 → ι) (i₀ i₁ : κ)
  (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → ι) (e : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (Ω : MvPolynomial ι ℤ) (W : ℝ)
  (h : MvPolynomial (Fin 2) (w702044 p)), 0 < n → h ≠ 0 → h.IsHomogeneous δ → δ ≤ k → k₁ + 3 * (G + 2 * k + 1) ≤ k' →
  ρ i₀ = X (x 2) - X (x 0) - (j : MvPolynomial ι ℤ) * X (x 1) → ρ i₁ = X (x 5) - X (x 3) * X (x 2) - X (x 4) * X (x 1) → u 1 = x 2 → e 1 = G →
  w899055 p n Ω ∈ w271546 p _ (w702044 p) 1 k₁ ⊓ w271546 p _ (w702044 p) τ W → W + k * τ (x 2) + (G + k) * τ (x 5) ≤ γ 1 →
  w899055 p n Ω * w199037 p (fun _ : ι => n) (w702044 p) (rename ![x 0, x 1] h) ∈
    (w783971 p (w702044 p) n k' (fun i => symbol p n (ρ i)) ⊔
      w793878 p n k' (fun i => map (Int.castRingHom (v608917 p)) (ρ i)) u e τ γ 1) * w271546 p _ (w702044 p) 1 k₁ →
  w899055 p n (Ω * X (x 2) ^ k * X (x 5) ^ (G + k)) ∈ w793878 p n k' (fun i => map (Int.castRingHom (v608917 p)) (ρ i)) u e τ γ 2

abbrev w205062 (ι Φ Ψ : Type) : Type := Ext ι Φ Ψ ⊕ Fin 5 ⊕ Φ
open Classical in
def w174354 {ι κ Φ Ψ : Type} [Fintype Φ] (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ)
    (μ : Φ → Ψ → MvPolynomial ι ℤ) (use : Φ → Finset Ψ) (x : Fin 2 → ι) (j : ℕ) :
    (κ ⊕ Unit ⊕ Φ × Ψ × Bool) ⊕ Bool ⊕ Φ × Ψ → MvPolynomial (w205062 ι Φ Ψ) ℤ
  | .inl i => rename .inl (w782342 ρ Λ μ use i)
  | .inr (.inl false) => X (.inr (.inl 0)) - X (.inl (.inl (x 0))) - (j : MvPolynomial _ ℤ) * X (.inl (.inl (x 1)))
  | .inr (.inl true) => X (.inr (.inl 3)) - X (.inr (.inl 1)) * X (.inr (.inl 0)) - X (.inr (.inl 2)) * X (.inl (.inl (x 1)))
  | .inr (.inr (f, ψ)) => if ψ ∈ use f then X (.inr (.inl 4)) * X (.inl (.inr (.inr (.inr (f, ψ, false))))) -
      X (.inr (.inr f)) * rename (.inl ∘ .inl) (μ f ψ) else 0
def omega {ι Φ Ψ : Type} [Fintype Φ] (Λ : Φ → MvPolynomial ι ℤ) : MvPolynomial (w205062 ι Φ Ψ) ℤ :=
  X (.inl (.inr (.inl 1))) * ∑ f, X (.inr (.inr f)) * rename (.inl ∘ .inl) (Λ f)

def w827106 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype Φ] (p : ℕ) [Fact p.Prime]
  (n k k' G W j : ℕ) (c : v748001 F n k ι κ Φ Ψ) (x : Fin 2 → ι) (u : ℕ → w205062 ι Φ Ψ) (e : ℕ → ℕ) (τ : w205062 ι Φ Ψ → ℝ)
  (γ : ℕ → ℝ) (t : ℝ) (h : MvPolynomial (Fin 2) (w702044 p)), 0 < n → k + 3 ≤ k' → 0 ≤ t → u 0 = .inl (.inr (.inl 0)) → e 0 = 1 →
  γ 0 = (G + 1) * t → (∀ l, τ (.inl (.inl l)) = c.w l * t) → τ (.inl (.inr (.inl 1))) = t →
  (∀ f ψ, τ (.inl (.inr (.inr (.inr (f, ψ, false))))) ≤ ((G : ℝ) - c.E - c.lam f + c.mu f ψ) * t) →
  (∀ f, τ (.inr (.inr f)) ≤ ((W : ℝ) - c.lam f) * t) →
  w199037 p (fun _ : ι => n) (w702044 p) (rename x h) ∈ Submodule.span (w702044 p) {P | c.w779492 p P} * w271546 p _ (w702044 p) 1 k →
  w899055 p n (omega c.Λ) ∈ w271546 p _ (w702044 p) 1 (2 * k + 2 : ℕ) ⊓ w271546 p _ (w702044 p) τ ((W + 1) * t) ∧
    w899055 p n (omega c.Λ) * w199037 p (fun _ : w205062 ι Φ Ψ => n) (w702044 p) (rename ![.inl (.inl (x 0)), .inl (.inl (x 1))] h) ∈
      (w783971 p (w702044 p) n k' (fun i => symbol p n (w174354 c.ρ c.Λ c.μ c.use x j i)) ⊔ w793878 p n k'
        (fun i => map (Int.castRingHom (v608917 p)) (w174354 c.ρ c.Λ c.μ c.use x j i)) u e τ γ 1) *
        w271546 p _ (w702044 p) 1 (2 * k + 2 : ℕ)

def w664176 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype Φ] (n k : ℕ)
  (c : v748001 F n k ι κ Φ Ψ) (H : v778584 c) (x : Fin 2 → ι), 0 < n → 3 ≤ k → Fintype.card Φ ≤ k → c.w744949 x →
  ∃ (j : ℕ) (a M β : 𝓞 F), j ≤ 4 * finrank ℚ F ∧ a ≠ 0 ∧ M ≠ 0 ∧ β ≠ 0 ∧ 15 * c.θ ≤ 16 * w370835 a ∧ w168457 a ≤ 2 * c.θ ∧
    w168457 M ≤ c.θ ∧ w168457 β ≤ 13 * k ^ 4 * c.θ ∧ ∀ q i : ℕ, 2 ≤ q → i * Real.log q ≤ c.θ → c.θ ≤ (i + 1) * Real.log q → 0 < i →
    ∃ (Y : w205062 ι Φ Ψ → 𝓞 F) (e : w205062 ι Φ Ψ → ℕ), (∀ l, Y (.inl (.inl l)) = c.z l ∧ e (.inl (.inl l)) = c.w l * i) ∧
      Y (.inl (.inr (.inl 0))) = H.U ∧ (Y (.inl (.inr (.inl 1))) = H.M ∧ e (.inl (.inr (.inl 1))) = i) ∧
      (∀ f ψ, e (.inl (.inr (.inr (.inr (f, ψ, false))))) = (10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)) * i) ∧
      (Y (.inr (.inl 0)) = a ∧ e (.inr (.inl 0)) = i) ∧ (Y (.inr (.inl 3)) = M ∧ e (.inr (.inl 3)) = i / 2) ∧
      (∀ f, Y (.inr (.inr f)) = β * H.y f ∧ e (.inr (.inr f)) = (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i) ∧
      (∀ l, w780992 n (Y l) ∧ e l * Real.log q ≤ 200 * k ^ 4 * c.θ ∧
        w168457 (Y l) - e l * Real.log q ≤ 20 * k ^ 4 * Real.log q + 2 * (1 + Real.log (finrank ℚ F))) ∧
      ∀ r, aeval (fun l => (Y l : F) / (q : F) ^ e l) (w174354 c.ρ c.Λ c.μ c.use x j r) = 0

def w214927 : Prop := w865493 → w827106
def w892214 : Prop := w343613 → w977722 → w270437 → w423241 → w664176
def w079904 : Prop := w890842 → w407550 → w423241
def w534106 : Prop := w370934 → w098176 → w664176 → w827106 → w720693 → w182017

end w439130.Flat
