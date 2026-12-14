import P.M57049
set_option autoImplicit false
noncomputable section
namespace w581521.w240050
open Matrix Complex Filter Topology
open w810138 (w478944)
open w964983 (v930430)

def w755344 : Prop := ∀ (N : ℕ) (ι : Type) (𝓕 : Filter ι) (S : Set (Fin N → ℂ)) (F : ι → (Fin N → ℂ) → ℂ) f (C : ℝ), IsOpen S →
  IsPreconnected S → AnalyticOnNhd ℂ f S → (∀ᶠ i in 𝓕, AnalyticOnNhd ℂ (F i) S ∧ ∀ v ∈ S, ‖F i v‖ ≤ C) →
  ∀ p ∈ S, ∀ O ∈ 𝓝 p, TendstoUniformlyOn F f 𝓕 O → TendstoLocallyUniformlyOn F f 𝓕 S
def w775528 {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (𝓕 : Filter ι) (O : Set E)
    (Φ' : ι → E → F) (Φ : E → F) : Prop := AnalyticOnNhd ℂ Φ O ∧ (∀ᶠ i in 𝓕, AnalyticOnNhd ℂ (Φ' i) O) ∧ TendstoUniformlyOn Φ' Φ 𝓕 O
def w368129 : Prop := ∀ (E ι : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (n : ℕ) (𝓕 : Filter ι) (a : E),
  ∀ O ∈ 𝓝 a, ∀ (Φ : E → Fin n → ℂ) Φ', Module.finrank ℂ E = n → Function.Injective (fderiv ℂ Φ a) → w775528 𝓕 O Φ' Φ →
  (∃ O' ∈ 𝓝 a, ∀ᶠ i in 𝓕, Set.InjOn (Φ' i) O') ∧ ∀ w062325, w775528 𝓕 O w062325 Φ → ∃ x : ι → E, Tendsto x 𝓕 (𝓝 a) ∧
    (∀ᶠ i in 𝓕, Φ' i (x i) = w062325 i a) ∧ ∀ (r : E → ℂ) r' r'' (P : MvPolynomial (Option (Fin n)) ℂ) (P' : ι → MvPolynomial (Option (Fin n)) ℂ),
      w775528 𝓕 O r' r → w775528 𝓕 O r'' r → (∀ i, (P' i).support ⊆ P.support) → (∀ m, Tendsto (fun i => (P' i).coeff m) 𝓕 (𝓝 (P.coeff m))) →
      (∀ᶠ i in 𝓕, ∀ p ∈ O, MvPolynomial.eval (fun b => b.elim (r' i p) (Φ' i p)) (P' i) = 0 ∧
        MvPolynomial.eval (fun b => b.elim (r'' i p) (w062325 i p)) (P' i) = 0) →
      (∃ᶠ p in 𝓝 a, MvPolynomial.eval (fun b => b.elim (r p) (Φ p)) (MvPolynomial.pderiv none P) ≠ 0) → ∀ᶠ i in 𝓕, r' i (x i) = r'' i a
def w997514 : Prop := ∀ f : Polynomial ℚ, f ≠ 0 → ∃ (d : ℕ) (P : ℕ → Polynomial ℚ), 0 < d ∧ ∀ a ∈ f.rootSet ℂ,
  Tendsto (fun n : ℕ => (n : ℂ) * (Polynomial.aeval a (P n) - 1)) atTop (𝓝 (d * a)) ∧ ∀ᶠ n in atTop, ∀ b ∈ f.rootSet ℂ,
    a + b ∈ f.rootSet ℂ → Polynomial.aeval (a + b) (P n) = Polynomial.aeval a (P n) * Polynomial.aeval b (P n)
def w159209 : Prop := ∀ D : w063846, (∀ y, D.w296332 y → (∀ i, IsAlgebraic ℚ (y i)) ∧ (∀ x ∈ D.v804134 y, ∀ O ∈ 𝓝 (1 : w427199 D.n ℝ), ∃ α, w901829 D α y x ∧ w343542 α ∈ O) ∧
    ∀ t : ℝ, NormedSpace.exp (ad D.L ℝ (t • y)) ∈ closure (w343542 '' {α | ∃ x ∈ D.v804134 y, v297605 D α y x})) ∧
  (∀ g, w872068 D g → w872068 D g⁻¹ ∧ w964983.w379299 D (w343542 g) ∧ (∀ g', w872068 D g' → w872068 D (g * g')) ∧
    ∀ α y x, w901829 D α y x → w901829 D (g * α * g⁻¹) (w343542 g *ᵥ y) (g *ᵥ x)) ∧ (∀ γ ∈ D.w499190 3, w872068 D (w430843 γ)) ∧
  (∀ c ∈ D.X, ∀ Z ∈ D.pp c, NormedSpace.exp (ad D.L ℝ Z) ∈ closure (w343542 '' {g | w872068 D g})) ∧ ∀ U, D.v970510 U D.y₀ → D.v460018 U D.y₀ = D.X →
    ∀ c ∈ D.X, D.v804134 c ≤ U ∧ ∀ S ∈ 𝓝[D.X] c, ∀ V, D.Sub V → (∀ y ∈ S, D.w296332 y → D.v804134 y ≤ V) → U ≤ V
def w684183 : Prop := ∀ (F K ι Λ : Type) [Field F] [CommRing K] [Algebra F K] (n : ℕ) (a : ι → w427199 n F) (a' : ι → w427199 n K)
  (l : Λ → w427199 n F) (l' : Λ → w427199 n K), let B := Submodule.span F (Set.range a)
  let w934579 := Submodule.span K (Set.range fun i => (a i).map (algebraMap F K))
  (∀ i j, a i * a j ∈ B) → (∀ b ∈ B, (∀ m, (l m * b).trace = 0) → b = 0) → (∀ i, a' i ∈ w934579) →
  (∀ m i j, (l' m * a' i).trace = algebraMap F K (l m * a i).trace ∧
    (l' m * (a' i * a' j)).trace = algebraMap F K (l m * (a i * a j)).trace) → ∃ ψ : w427199 n K ≃ₗ[K] w427199 n K,
    (∀ i, ψ ((a i).map (algebraMap F K)) = a' i) ∧ ∀ b ∈ w934579, ∀ b' ∈ w934579, ψ (b * b') = ψ b * ψ b'
def w523965 : Prop := ∀ (D : w063846) U (F K : Type) [Field F] [CommRing K] [Algebra ℚ F] [Algebra F K] [Algebra ℚ K] (π : w427199 D.n F),
  D.v970510 U D.y₀ → D.v460018 U D.y₀ = D.X → π * π = π → (∀ x, π * ad D.L F x = ad D.L F (π *ᵥ x) ∧ ad D.L F x * π = ad D.L F (π *ᵥ x) ∧
    π *ᵥ x ∈ Submodule.span F ((algebraMap ℚ F ∘ ·) '' (U : Set (w295602 D.n ℚ)))) →
  ∀ c ∈ D.X, ∀ S ∈ 𝓝[D.X] c, ∀ O ∈ 𝓝 (1 : w427199 D.n ℝ), let p := π.map (algebraMap F K)
  let 𝒜 := {α | (∃ y ∈ S, ∃ x, w901829 D α y x) ∧ w343542 α ∈ O}
  let B := Algebra.adjoin F (Set.range fun x => ad D.L F (π *ᵥ x))
  (∀ z, N.v298013 D z → (∀ α ∈ 𝒜, z * (p * α.map (algebraMap ℚ K)) = p * α.map (algebraMap ℚ K) * z) → z * p = p * z → z * p = p) ∧
  ∀ (ℰ : Set (w427199 D.n F)) (δ : w427199 D.n ℚ) (δ' : w427199 D.n K) (ρ : w427199 D.n ℚ → w427199 D.n K), IsUnit δ →
    δ ∈ Algebra.adjoin ℚ (ad D.L ℚ '' U) → (∀ b ∈ B, (∀ ε ∈ ℰ, ∀ b' ∈ B, (ε * π * b' * b).trace = 0) → π * b = 0) →
    (∀ α ∈ 𝒜, ∀ y ∈ S, ∀ x, w901829 D α y x → ∃ x', ∀ P : Polynomial ℚ, (α = Polynomial.aeval (ad D.L ℚ x) P →
      ρ α = p * Polynomial.aeval (ad D.L K x') P) ∧ (ad D.L ℚ x = Polynomial.aeval α P → p * ad D.L K x' = p * Polynomial.aeval (ρ α) P)) →
    (∀ ε ∈ ℰ, ∀ w : List (w427199 D.n ℚ), (∀ α ∈ w, α ∈ 𝒜) → w.length ≤ 3 * D.n ^ 2 → (ε.map (algebraMap F K) * δ' * p * (w.map ρ).prod).trace =
      algebraMap F K (ε * π * (δ * w.prod).map (algebraMap ℚ F)).trace) →
    ∃ u, N.v298013 D u ∧ u * p = p * u ∧ u * (1 - p) = 1 - p ∧ ∀ α ∈ 𝒜, ρ α * u = u * p * α.map (algebraMap ℚ K)
def w229028 : Prop := ∀ (D : w063846) e (ι : Type) (𝓕 : Filter ι) (h : w295602 D.n ℝ → ι → w427199 D.n ℂ) c, w705121 D e → D.w296332 c → ∀ U ∈ 𝓝[D.X] c, U ⊆ D.X →
  (∀ q ∈ U, Tendsto (h q) 𝓕 (𝓝 1) ∧ ∀ᶠ i in 𝓕, N.v298013 D (h q i) ∧ h q i * e.map ofReal = e.map ofReal * h q i) →
  (∀ g, w872068 D g → ∀ q ∈ U, w343542 g *ᵥ q ∈ U → w343542 g *ᵥ c ∈ U → ∀ᶠ i in 𝓕,
    h (w343542 g *ᵥ q) i * v083616 D g * (h q i)⁻¹ * e.map ofReal = h (w343542 g *ᵥ c) i * v083616 D g * (h c i)⁻¹ * e.map ofReal) →
  ∃ u : ι → w427199 D.n ℂ, Tendsto u 𝓕 (𝓝 1) ∧ (∀ᶠ i in 𝓕, N.v298013 D (u i) ∧ u i * e.map ofReal = e.map ofReal * u i) ∧ ∀ g, w872068 D g →
    U ∈ 𝓝[D.X] (w343542 g *ᵥ c) → ∀ᶠ i in 𝓕, h (w343542 g *ᵥ c) i * v083616 D g * (h c i)⁻¹ * u i * e.map ofReal = u i * v083616 D g * e.map ofReal
section
variable {D : w063846} (K : w151962 D) (k : ℕ) {r : ℕ} (θ : w295602 D.n ℝ → Fin r → ℂ)
structure w418446 (p : w295602 D.n ℝ) (U : Set (w295602 D.n ℝ)) (S : (ℂ ≃+* ℂ) → ℕ → w585939 D → w585939 D) (d : w295602 D.n ℝ → (ℂ ≃+* ℂ) → w773707 D) : Prop where
  w086941 : ∀ q ∈ U, (∀ᶠ σ in w962180, (d q σ).σ = σ ∧ (d q σ).y = q ∧ K.lam (d q σ) ^ k = K.lam (d p σ) ^ k) ∧
    Tendsto (fun σ => (d q σ).y') w962180 (𝓝 q) ∧ Tendsto (fun σ => (d q σ).h) w962180 (𝓝 1) ∧
    (∀ w f, k ∣ w → w879198 D w f → ∀ᶠ σ in w962180, K.J (d q σ) w f (S σ w f)) ∧
    ∃ O ∈ 𝓝[D.X] q, ∀ᶠ σ in w962180, ∀ x ∈ O, ∀ x' ∈ O, w478944 (fun i => S σ k (θ · i) x) (fun i => S σ k (θ · i) x') → x = x'
  all : ∀ (ι : Type) [Fintype ι] (j : ι → ℕ) (f : ι → w585939 D), (∀ i, w879198 D (k * j i) (f i)) → ∀ᶠ σ in w962180, ∀ x ∈ U,
    ∃ c, w588642 K k θ (fun y i => S σ k (θ · i) y) σ x c ∧ ∀ i, K.J c (k * j i) (f i) (S σ (k * j i) (f i))
def Eqv (d : w773707 D) (θ' : w295602 D.n ℝ → Fin r → ℂ) {ι : Type} (j : ι → ℕ) (f f' : ι → w585939 D) (g : w427199 D.n ℚ) : Prop :=
  K.w031389 d k (w113903 D g k θ) (w113903 D g k θ') ∧ ∀ i, K.J d (k * j i) (v276258 D (w343542 g) (k * j i) (f i)) (v276258 D (w343542 g) (k * j i) (f' i))
end
def w432984 : Prop := w914087 fun {D} K k {_} θ => ∀ p, D.w296332 p → ∃ ρ S d, (D.n : ℝ) < ρ ∧ w418446 K k θ p (w283160 D p ρ) S d
def w560928 : Prop := ∀ D : w063846, ∀ c ∈ D.X, ∀ ρ, v522024 D (w283160 D c ρ) ∧ ((D.n : ℝ) < ρ → c ∈ w283160 D c ρ ∧ ContractibleSpace (w283160 D c ρ)) ∧ (∀ g, w964983.w379299 D g → g.mulVec '' w283160 D c ρ = w283160 D (g *ᵥ c) ρ) ∧
  (∀ ρ' > ρ, ∃ T, IsCompact T ∧ w283160 D c ρ ⊆ T ∧ T ⊆ w283160 D c ρ') ∧ (∀ y ∈ D.X, y ∈ w283160 D c ρ ↔ c ∈ w283160 D y ρ) ∧
  ∃ C : ℝ, ∀ y ∈ D.X, y ∈ w283160 D c (C * (1 + ‖y‖) ^ 2) ∧ ∀ t, y ∈ w283160 D c t → ‖y‖ ≤ C * t
def w792173 : Prop := w914087 fun {D} K k {_} θ => ∀ p, D.w296332 p → ∃ U ∈ 𝓝[D.X] p, ∀ (ι : Type) [Fintype ι] (j : ι → ℕ) (f : ι → w585939 D)
  (𝒢 : Set (w427199 D.n ℚ)), (∀ i, w879198 D (k * j i) (f i)) → 𝒢.Finite → (∀ g ∈ 𝒢, w872068 D g ∧ w343542 g *ᵥ p ∈ U) → ∀ Q ⊆ U, Q.Finite →
  (∀ q ∈ Q, D.w296332 q) → ∀ᶠ σ in w962180, ∃ θ' f', ∀ x ∈ U, ∃ d, w588642 K k θ θ' σ x d ∧ (x ∈ Q → d.y = x) ∧
    (∀ i, K.J d (k * j i) (f i) (f' i)) ∧ (x = p → ∀ g ∈ 𝒢, Eqv K k θ d θ' j f f' g)
def w024612 : Prop := w914087 fun {D} K k {_} θ => ∀ (c : w773707 D) θ' (r₀ l : ℝ) (𝒜 : Set (w427199 D.n ℚ)), D.n < r₀ → 1 < l → 𝒜.Finite → 1 ∈ 𝒜 →
  K.w031389 c k θ θ' → (∀ a ∈ 𝒜, w872068 D a ∧ w343542 a *ᵥ c.y' ∈ w283160 D c.y' r₀ ∧ K.w031389 c k (w113903 D a k θ) (w113903 D a k θ')) →
  (∀ r ≥ r₀, w283160 D c.y' (l * r) ⊆ ⋃ a ∈ 𝒜, (w343542 a).mulVec '' w283160 D c.y' r) → (∀ x ∈ w283160 D c.y' r₀, ∃ d, w588642 K k θ θ' c.σ x d) →
  ∃ w498497, Set.EqOn w498497 θ' (w283160 D c.y' r₀) ∧ (∀ i, (w498497 · i) ∈ D.w414667) ∧ ∀ x ∈ D.X, ∃ d, w588642 K k θ w498497 c.σ x d
def w944014 : Prop := w914087 fun {D} K k {_} θ => ∀ (ι : Type) [Fintype ι] (j : ι → ℕ) (f : ι → w585939 D) (𝒢 : Set (w427199 D.n ℚ))
  (Q : Set (w295602 D.n ℝ)), (∀ i, w879198 D (k * j i) (f i)) → 𝒢.Finite → (∀ g ∈ 𝒢, w872068 D g) → Q.Finite → (∀ q ∈ Q, D.w296332 q) →
  ∀ᶠ σ in w962180, ∃ θ' f', (∀ i, (θ' · i) ∈ D.w414667) ∧ (∀ i, f' i ∈ D.w414667) ∧ ∀ x ∈ D.X, (∃ d, w588642 K k θ θ' σ x d ∧ (x ∈ Q → d.y = x) ∧
    ∀ i, K.J d (k * j i) (f i) (f' i)) ∧ ∃ d, w588642 K k θ θ' σ x d ∧ (∀ i, K.J d (k * j i) (f i) (f' i)) ∧ ∀ g ∈ 𝒢, Eqv K k θ d θ' j f f' g

def w359927 {D : w063846} {r : ℕ} (η : w295602 D.n ℝ → Fin r → ℂ) : Prop := ∃ Q : Set (w295602 D.n ℝ), Q.Finite ∧ (∀ q ∈ Q, D.w296332 q) ∧
  ∀ (σ : ℂ ≃+* ℂ) (A : Matrix (Fin r) (Fin r) ℂ), (∀ x ∈ D.X, ∃ y ∈ D.X, w478944 (A *ᵥ η x) (σ ∘ η y) ∧ (x ∈ Q → y = x)) →
    (∀ j (P : MvPolynomial (Fin r) ℂ), P.IsHomogeneous j → ((∀ x ∈ D.X, MvPolynomial.eval (η x) P = 0) ↔
      ∀ x ∈ D.X, MvPolynomial.eval (A *ᵥ η x) (P.map (σ : ℂ →+* ℂ)) = 0)) → ∃ t : ℂ, t ≠ 0 ∧ A = t • 1
structure w886607 (D : w063846) where
  w : ℕ → ℕ
  r : ℕ → ℕ
  η : ∀ M, w295602 D.n ℝ → Fin (r M) → ℂ
  bs : ∀ M, 0 < M → 3 ∣ M → w 3 ∣ w M ∧ w053045 M (w M) (η M) ∧ w359927 (η M)
def w876214 : Prop := ∀ D : w063846, Nonempty (w886607 D)
def w161820 {D : w063846} (K : w151962 D) (Y : w886607 D) (N : ℕ) (c : w773707 D) : Prop := K.w031389 c (Y.w 3) (Y.η 3) (Y.η 3) ∧ ∀ M, 3 ∣ M → M ∣ N → ∃ t : ℂ, t ≠ 0 ∧
  ∀ γ ∈ D.w499190 3, ∀ i, K.J c (Y.w M) (w964983.v276258 D γ (Y.w M) (Y.η M · i)) (t • w964983.v276258 D γ (Y.w M) (Y.η M · i))
def w572879 : Prop := ∀ (D : w063846) (K : w151962 D) Y N, 0 < N → ∀ᶠ σ in w962180, ∀ x ∈ D.X, ∃ c : w773707 D, c.σ = σ ∧ c.y' = x ∧ w161820 K Y N c
def w993993 : Prop := ∀ (H : Subgroup (RingAut ℂ)) (b : Finset ℂ), (∀ σ : ℂ ≃+* ℂ, (∀ z ∈ b, σ z = z) → σ ∈ H) → (∀ᶠ σ in w962180, σ ∈ H) →
  ∃ ζ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → σ ∈ H
def w052118 {D : w063846} (σ : ℂ ≃+* ℂ) (P : w773707 D → Prop) : Prop :=
  ∀ y ∈ D.X, (∃ c : w773707 D, c.σ = σ ∧ c.y = y ∧ P c) ∧ ∃ c : w773707 D, c.σ = σ ∧ c.y' = y ∧ P c
def w829226 : Prop := ∀ (D : w063846) (K : w151962 D) Y N, 0 < N → ∃ ζ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → w052118 σ (w161820 K Y N)

def w646023 : Prop := w914087 fun {D} K k {_} θ => ∀ e (c : w773707 D), w705121 D e → (∀ i j, c.σ (e i j) = e i j) → K.w031389 c k θ θ →
  w052118 c.σ (K.w031389 · k θ θ) → (∀ j f, w879198 D (k * j) f → (∃ f', w879198 D (k * j) f' ∧ K.J c (k * j) f f') ∧ ∃ f', w879198 D (k * j) f' ∧ K.J c (k * j) f' f) ∧
  ∀ g (d : w773707 D), w872068 D g → d.σ = c.σ → d.y = w343542 g *ᵥ c.y → K.w031389 d k θ θ → ∃ a, w872068 D a ∧ w343542 a *ᵥ c.y' = d.y' ∧
    v083616 D a * c.h * e.map ofReal = d.h * v083616 D g * e.map ofReal ∧
    ∀ j f f', K.J d (k * j) f f' → K.J c (k * j) (v276258 D (w343542 g) (k * j) f) (v276258 D (w343542 a) (k * j) f')
def w785010 : Prop := w914087 fun {D} K k {_} θ => ∀ e (c : w773707 D), w705121 D e → (∀ i j, c.σ (e i j) = e i j) → K.w031389 c k θ θ →
  w052118 c.σ (K.w031389 · k θ θ) → ∃ ν, w534253 D e ν ∧ ∀ N j f f' g, 0 < N → 3 ∣ N → w872068 D g → w879198 D (k * j) f → D.w387038 N (k * j) f' →
    K.J c (k * j) f f' → K.J c (k * j) (v276258 D (w343542 g) (k * j) f) (v276258 D (w343542 (ν N g)) (k * j) f')
def w838718 : Prop := ∀ D : w063846, Nonempty D.v410370

end w581521.w240050
