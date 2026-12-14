import P.M47845
set_option autoImplicit false
noncomputable section
namespace w581521.w240050
open Matrix Complex Filter Topology
open w810138 (w478944)

section
variable (D : w063846)
abbrev w585939 := w295602 D.n ℝ → ℂ
def v276258 (g : w427199 D.n ℝ) (k : ℕ) (f : w585939 D) : w585939 D := fun y => f (g *ᵥ y) / D.w825404 (g.map ofReal) y ^ k
def w214359 (k : ℕ) (x : w295602 D.n ℝ) (f : w585939 D) : w585939 D := fun y =>
  deriv (fun t : ℝ => v276258 D (NormedSpace.exp (ad D.L ℝ (t • x))) k f y) 0
def w324956 (k : ℕ) (w : List (w295602 D.n ℂ)) (f : w585939 D) : w585939 D :=
  w.foldr (fun x f y => w214359 D k (re ∘ x) f y + I * w214359 D k (im ∘ x) f y) f
def w608761 (f : w585939 D) (y : w295602 D.n ℝ) : Prop := ∃ φ, AnalyticAt ℂ φ (D.co D.y₀ y) ∧ ∀ᶠ x in 𝓝[D.X] y, f x = φ (D.co D.y₀ x)
structure w773707 where
  σ : ℂ ≃+* ℂ
  y : w295602 D.n ℝ
  y' : w295602 D.n ℝ
  h : w427199 D.n ℂ
  s : ℂ
  ok : y ∈ D.X ∧ y' ∈ D.X ∧ N.v298013 D h ∧ s ≠ 0 ∧ D.v132842 y' * h * (D.v132842 y).map σ = h * (D.v132842 y).map σ
def w872068 (g : w427199 D.n ℚ) : Prop := D.v463352 D g ∧ ∀ x, (∀ y ∈ D.X, ad D.L ℝ y *ᵥ w729349 x = 0) → g *ᵥ x = x
def w879198 (k : ℕ) (f : w585939 D) : Prop := f ∈ D.w414667 ∧ ((fun γ (y : D.X) => w964983.v276258 D γ k f y) '' D.w499190 3).Finite
def w705121 (e : w427199 D.n ℝ) : Prop := (∀ y ∈ D.X, e *ᵥ y = y) ∧ ∀ v, e *ᵥ v ∈ Submodule.span ℝ D.X ∧
  ∀ y ∈ D.X, ad D.L ℝ y *ᵥ (v - e *ᵥ v) = 0
def w901829 (α : w427199 D.n ℚ) (y : w295602 D.n ℝ) (x : w295602 D.n ℚ) : Prop := w872068 D α ∧ D.w296332 y ∧ w343542 α *ᵥ y = y ∧ x ∈ D.v804134 y ∧
  Algebra.adjoin ℚ {α} = Algebra.adjoin ℚ {ad D.L ℚ x}
def w979360 : Submonoid (w427199 D.n ℚ) := Submonoid.closure {α | ∃ y x, w901829 D α y x}
variable {D}
def w773707.J (c : w773707 D) (k : ℕ) (f f' : w585939 D) : Prop := w608761 D f c.y ∧ w608761 D f' c.y' ∧ ∀ w : List (w295602 D.n ℚ),
  c.σ (w324956 D k (w.map fun x => v337716 (w729349 x)) f c.y) = c.s ^ k * w324956 D k (w.map fun x => c.h *ᵥ v337716 (w729349 x)) f' c.y'
def w773707.w031389 (c : w773707 D) {κ : Type} (k : ℕ) (θ θ' : w295602 D.n ℝ → κ → ℂ) : Prop := ∀ i, c.J k (θ · i) (θ' · i)
def w053045 (M k : ℕ) {r : ℕ} (θ : w295602 D.n ℝ → Fin r → ℂ) : Prop := (∃ 𝒯, D.Base M θ 𝒯 ∧ ∀ T ∈ 𝒯, T.card = 1) ∧
   0 < k ∧ (∀ i, D.w387038 M k (θ · i)) ∧ (LinearIndependent ℂ fun i (y : D.X) => θ y i) ∧ ∀ j f, D.w387038 M (k * j) f →
    ∃ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = MvPolynomial.eval (θ y) P
end
def w962180 : Filter (ℂ ≃+* ℂ) := 𝓟 {σ | ∀ z, IsAlgebraic ℚ z → σ z = z} ⊓ ⨅ z, comap (fun σ => σ z) (𝓝 z)
def w662836 (P : ∀ {D : w063846} (_ : ℕ) {r : ℕ}, (w295602 D.n ℝ → Fin r → ℂ) → Prop) : Prop := ∀ (D : w063846) k r θ, w053045 (D := D) 3 k θ → @P D k r θ

def w868058 : Prop := ∀ (D : w063846) (c : w773707 D), (∀ k f f' f'', c.J k f f' → (c.J k f f'' ↔ f' =ᶠ[𝓝[D.X] c.y'] f'')) ∧
  (∀ k l f f' g g' a, c.J k f f' → c.J l g g' → c.J (k + l) (f * g) (f' * g') ∧ (k = l → c.J k (a • f + g) (c.σ a • f' + g'))) ∧
  c.J 0 1 1 ∧ (∃ d : w773707 D, d.σ = c.σ.symm ∧ d.y = c.y' ∧ d.y' = c.y ∧ ∀ k f f', c.J k f f' ↔ d.J k f' f) ∧
  (∀ d : w773707 D, d.y = c.y' → ∃ e : w773707 D, e.σ = c.σ.trans d.σ ∧ e.y = c.y ∧ e.y' = d.y' ∧ e.h = d.h * c.h.map d.σ ∧
    ∀ k f f' f'', c.J k f f' → d.J k f' f'' → e.J k f f'') ∧ ∀ g, w964983.w379299 D g → ∃ d : w773707 D, d.σ = .refl ℂ ∧ d.y = c.y ∧
    d.y' = g *ᵥ c.y ∧ d.h = g.map ofReal ∧ ∀ k f, w608761 D f d.y' → d.J k (v276258 D g k f) f
def w175482 : Prop := ∀ (D : w063846) M k, 0 < M → 3 ∣ M → 0 < k → ∃ j r θ, w053045 (D := D) M (k * j) (r := r) θ
def w612598 : Prop := ∀ D : w063846, ∃ e, w705121 D e ∧ (∀ i j, IsAlgebraic ℚ (e i j)) ∧ (∀ g, w964983.w379299 D g → g * e = e * g) ∧
  ∀ U, D.v970510 U D.y₀ → D.v460018 U D.y₀ = D.X → (∀ x ∈ U, e *ᵥ w729349 x = 0 → x = 0) ∧
    ∀ a ∈ Algebra.adjoin ℝ (ad D.L ℝ '' D.X), (∀ b ∈ Algebra.adjoin ℝ (ad D.L ℝ '' D.X), (e * a * b).trace = 0) → e * a = 0
def w454700 : Prop := ∀ (D : w063846) y, D.w296332 y → (∀ i, IsAlgebraic ℚ (y i)) ∧ ∃ T ≤ w979360 D, (∀ g ∈ T, g⁻¹ ∈ T ∧ w343542 g *ᵥ y = y) ∧
  IsPreconnected (closure (w343542 '' (T : Set (w427199 D.n ℚ)))) ∧
  (∀ t : ℝ, NormedSpace.exp (ad D.L ℝ (t • y)) ∈ closure (w343542 '' (T : Set (w427199 D.n ℚ)))) ∧
  ∀ V < D.v804134 y, ∀ O ∈ 𝓝 (1 : w427199 D.n ℝ), ∃ α ∈ T, ∃ x ∉ V, w901829 D α y x ∧ w343542 α ∈ O
def w350496 : Prop := ∀ D : w063846, ∃ H ≤ w979360 D, (∀ g ∈ H, g⁻¹ ∈ H ∧ ∀ a, w872068 D a → a * g * a⁻¹ ∈ H) ∧
  (∀ y ∈ D.X, ∀ t : ℝ, NormedSpace.exp (ad D.L ℝ (t • y)) ∈ closure (w343542 '' H)) ∧
  (∀ y, D.w296332 y → ∀ V < D.v804134 y, ∀ O ∈ 𝓝 (1 : w427199 D.n ℝ), ∃ α ∈ H, ∃ x ∉ V, w901829 D α y x ∧ w343542 α ∈ O) ∧
  ∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A] (f : H →* A), ∀ O ∈ 𝓝 (1 : w427199 D.n ℝ),
    Set.range f ⊆ Submodule.span K (f '' {g | w343542 g.1 ∈ O})
def w719271 : Prop := ∀ (D : w063846), ∀ c ∈ D.X, ∀ t : ℝ, exp (t * I) ≠ 1 → ∃ O ∈ 𝓝[D.X] c, ∀ O' ∈ 𝓝[D.X] c,
  ∀ᶠ g in 𝓝 (NormedSpace.exp (ad D.L ℝ (t • c))), N.v298013 D g → ∃ p ∈ O', g *ᵥ p = p ∧ ∀ q ∈ O, g *ᵥ q = q → q = p
def v715206 : Prop := ∀ (D : w063846) M, 0 < M → (D.w499190 M).FG
def w896348 : Prop := ∀ n (γ : w473129 n) d, 0 < d → w217210 3 γ.1 1 → w430843 γ ∈ Algebra.adjoin ℚ {w430843 γ ^ d}
def w294633 : Prop := ∀ (D : w063846) e (c : w773707 D) (Γ : Subgroup (w473129 D.n)), w705121 D e → c.σ = .refl ℂ →
  c.h * e.map ofReal = e.map ofReal * c.h → Γ.relIndex (D.w499190 3) ≠ 0 →
  (∀ γ ∈ Γ ⊓ D.w499190 3, ∃ β ∈ D.w499190 3, e.map ofReal * w964983.v930430 D γ * c.h = e.map ofReal * c.h * w964983.v930430 D β) →
  ∃ a, w872068 D a ∧ (e * w343542 a).map ofReal = e.map ofReal * c.h ∧ w343542 a *ᵥ c.y = c.y'
def w771037 : Prop := w662836 fun {D} k {r} θ => ∀ j f, (w879198 D (k * j) f → ∀ g, w872068 D g → w879198 D (k * j) (v276258 D (w343542 g) (k * j) f)) ∧
  (w879198 D (k * j) f ↔ (∀ y ∈ D.X, w608761 D f y) ∧ ∃ (d : ℕ) (P : Fin d → MvPolynomial (Fin r) ℂ),
    (∀ i, (P i).IsHomogeneous (j * (d - i))) ∧ ∀ y ∈ D.X, f y ^ d + ∑ i, MvPolynomial.eval (θ y) (P i) * f y ^ (i : ℕ) = 0) ∧
  ∀ Γ ≤ D.w499190 3, Γ.relIndex (D.w499190 3) ≠ 0 → ∀ y ∈ D.X, ∃ j f, f ∈ D.w414667 ∧ ∀ γ ∈ D.w499190 3,
    (γ ∈ Γ → ∀ x ∈ D.X, w964983.v276258 D γ (k * j) f x = f x) ∧ (w964983.v276258 D γ (k * j) f y = f y → γ ∈ Γ)
def w025473 : Prop := w662836 fun {D} k {_} θ => ∀ c : w773707 D, (∀ j f, w879198 D (k * j) f → ∃ f', c.J (k * j) f f') ∧
  ∀ θ', c.w031389 k θ θ' → ∀ᶠ x in 𝓝[D.X] c.y', ∃ d : w773707 D, d.σ = c.σ ∧ d.y' = x ∧ (c.σ = .refl ℂ → d.h = c.h) ∧ d.w031389 k θ θ'
def w460411 : Prop := w662836 fun {D} k {_} θ => ∀ e (c d : w773707 D) θ', w705121 D e → (∀ i j, c.σ (e i j) = e i j) → c.w031389 k θ θ' →
  c.h * e.map ofReal = e.map ofReal * c.h ∧ (d.σ = c.σ → d.y' = c.y' → d.w031389 k θ θ' → ∃ β ∈ D.w499190 3, d.y = v089970 β c.y ∧
    c.h * e.map ofReal = d.h * w964983.v930430 D β * e.map ofReal ∧ ∀ j f f', d.J (k * j) f f' ↔ c.J (k * j) (w964983.v276258 D β (k * j) f) f')
def w976268 : Prop := w662836 fun {D} k {_} θ => ∀ (c : w773707 D) θ' (S : Set (w295602 D.n ℝ)) (ι : Type) [Fintype ι] j (f : w295602 D.n ℝ → ι → ℂ),
  (∀ x ∈ S, S ∈ 𝓝[D.X] x ∧ ∃ d : w773707 D, d.σ = c.σ ∧ d.y' = x ∧ d.w031389 k θ θ') → ContractibleSpace S → c.y' ∈ S → c.w031389 k θ θ' →
  (∀ i, w879198 D (k * j) (f · i)) → ∃ f', c.w031389 (k * j) f f' ∧ ∀ x ∈ S, ∃ d : w773707 D, d.σ = c.σ ∧ d.y' = x ∧ d.w031389 k θ θ' ∧ d.w031389 (k * j) f f'
def w854589 : Prop := w662836 fun {D} k {_} θ => ∀ p, D.w296332 p → ∃ U ∈ 𝓝[D.X] p, ∀ (ι : Type) [Fintype ι] j (f : w295602 D.n ℝ → ι → ℂ)
  (𝒢 : Set (w427199 D.n ℚ)), (∀ i, w879198 D (k * j) (f · i)) → 𝒢.Finite → (∀ g ∈ 𝒢, w872068 D g ∧ w343542 g *ᵥ p ∈ U) → ∀ Q ⊆ U, Q.Finite → (∀ q ∈ Q, D.w296332 q) →
  ∀ᶠ σ in w962180, ∃ (c : w773707 D) (θ' : _) (f' : _), c.σ = σ ∧ c.y = p ∧ c.y' = p ∧ c.w031389 k θ θ' ∧ c.w031389 (k * j) f f' ∧
    (∀ x ∈ U, ∃ d : w773707 D, d.σ = σ ∧ d.y' = x ∧ (x ∈ Q → d.y = x) ∧ d.w031389 k θ θ' ∧ d.w031389 (k * j) f f') ∧
    ∀ g ∈ 𝒢, ∀ i, c.J (k * j) (v276258 D (w343542 g) (k * j) (f · i)) (v276258 D (w343542 g) (k * j) (f' · i))
def w283160 (D : w063846) (c : w295602 D.n ℝ) (r : ℝ) : Set (w295602 D.n ℝ) := {y ∈ D.X | ((D.w569409 c)⁻¹ * D.w569409 y).trace < r}
def w846882 : Prop := ∀ (D : w063846), ∀ c ∈ D.X, (∀ r, D.n < r → ContractibleSpace (w283160 D c r)) ∧ ContractibleSpace D.X ∧
  (∀ c' ∈ D.X, ∀ r, IsPreconnected (w283160 D c r ∩ w283160 D c' r)) ∧ ∀ U ∈ 𝓝[D.X] c, ∃ r₀ l : ℝ, D.n < r₀ ∧ 1 < l ∧ w283160 D c r₀ ⊆ U ∧
    ∃ 𝒜 : Set (w427199 D.n ℚ), 𝒜.Finite ∧ 1 ∈ 𝒜 ∧ (∀ a ∈ 𝒜, w872068 D a ∧ w343542 a *ᵥ c ∈ w283160 D c r₀) ∧
      ∀ r ≥ r₀, w283160 D c (l * r) ⊆ ⋃ a ∈ 𝒜, (w343542 a).mulVec '' w283160 D c r
def w745613 : Prop := w662836 fun {D} k {_} _ => ∀ M j r η, 0 < M → 3 ∣ M → w053045 (D := D) M (k * j) (r := r) η →
  ∀ Q : Set (w295602 D.n ℝ), Q.Finite → (∀ q ∈ Q, D.w296332 q) → ∀ᶠ σ in w962180, ∃ A : Matrix (Fin r) (Fin r) ℂ,
    ∀ x ∈ D.X, ∃ c : w773707 D, c.σ = σ ∧ c.y' = x ∧ (x ∈ Q → c.y = x) ∧ c.w031389 (k * j) η fun y => A *ᵥ η y
def w472343 : Prop := ∀ z : ℂ, (∀ᶠ σ in w962180, σ z = z) → IsAlgebraic ℚ z
def w851393 {D : w063846} {r : ℕ} (θ : w295602 D.n ℝ → Fin r → ℂ) : Prop := ∀ y, D.w296332 y → ∀ i j, IsAlgebraic ℚ (θ y i / θ y j)
def w681898 : Prop := ∀ (D : w063846) M k, 0 < M → 3 ∣ M → 0 < k → ∃ j r θ, w053045 (D := D) M (k * j) (r := r) θ ∧ w851393 θ
def w563263 : Prop := w662836 fun {D} k {_} θ => w851393 θ → ∀ N j r' η, 0 < N → 3 ∣ N → w053045 (D := D) N (k * j) (r := r') η → w851393 η →
  ∃ ζ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ y ∈ D.X, ∃ (c : w773707 D) (t : ℂ), c.σ = σ ∧ c.y = y ∧ c.w031389 k θ θ ∧
    ∀ γ ∈ D.w499190 3, ∀ i, c.J (k * j) (w964983.v276258 D γ (k * j) (η · i)) (t • w964983.v276258 D γ (k * j) (η · i))
structure w534253 (D : w063846) (e : w427199 D.n ℝ) (ν : ℕ → w427199 D.n ℚ → w427199 D.n ℚ) : Prop where
  mem : ∀ N g, w872068 D g → w872068 D (ν N g) ∧ ∀ N', 0 < N' → 3 ∣ N → N ∣ N' → ∃ β ∈ D.w499190 N, ν N' g = w430843 β * ν N g
  mul : ∀ N g g', 0 < N → 3 ∣ N → w872068 D g → w872068 D g' → ∃ N', 0 < N' ∧ N ∣ N' ∧ ∀ N'', 0 < N'' → N' ∣ N'' →
    ∃ β ∈ D.w499190 N, ν N (g * g') = w430843 β * ν N g * ν N'' g'
  int : ∀ N, 0 < N → 3 ∣ N → ∀ γ ∈ D.w499190 3, (∃ β ∈ D.w499190 3, ν N (w430843 γ) = w430843 β) ∧
    ∃ β ∈ D.w499190 3, ∃ β' ∈ D.w499190 N, ν N (w430843 β) = w430843 (β' * γ)
  w282760 : ∀ δ, ∀ p ∈ D.X, w872068 D δ → w343542 δ *ᵥ p = p → ∃ δ' h, w872068 D δ' ∧ N.v298013 D h ∧ h * e.map ofReal = e.map ofReal * h ∧
    (e * w343542 δ').map ofReal * h = h * (e * w343542 δ).map ofReal ∧ ∀ N, 0 < N → 3 ∣ N → ∃ κ ∈ D.w499190 3, ∃ β ∈ D.w499190 N,
      ν N δ = w430843 (β * κ) * δ' * w430843 κ⁻¹
def w678707 : Prop := w662836 fun {D} k {_} θ => ∀ e (c : w773707 D), w705121 D e → (∀ i j, c.σ (e i j) = e i j) → c.w031389 k θ θ →
  (∀ y ∈ D.X, (∃ d : w773707 D, d.σ = c.σ ∧ d.y = y ∧ d.w031389 k θ θ) ∧ ∃ d : w773707 D, d.σ = c.σ ∧ d.y' = y ∧ d.w031389 k θ θ) →
  ∃ ν, w534253 D e ν ∧ ∀ N j f f' g, 0 < N → 3 ∣ N → w872068 D g → w879198 D (k * j) f → D.w387038 N (k * j) f' → c.J (k * j) f f' →
    c.J (k * j) (v276258 D (w343542 g) (k * j) f) (v276258 D (w343542 (ν N g)) (k * j) f')
def w167885 : Prop := ∀ (D : w063846) e, w705121 D e → ∃ N₀, 0 < N₀ ∧ ∀ M ν, 0 < M → 3 ∣ M → w534253 D e ν →
  (∀ γ ∈ D.w499190 3, ∃ β ∈ D.w499190 (N₀ * M), ν (N₀ * M) (w430843 γ) = w430843 (β * γ)) → ∃ u : ℕ → w427199 D.n ℤ, w217210 M (u M) 1 ∧
    (∀ N N', 0 < N' → N ∣ N' → w217210 N (u N) (u N')) ∧ ∀ N : ℕ, 0 < N → (∀ a, w217210 N (u N * ad D.L ℤ a) (ad D.L ℤ (u N *ᵥ a) * u N) ∧
      ((∀ x ∈ D.X, ad D.L ℝ x *ᵥ w729349 (w684624 a) = 0) → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - a) i)) ∧ (∃ v : w427199 D.n ℤ, w217210 N (v * u N) 1) ∧
      ∀ γ ∈ D.w499190 3, ∀ β : w473129 D.n, 3 ∣ N → ν N (w430843 γ) = w430843 β → w217210 N (u N * γ.1) (β.1 * u N)
def w262783 : Prop := F.w249175 → F.w171972 → v286093 → w868058 → w612598 → w771037 → w460411 → w976268 → w846882 → w681898 → w563263 → w678707 → w167885 →
  ∀ D : w063846, Nonempty D.v410370

end w581521.w240050
