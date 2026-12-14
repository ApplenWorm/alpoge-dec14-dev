import P.M82902

set_option autoImplicit false
noncomputable section
namespace w581521.v169275
open Matrix w581521.w397618 w581521.w397618.w534253
open w933418 (w940399 Eqv v261831 w014786 w524132 w277309 v083616 v159054)

def w219439 {G : Type} [Group G] (Γ : Subgroup G) (𝓗 : Set G) (p : ℕ) : Prop := (∀ β ∈ 𝓗, β⁻¹ ∈ 𝓗 ∧ (∀ γ ∈ Γ, γ * β ∈ 𝓗) ∧
  ∃ γ ∈ Γ, β⁻¹ * γ * β ∉ Γ) ∧ ∃ S : Finset G, S.card ≤ p + 1 ∧ ∀ β ∈ 𝓗, ∃ t ∈ S, t⁻¹ * β ∈ Γ
def w925875 : Prop := w914087 fun T m _ V p _ _ _ _ r _ => T.w878729 → m.w388782 V → ∀ 𝓗, w219439 m.Γ 𝓗 p → ∀ δ ∈ 𝓗, ∀ (s : ℂˣ) x, s.1 ∈ w340002 →
  V.valuation (s.1 * p ^ T.k) = 1 → w812906 m m V s δ x → (∃ Φ φ, w727035 p s δ Φ r r φ) ∧ ∀ N ≤ m.Γ, (N.subgroupOf m.Γ).Normal →
    ¬ p ∣ N.relIndex m.Γ → ∀ β ∈ 𝓗, ∀ β' ∈ 𝓗, ∃ γ ∈ N, β⁻¹ * γ * β' ∈ m.Γ
def w558234 : Prop := ∀ (n p : ℕ) (κ B B' : w427199 n ℤ) (x : w295602 n (ZMod p)), p.Prime → p ≠ 2 → κᵀ = κ →
  (∀ A ∈ ({B, B'} : Set (w427199 n ℤ)), w217210 (p ^ 2) (Aᵀ * κ * A) 0 ∧ ∃ u, u ≠ 0 ∧ A.map Int.cast = vecMulVec x u) → w217210 (p ^ 2) (Bᵀ * κ * B') 0
def w815129 : Prop := ∀ (n p : ℕ) [Fact p.Prime] (κ : w427199 n (ZMod p)) (W : Submodule (ZMod p) (w295602 n (ZMod p))), p ≠ 2 → κᵀ = κ →
  Module.finrank (ZMod p) W ≤ 3 → (∀ x ∈ W, (∀ y ∈ W, x ⬝ᵥ κ *ᵥ y = 0) → x = 0) → (∀ x ∈ W, ∀ y ∈ W, x ≠ 0 → x ⬝ᵥ κ *ᵥ x = 0 →
    x ⬝ᵥ κ *ᵥ y = 0 → y ⬝ᵥ κ *ᵥ y = 0 → ∃ c : ZMod p, y = c • x) ∧ ∃ S : Finset (w295602 n (ZMod p)), S.card ≤ p + 1 ∧
      ∀ y ∈ W, y ⬝ᵥ κ *ᵥ y = 0 → y ≠ 0 → ∃ x ∈ S, ∃ c : ZMod p, y = c • x
structure w816339 (D : w063846) (𝔱 : w508236 D.n) where
  r : ℕ
  e : Module.Basis (Fin r × Fin 3) ℂ (w295602 D.n ℂ)
  alg : ∀ i j, IsAlgebraic ℚ (e i j)
  tor : ∀ σ, e (σ, 1) ∈ v015092 𝔱
  wt : ∀ σ i, ad D.L ℂ (e (σ, 1)) *ᵥ e i = (if σ = i.1 then 1 - (i.2.1 : ℂ) else 0) • e i
  ω : w427199 D.n ℤ
  a : Fin r → ℂ
  w481399 : Function.Injective a ∧ (∀ x, ω * ad D.L ℤ x = ad D.L ℤ x * ω) ∧ ∀ i, ω.map Int.cast *ᵥ e i = a i.1 • e i
  J : Fin (w293545 D.L D.y₀) ↪ Fin r
  w088828 : Complex.I • v337716 D.y₀ = ∑ j, e (J j, 1)
def One (D : w063846) (𝔱 : w508236 D.n) : Prop := w524132 D D.y₀ 𝔱 ∧ w014786 D.y₀ 𝔱 ⊤
def w057177 : Prop := ∀ D 𝔱, One D 𝔱 → Nonempty (w816339 D 𝔱)
def w343389 : Prop := ∀ (D : w063846) M, 0 < M → 3 ∣ M → D.v970510 ⊤ D.y₀ → ∀ x, ad D.L ℚ x ∈ Submodule.span ℚ (w430843 '' (D.w499190 M : Set (w473129 D.n)))
def w816339.H {D : w063846} {𝔱 : w508236 D.n} (ρ : w816339 D 𝔱) (V : ValuationSubring ℂ) (p M : ℕ) (σ : Fin ρ.r) : Set (w427199 D.n ℚ) :=
  {β | w940399 D D p β ∧ Eqv p M β 1 ∧ Commute β (w277309 ρ.ω) ∧ (∀ i j, ((ρ.ω.map Int.cast - ρ.a σ • 1) * v083616 β : w427199 D.n ℂ) i j ∈ V) ∧ ∃ i j, v083616 β i j ∉ V}
def w375998 : Prop := ∀ D 𝔱 (ρ : w816339 D 𝔱) M, 0 < M → 3 ∣ M → D.v970510 ⊤ D.y₀ → w274932 fun p V => ∀ σ, (∀ (G : Type) [Group G]
    (μ : G →* w427199 D.n ℚ) (Γ : Subgroup G), (∀ g, g ∈ Γ ↔ ∃ γ ∈ D.w499190 M, μ g = w277309 γ.1) → (∀ γ ∈ D.w499190 M, w277309 γ.1 ∈ Set.range μ) →
      w219439 Γ (μ ⁻¹' ρ.H V p M σ) p) ∧ ∀ (h : V.valuation p < 1) (d : ℕ) η η' δ, d.Coprime p → w940399 D D d η → η * η' = 1 → Commute η (w277309 ρ.ω) →
    v261831 ⟨V, h⟩ 𝔱 (M * d ^ 2) (ρ.e (σ, 1)) δ → η * δ * η' ∈ ρ.H V p M σ
def w139441 (P : ∀ (D : w063846) (𝔱 : w508236 D.n) (_ : w816339 D 𝔱) (_ : ℕ) (T : w534253), w057085 T D → T.w558391 → Prop) : Prop :=
  ∀ D 𝔱 ρ (C : D.v410370) M T o m, One D 𝔱 → 0 < M → 3 ∣ M → Is o 1 C M m → P D 𝔱 ρ M T o m
def w162231 : Prop := w139441 fun _ _ _ _ _ _ m => w274932 fun _ V => m.w388782 V
def w978167 : Prop := w139441 fun D _ ρ _ T o m => ∃ x, o.pr x = D.y₀ ∧ m.v542217 w340002 x ∧ ∀ d f, T.v593690 d f →
  (∀ g, Commute (o.mat g) (w277309 ρ.ω) → T.ev (g • x) f = 0) → f = 0
def w719686 : Prop := w139441 fun D 𝔱 ρ _ T o m => ∀ x, o.pr x = D.y₀ → ∃ v, w253276 m x v ∧ ∀ δ, (∀ a ∈ 𝔱, o.mat δ *ᵥ a = a) →
  ∃ (s : ℂˣ) (l : Fin ρ.r → ℂ), (∀ σ, v083616 (o.mat δ) *ᵥ ρ.e (σ, 0) = l σ • ρ.e (σ, 0)) ∧ s.1 * (∏ j, l (ρ.J j)) ^ T.k = 1 ∧
    s • δ • x = x ∧ (∀ Φ, w497977 s δ Φ → ∀ i f, v i (Φ f) = l (ρ.J (i.cast o.can.2)) * v i f) ∧
      ∀ δ', (∀ a ∈ 𝔱, o.mat δ' *ᵥ a = a) → Commute δ δ'
def w790561 : Prop := w139441 fun D 𝔱 ρ M T o m => ∃ (K : IntermediateField ℚ ℂ) (d : ℕ) (x : T.X), FiniteDimensional ℚ K ∧ 0 < d ∧
  o.pr x = D.y₀ ∧ m.v542217 K x ∧ w274932 fun p V => w161820 m V p ∧ m.w388782 V ∧ m.w300491 V x ∧ (∀ σ, w219439 m.Γ (o.mat ⁻¹' ρ.H V p M σ) p) ∧
    ((∀ a ∈ K, a ∈ V → V.valuation (a ^ p - a) < 1) → ∀ (h : V.valuation p < 1) (κ : Type) [Field κ] (r : m.A V ⊤ →+* κ) (δ : Fin T.n → T.G), w583508 r →
      (∀ j, v261831 ⟨V, h⟩ 𝔱 (M * d) (ρ.e (ρ.J (j.cast o.can.2), 1)) (o.mat (δ j))) → ∃ s Φ φ, w889322 p r x s δ Φ φ ∧
        ∀ j l, (List.ofFn φ).prod (r (w470140 m V j) / r (w470140 m V l)) = (r (w470140 m V j) / r (w470140 m V l)) ^ p)
def w348219 : Prop := w536639 → w211167 → w913123 → w250404 → w600981 → w925875 → w375998 → w162231 → w978167 → w719686 → w790561

end w581521.v169275
