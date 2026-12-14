import P.M31849
import P.M11375

open w399838.X
set_option autoImplicit false
noncomputable section
namespace w581521.w926680
open Matrix Complex MvPolynomial
open W hiding v782114 w356848 w076074 w926431 w158966 w024916 w925012 w867876 w644116 w873392 w999565 w303248 w366903 w727806 w200049 w250165 w822722 w025473
open w964983 (w488775 v930430)
def T.w926431 [w399838.T.Sc] [w399838.T.v686540 w063846] (S : w911996) : Prop := ∀ D₀, v782114 D₀ → ∀ n, w399838.T.w213904 (w399838.T.w632472.v873474 (w399838.T.w943200 D₀) (w399838.T.w943200 n)) (w399838.T.v836415 1) w399838.T.w943200 fun c : ℕ => ∃ (r : w063846 → ℕ → ℕ)
  (z : ∀ D M, w295602 D.n ℝ → Fin (r D M) → ℂ), ∀ D ι X M, v699051 D → D.n ≤ n → w748115 D₀ D ι X X → 0 < M → 3 ∣ M → M ≤ X →
  (∃ w, v200799 D M w (z D M) ((X + 2) ^ c) ∧ w381933 D M w ((S.C D).θ M) (z D M)) ∧
  (∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, w289150 D (z D M) Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇) ∧
  ∀ D' ι' M', v699051 D' → w748115 D₀ D' ι' X X → 0 < M' → 3 ∣ M' → M' ≤ X → ∃ w w' : ℕ, 0 < w ∧ 0 < w' ∧ w + w' ≤ (X + 2) ^ c ∧
    ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧ w134706 ((X + Real.log N + 2) ^ c) d ∧ ∀ α, w748115 D' D α N X → (∀ i k, (α i k).den ∣ N) →
      ∃ j, D'.w750543 j ∧ v033979 D'.X ((X + Real.log N + 2) ^ c) d w w' (fun y => j y • z D M (w039537 α y)) (z D' M')
end w581521.w926680
end
set_option autoImplicit false
noncomputable section
namespace w581521.w209888
open Matrix Complex NumberField Filter Topology
open w692049 (w793557 w277309 w962158 Eqv v080436 v166931 v155653)
open W (w039537 w748115 v699051)
open w926680 (v782114 w871141)
open E hiding w248785 w258227 w007594 w209483 w009005 Ext w190504 w564473 w939202 w481746 w169808 w771037 w238084 w265044 w689164 v405171
open Top (w976102 w488272)
def T.w811879 [w399838.T.Sc] [w399838.T.v686540 w063846] : Prop := ∀ D D' : w063846, v782114 D → w399838.T.w213904 (w399838.T.w632472.v873474 (w399838.T.w943200 D) (w399838.T.w943200 D')) (w399838.T.v836415 8) w399838.T.w943200 fun n : ℕ => ∀ j : ℕ, w399838.T.w213904 (w399838.T.w632472.v873474 (w399838.T.w632472.v873474 (w399838.T.w943200 D) (w399838.T.w943200 D')) (w399838.T.w943200 j)) (w399838.T.v836415 8) w399838.T.w943200 fun c : ℕ => ∀ y y' U U' t (B : ℕ) β e e' ψ (P : Polynomial ℚ),
  w997872 D y U t B → w767836 D' U' y' → (∃ N ≤ B, D'.v699124 (v657442 D' U') N) → v033979 ψ U U' β e e' → ∃ (K : w870640) (_ : NumberField K),
  Module.finrank ℚ K ≤ n ∧ ∀ p (E : ℕ) x 𝔱 δ, p.Prime → minpoly ℚ δ = P → v261831 D y U t E x 𝔱 δ → w420888 ψ p E δ →
    (discr K).natAbs ≤ (B + E + 2) ^ c ∧ ∀ p' x' w123008 δ' N, p'.Prime → p ≠ p' → (p * p').Coprime 3 → v261831 D y U t E x' w123008 δ' →
    w420888 ψ p' E δ' → w346320 D K e w123008 → IsLeast {N | w599269 ψ (p * p') N} N → N ≤ (B + E + p + p' + 2) ^ c ∨
      ∃ (D₁ : w063846) (Γ : _) (M : ℕ) (A : Finset (w271790 D D₁)) (𝒢 : _) (Y d R : ℕ), w460300 Γ M A n Y ∧ w397177 Γ M A 𝒢 ∧
        M.Coprime (p * p') ∧ M ≤ N ^ c ∧
        B + E + p + p' ≤ Y ∧ d * Y ^ j < R ∧ v523025 D₁ Γ {b | ∃ α ∈ A, b = w039537 α x} d ∧ w934757 Γ M A p p' E Y R x' ∧
        ∀ (G : Type) [Group G] ρ ρ', v208099 D (G := G) ρ → ((∀ g, w570455 𝔱 (ρ g)) ∨ (∀ g, w570455 w123008 (ρ g)) ∨ (v208099 D' ρ' ∧
          ∀ g, v743419 (ρ g) U U ∧ w570455 (w525304 D U t) (ρ g) ∧ w234091.w693517 (ρ g) (ρ' g) U β β)) →
          ∃ G₁ : Subgroup G, G₁.index ≠ 0 ∧ G₁.index ≤ Y ∧ ∀ g ∈ G₁, (ρ g (M ^ 3)).map (Int.cast : ℤ → ZMod (M ^ 3)) ∈ 𝒢
end w581521.w209888
end
set_option autoImplicit false
noncomputable section
namespace w581521.w209888
open Matrix Complex MvPolynomial
open w692049 (w277309 w962158 Eqv)
open W (w039537 w748115 v699051 v200799 w134706 v413262)
open w926680 (v782114 w871141)
open E (w870640 w202300 w290982 w424432)
open w234091 (w591806)
def T.w711653 [w399838.T.Sc] : Prop := ∀ n s, w399838.T.w213904 (w399838.T.w632472.v873474 (w399838.T.w943200 n) (w399838.T.w943200 s)) (w399838.T.v836415 1) w399838.T.w943200 fun c : ℕ => ∀ (D : w063846) w r (z : _ → Fin r → ℂ) (Δ N M m : ℕ) (x : Fin m → _) (δ : Fin m → Fin s → w427199 D.n ℚ),
  D.n ≤ n → v200799 D 3 w z Δ → 0 < M → 3 * N ^ 2 ∣ M → (∀ i, x i ∈ D.X ∧ ∀ j, D.Hom D (δ i j) ∧ w962158 N (δ i j) ∧ w039537 (δ i j) (x i) = x i) →
  (Function.Injective fun i => w059429 (D.w499190 M) (D.v460018 (w647417 (δ i)) (x i))) →
  ∃ d : Fin m → ℕ, ∑ i, d i ≤ (Δ + M + 2) ^ c ∧ ∀ i, D.w668408 (w647417 (δ i)) (x i) ∧ w407988 D (D.w499190 M) (w647417 (δ i)) (x i) (d i)
def T.w220970 [w399838.T.Sc] [w399838.T.v686540 w063846] : Prop := ∀ D : w063846, w399838.T.w213904 (w399838.T.w943200 D) (w399838.T.v836415 1) w399838.T.w943200 fun c : ℕ => ∀ x ∈ D.X, ∀ (a : w295602 D.n ℤ) (B : ℕ), w234091.w776185 D x (w684624 a) →
  ((∀ i, |a i| ≤ B) → ∃ G q m, w656009 D a ((B + 2) ^ c) G q m) ∧ (|a ⬝ᵥ w825663 D.L ℤ *ᵥ a| ≤ B → ∃ δ N, N ≤ (B + 2) ^ c ∧ D.Hom D δ ∧ w962158 N δ ∧
    δ ∈ Algebra.adjoin ℚ {ad D.L ℚ (w684624 a)} ∧ ∀ b, δ *ᵥ b = b ↔ ad D.L ℚ (w684624 a) *ᵥ b = 0)
end w581521.w209888
end
set_option autoImplicit false
noncomputable section
namespace w581521.w608183
open Matrix
open L (w954675)
def T.w046856 [w399838.T.Sc] (𝔨 : ℕ) (P : ℕ → ℕ → ∀ {n : ℕ} (_ : w148367 n) {K : Type} [Field K] [CharZero K], Val K → ℝ → Prop) : Prop :=
  ∀ c, w399838.T.w213904 (w399838.T.w943200 c) 𝔨 w399838.T.w943200 fun C : ℕ => ∀ n (L : w148367 n) (K : Type) [Field K] [CharZero K] (v : Val K) (b : ℝ), v364617 L v c b → P c C L v b
def T.w681509 [w399838.T.Sc] : Prop := T.w046856 (w399838.T.v836415 1) fun c C n L K _ _ v b => ∀ h, w873665 L c h → v080436 v b h → ∀ S : Set ℤ, ∃ π ∈ Algebra.adjoin ℚ {ad L K h},
  w779333 v (b ^ C) π ∧ ∀ i, ∀ y ∈ wt L h i, (i ∈ S → π *ᵥ y = y) ∧ (i ∉ S → π *ᵥ y = (0 : w295602 n K))
def T.w643235 [w399838.T.Sc] : Prop := T.w046856 (w399838.T.v836415 1) fun _ C n L K _ _ v b => w896646 L K ≤ G L K ∧ (∀ y g (k : GL (Fin n) K), w213904 L y g → w954675 L k.1 → w213904 L (k.1 *ᵥ y) (k * g * k⁻¹)) ∧
  ∀ y, IsNilpotent (ad L K y) → ∃ g, w213904 L y g ∧ w213904 L (-y) g⁻¹ ∧ ∀ r, 0 ≤ r → r ≤ b → v080436 v r y → w779333 v (b ^ C * r) (g.1 - 1)
def T.w981869 [w399838.T.Sc] : Prop := T.w046856 (w399838.T.v836415 2) fun c C _ L K _ _ v b => ∀ V h r, w873665 L c h → v080436 v b h → Lie.Sub L V → h ∈ V → 0 ≤ r → r ≤ b →
  (∀ m ∈ V ⊓ lo L (-h) (-1), v080436 v r m → ∃ u, w265173 L v c V h (b ^ C * r) u ∧ u.1 *ᵥ h = h + m) ∧
  ∀ u, w265173 L v c V h r u → u ∈ w896646 L K ∧ w779333 v (b ^ C * r) (u.1 - 1) ∧ w265173 L v c V h r u⁻¹ ∧ V.map u.1.mulVecLin = V ∧
    (∀ i, ∀ y ∈ lo L (-h) i, u.1 *ᵥ y - y ∈ lo L (-h) (i - 1)) ∧ ∀ r' u', w265173 L v c V h r' u' → u.1 *ᵥ h = u'.1 *ᵥ h → u = u'
def T.w350316 [w399838.T.Sc] : Prop := T.w046856 (w399838.T.v836415 3) fun c C n L K _ _ v b => ∀ V h r (Q : ℤ → Submodule K (w295602 n K)) (I : Set ℤ), w873665 L c h → v080436 v b h →
  Lie.Sub L V → h ∈ V → 0 ≤ r → b ^ C * r < 1 → 0 ∈ I → (∀ i ∈ I, Q i ≤ V ∧ (∀ x ∈ Q 0, ∀ y ∈ Q i, ad L K x *ᵥ y ∈ Q i) ∧
    w623087 v r (Q i) (lo L h i) ∧ Module.finrank K ↥(V ⊓ lo L h i) ≤ Module.finrank K (Q i)) →
  ∃ u, w265173 L v c V h (b ^ C * r) u ∧ ∀ i ∈ I, (V ⊓ lo L h i).map u.1.mulVecLin = Q i
def T.w920562 [w399838.T.Sc] : Prop := T.w046856 (w399838.T.v836415 4) fun c C _ L K _ _ v b => ∀ V h h' r s, w873665 L c h → v080436 v b h → Lie.Sub L V → h ∈ V → 0 ≤ r → r ≤ s → s ≤ b →
  ((∀ a ∈ V, (∀ y ∈ V, ad L K a *ᵥ y = 0) → a = 0) → w873665 L c h' → h' ∈ V → v080436 v s (h' - h) → b ^ C * r < 1 →
    (∀ i, w623087 v r (V ⊓ lo L h' i) (lo L h i) ∧ Module.finrank K ↥(V ⊓ lo L h i) ≤ Module.finrank K ↥(V ⊓ lo L h' i)) →
    ∃ u u', w265173 L v c V h (b ^ C * r) u ∧ w265173 L v c V (-h) (b ^ C * s) u' ∧ h' = (u * u').1 *ᵥ h) ∧
  ∀ u u', w265173 L v c V h r u → w265173 L v c V (-h) s u' → h' = (u * u').1 *ᵥ h →
    ∀ i, w623087 v (b ^ C * r) (lo L h' i) (lo L h i) ∧ w623087 v (b ^ C * r) (lo L h i) (lo L h' i)
def T.w095298 [w399838.T.Sc] (𝔨 : ℕ) (P : ℕ → ℕ → ∀ {n : ℕ} {L : w148367 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : w872068 n l},
    w449706 L l c a β B δ w t → Prop) : Prop := ∀ c, w399838.T.w213904 (w399838.T.w943200 c) 𝔨 w399838.T.w943200 fun C₀ : ℕ => ∀ C, C₀ ≤ C → w399838.T.w213904 (w399838.T.w632472.v873474 (w399838.T.w943200 c) (w399838.T.w943200 C)) 𝔨 w399838.T.w943200 fun C' : ℕ => ∀ n (L : w148367 n) (l : ℕ) [Fact l.Prime] a β B δ w t
  (d : w449706 L l c a β B δ w t), P C C' d
def T.w024916 [w399838.T.Sc] : Prop := T.w095298 (w399838.T.v836415 5) fun C _ _ L l _ c _ β _ δ w t d => ∀ k ∈ d.P C, ∃ m ∈ w513889 L l ⊓ v888293 {δ.1, w.1}, ∃ u,
  w265173 L (w972854 l) c (LinearMap.range d.e.mulVecLin) (-d.h) (l ^ (C / 2 * β))⁻¹ u ∧ (m * u * t)⁻¹ * (k * t) ∈ d.K'
def T.w179579 [w399838.T.Sc] : Prop := T.w095298 (w399838.T.v836415 6) fun C C' _ L l _ _ a β B δ w t d => ¬ B → ∃ J, w856118 L d.K' (d.P C) δ w t d.e (2 * a + C' * β) 1 J ∧
  l ^ a ≤ l ^ (C' * β) * J
def T.w700140 [w399838.T.Sc] : Prop := T.w095298 (w399838.T.v836415 2) fun _ _ _ L l _ _ _ _ B δ w t _ => B → t ∈ w896646 L ℚ_[l] ∧ ∃ s ∈ G L ℚ_[l] ⊓ v888293 {δ.1, w.1}, s * t * s⁻¹ = t⁻¹
def T.w851379 [w399838.T.Sc] : Prop := T.w095298 (w399838.T.v836415 5) fun C C' _ L l _ _ _ β B _ _ t d => B → ∀ k ∈ d.P C, ∀ g ∈ G L ℚ_[l], g.1 * d.e = d.e →
  t⁻¹ * g * k * t ∈ w513889 L l → w488775 (w972854 l) (l ^ (C' * β)) (t⁻¹ * k * t)
def T.w296086 [w399838.T.Sc] : Prop := T.w095298 (w399838.T.v836415 2) fun C C' n L l _ c a β B δ w t d => B → ∀ u,
  w265173 L (w972854 l) c (LinearMap.range d.e.mulVecLin) (-d.h) (l ^ (C / 2 * β))⁻¹ u →
  let S := G L ℚ_[l] ⊓ v888293 {δ.1, w.1} ⊓ MulAction.stabilizer (w872068 n l) (↑(u * t) : w872068 n l ⧸ d.K')
  l ^ a ≤ l ^ (C' * β) * (w513889 L l).relIndex S ∧ ∀ s ∈ S, w488775 (w972854 l) (l ^ (C' * β)) (t⁻¹ * s * t)
def T.w641812 [w399838.T.Sc] : Prop := T.w095298 (w399838.T.v836415 6) fun C C' _ L l _ _ a β B δ w t d => B → ∃ I J, w856118 L d.K' (d.P C) δ w t d.e (2 * a + C' * β) I J ∧
  I * l ^ a ≤ l ^ (C' * β) * J
def T.w792789 [w399838.T.Sc] : Prop := T.w095298 (w399838.T.v836415 2) fun C C' _ L l _ _ a β _ _ _ t d => ∀ k ∈ d.P C, (∀ k' ∈ d.P C, ∀ κ ∈ d.K', let g := (k * t) * κ * (k' * t)⁻¹
    w488775 (w972854 l) (l ^ (4 * a + C' * β)) g ∧ w779333 (w972854 l) (l ^ (C' * β)) (g.1 * (1 - d.e₁)) ∧ ∀ y ∈ lo L d.h' 0, v080436 (w972854 l) 1 y →
      ∃ y' ∈ lo L d.h' 0, v080436 (w972854 l) (l ^ (C' * β) / l ^ a) (g.1 *ᵥ y - y')) ∧
  ∀ y, ad L ℚ_[l] y * d.e = 0 → v080436 (w972854 l) 1 ((k * t)⁻¹.1 *ᵥ y) → v080436 (w972854 l) (l ^ (C' * β)) (d.t₀⁻¹.1 *ᵥ y)
end w581521.w608183
end
set_option autoImplicit false
noncomputable section
namespace w581521.w608183
open Matrix NumberField
open L (w954675)
open w692049 (w962158)
open E (w870640 w767836)
open w209888 (w914793 w997872 w107230 v261831 v033979 w420888 v657442 w525304)
open w926680 (w871141)
open W (v699051)
def T.w335149 [w399838.T.Sc] (𝔨 : ℕ) (P : ℕ → ℕ → ∀ {n n' : ℕ} {L : w148367 n} (_ : w148367 n') {K : Type} [Field K] [CharZero K] {T T' : Submodule K (w295602 n K)},
    w288919 L T → w288919 L T' → Val K → ℝ → w427199 n K → Matrix (Fin n') (Fin n) K → Prop) : Prop := ∀ n n', w399838.T.w213904 (w399838.T.w632472.v873474 (w399838.T.w943200 n) (w399838.T.w943200 n')) 𝔨 w399838.T.w943200 fun c₀ : ℕ => ∀ c, c₀ ≤ c → w399838.T.w213904 (w399838.T.w632472.v873474 (w399838.T.w632472.v873474 (w399838.T.w943200 n) (w399838.T.w943200 n')) (w399838.T.w943200 c)) 𝔨 w399838.T.w943200 fun C : ℕ =>
  ∀ (L : w148367 n) (L' : w148367 n') (K : Type) [Field K] [CharZero K] T T' (R : w288919 L T) (R' : w288919 L T') (v : Val K) b e e' ψ,
    w544874 L' R v R' c b e e' ψ → P c C L' R R' v b e ψ
def T.w641763 [w399838.T.Sc] : Prop := T.w335149 (w399838.T.v836415 1) fun c C _ _ L _ _ _ _ T _ R _ v b e ψ => R.w892023 v e ψ (b ^ C) ∧ R.w892023 v e e (b ^ C) ∧
  ∀ a ∈ T, w873665 L c a → v080436 v (b ^ C) a
def T.w703898 [w399838.T.Sc] : Prop := T.w335149 (w399838.T.v836415 4) fun c C _ _ L _ _ _ _ T T' _ _ v b e ψ => ∀ i j, b ^ C < v.ν (ψ i j) → ∃ a r, w565168 L v c e ψ T a ∧ 0 < r ∧
  r ^ c * v.ν (ψ i j) ≤ b ^ C ∧ let V := LinearMap.range e.mulVecLin
  let Q := fun a' => ∃ u u', w265173 L v c V a r u ∧ w265173 L v c V (-a) (b ^ C) u' ∧ a' = (u * u').1 *ᵥ a
  (∃ a' ∈ T', Q a') ∧ ∀ 𝒜, Is L v e ψ 𝒜 → ∀ g ∈ 𝒜, Q (g.1 *ᵥ a)
def T.w390190 [w399838.T.Sc] : Prop := ∀ n, w399838.T.w213904 (w399838.T.w943200 n) (w399838.T.v836415 1) w399838.T.w943200 fun c₀ : ℕ => ∀ c, c₀ ≤ c → ∀ (L : w148367 n) (K : Type) [Field K] [CharZero K] T (R : w288919 L T) (e : w427199 n K) μ a,
  (w825663 L K).det ≠ 0 → w943200 L e → R.w812906 e → μ ∈ T → w873665 L 1 μ → e *ᵥ μ ≠ 0 → a ∈ T → a ≠ 0 → e *ᵥ a = a → w873665 L c a →
  ∃ h x E F B, w418446 R T c e μ h x E F h B ∧ ∀ i, ∀ y ∈ wt L a i, e *ᵥ y = y → (i = 0 → y ∈ wt L h 0) ∧ (i ≤ 0 → y ∈ lo L h 0)
def T.w316072 [w399838.T.Sc] : Prop := T.w335149 (w399838.T.v836415 5) fun c C _ _ L _ _ _ _ T T' R _ v b e ψ => ∀ μ ∈ T, w873665 L 1 μ → e *ᵥ μ ≠ 0 → ∀ i j, b ^ C < v.ν (ψ i j) →
  ∃ h x E F hw B r, w418446 R T' c e μ h x E F hw B ∧ 0 < r ∧ r ^ c * v.ν (ψ i j) ≤ b ^ C ∧ w588642 L v T c e ψ h hw r
def T.w815190 [w399838.T.Sc] : Prop := ∀ d, w399838.T.w213904 (w399838.T.w943200 d) (w399838.T.v836415 1) w399838.T.w943200 fun c : ℕ => ∀ (F : w870640) [NumberField F] (N : ℕ), Module.finrank ℚ F ≤ d → 0 < N →
  {χ : ℂ | χ ∈ F ∧ IsIntegral ℤ (N * χ) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ χ‖ = 1}.encard ≤ (c * N.divisors.card ^ c : ℕ)
def T.w919769 [w399838.T.Sc] : Prop := w399838.T.w213904 .top (w399838.T.v836415 1) w399838.T.w943200 fun c : ℕ => ∀ f, w399838.T.w213904 (w399838.T.w943200 f) (w399838.T.v836415 1) w399838.T.w943200 fun H : ℕ => ∃ F : w870640, w892023 H F ∧ FiniteDimensional ℚ F ∧ f ≤ Module.finrank ℚ F ∧
  (∀ z ∈ F, ∀ σ : ℂ ≃+* ℂ, σ z ∈ F ∧ star z = z) ∧ ∀ (l : ℕ) [Fact l.Prime] (v : v921748 l), ∃ s : Finset (ℂ ≃+* ℂ), s.card ≤ c ∧
    ∀ σ, v.v821721 σ → ∃ τ ∈ s, w822690 F σ τ
def T.w164138 [w399838.T.Sc] : Prop := ∀ d, w399838.T.w213904 (w399838.T.w943200 d) (w399838.T.v836415 1) w399838.T.w943200 fun c : ℕ => ∀ (F K : w870640) [NumberField F] [NumberField K] (S : Set ℂ) (H : ℕ), Module.finrank ℚ F ≤ d →
  F = IntermediateField.adjoin ℚ S → K ≤ F → (∀ z ∈ S, IsIntegral ℤ z ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ H) → (discr K).natAbs ≤ (H + 2) ^ c
def T.w447711 [w399838.T.Sc] : Prop := ∀ d, w399838.T.w213904 (w399838.T.w943200 d) (w399838.T.v836415 1) w399838.T.w943200 fun c : ℕ => ∀ (F : w870640) [NumberField F] (q : ℕ) (𝓛 : Finset Nat.Primes) (a : Nat.Primes → ℕ)
  (v : ∀ l : Nat.Primes, v921748 l), Module.finrank ℚ F ≤ d → 0 < q → (∀ l ∈ 𝓛, ¬ l.1 ∣ q) → ∃ (π : ℂ) (m : ℕ), π ∈ F ∧ 0 < m ∧
    m ≤ (q + (discr F).natAbs + 2) ^ c ∧ m.Coprime q ∧ IsIntegral ℤ ((π - 1) / q) ∧ ∀ l (σ : ℂ ≃+* ℂ) (k : ℕ),
      (k = a l ∧ l ∈ 𝓛 ∧ ∃ ρ, (v l).v821721 ρ ∧ w822690 F σ ρ) ∨ (k = 0 ∧ ¬ (l ∈ 𝓛 ∧ ∃ ρ, (v l).v821721 ρ ∧ w822690 F σ ρ)) →
        (v l).ν m ≤ (v l).ν (σ π) * l.1 ^ k ∧ (v l).ν (σ π) * l.1 ^ k ≤ 1
def T.w749718 [w399838.T.Sc] : Prop := ∀ k : ℕ, w399838.T.w213904 (w399838.T.w943200 k) (w399838.T.v836415 1) w399838.T.w943200 fun c : ℕ => ∀ N : ℕ, 0 < N → N.divisors.card ^ k ≤ c * N ∧ 2 ^ N.primeFactors.card ≤ N.divisors.card
def T.w096297 [w399838.T.Sc] [w399838.T.v686540 w063846] : Prop := ∀ D : w063846, v699051 D → w399838.T.w213904 (w399838.T.w943200 D) (w399838.T.v836415 1) w399838.T.w943200 fun c : ℕ => ∀ y U t (E : ℕ) x 𝔱 δ, v261831 D y U t E x 𝔱 δ → ∃ (R : w288919 D.L (v015092 𝔱)) (q : ℕ),
  q ≤ (E + 2) ^ c ∧ w816339 x δ R (.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)) q ∧ (minpoly ℚ δ).natDegree ≤ D.n ∧
    ∀ χ ∈ (minpoly ℚ δ).rootSet ℂ, IsIntegral ℤ (q * χ) ∧ ‖χ‖ = 1
def T.w288868 [w399838.T.Sc] [w399838.T.v686540 w063846] : Prop := ∀ D : w063846, w399838.T.w213904 (w399838.T.w943200 D) (w399838.T.v836415 2) w399838.T.w943200 fun c : ℕ => ∀ y U t (B E q : ℕ) e x 𝔱 δ (R : w288919 D.L (v015092 𝔱)) F, w997872 D y U t B → w107230 D U e →
  v261831 D y U t E x 𝔱 δ → w816339 x δ R F q → R.w812906 e ∧ w650035 F e ∧ e.map star = e ∧ ∃ ε μ w q', q' ≤ (B + q + 2) ^ c ∧ w227138 D U 𝔱 t e ε μ w q'
def T.w600981 [w399838.T.Sc] [w399838.T.v686540 w063846] : Prop := ∀ D D' : w063846, w399838.T.w213904 (w399838.T.w632472.v873474 (w399838.T.w943200 D) (w399838.T.w943200 D')) (w399838.T.v836415 1) w399838.T.w943200 fun c : ℕ => w399838.T.w213904 (w399838.T.w943200 D') (w399838.T.v836415 1) w399838.T.w943200 fun H : ℕ => ∃ F₀ : w870640, w892023 H F₀ ∧ FiniteDimensional ℚ F₀ ∧ (∀ z ∈ F₀, ∀ σ : ℂ ≃+* ℂ, σ z ∈ F₀ ∧ star z = z) ∧
  ∀ y y' U U' β e e' ψ (N N' : ℕ), D.v970510 U y → D'.v970510 U' y' → v033979 ψ U U' β e e' → D.v699124 (v657442 D U) N → D'.v699124 (v657442 D' U') N' →
    v071449 D.L D'.L e e' ψ ∧ (∀ σ : ℂ ≃+* ℂ, w822690 F₀ σ (.refl ℂ) → e.map σ = e → ψ.map σ = ψ) ∧ ∀ T (R : w288919 D.L T), R.w812906 e →
      0 < c ∧ w789840 (c * N ^ 2) e ∧ w789840 (c * N' ^ 2) e'
end w581521.w608183
end
set_option autoImplicit false
noncomputable section
namespace w581521.w608183
open Matrix NumberField
open L (w954675 w178655)
open w692049 (w962158)
open E (w870640 w767836)
open w209888 (w914793 w997872 w107230 v261831 v033979 w420888 v657442 w525304 w599269 w346320 v208099 w570455 w816164 v523025 w934757 w397177 w460300 w271790)
open w926680 (w871141 w770535 v782114)
open W (v699051 w748115 w039537 v200799 w093127)
def T.w307487 [w399838.T.Sc] : Prop := ∀ n, w399838.T.w213904 (w399838.T.w943200 n) (w399838.T.v836415 2) w399838.T.w943200 fun c : ℕ => ∀ (D : w063846) k r (z : _ → Fin r → ℂ) (Δ N M I : ℕ) Γ (𝒢 : w476069 D.n × w476069 D.n → Set (w476069 D.n)), D.n ≤ n →
  v200799 D 3 k z Δ → w816164 D Γ M → (∀ δ, (∀ g ∈ 𝒢 δ, g ∈ Q D ∧ δ.1 ≠ 1 ∧ (∀ a ∈ [δ.1, δ.2], a ∈ Q D ∧ w962158 N a.1) ∧
          ∀ γ ∈ (D.w499190 3).map w858857, γ * g ∈ 𝒢 (γ * δ.1 * γ⁻¹, γ * δ.2 * γ⁻¹)) ∧
    ∃ s : Finset (w476069 D.n), s.card ≤ I ∧ ∀ g ∈ 𝒢 δ, ∃ a ∈ s, a⁻¹ * g ∈ Γ.map w858857) →
  v523025 D Γ {y | ∃ δ, ∃ g ∈ 𝒢 δ, ∃ x ∈ D.X, w039537 δ.1.1 x = x ∧ w039537 δ.2.1 x = x ∧ y = w039537 g⁻¹.1 x} (I * (Δ + N + 2) ^ c)
def T.w790667 [w399838.T.Sc] : Prop := ∀ n, w399838.T.w213904 (w399838.T.w943200 n) (w399838.T.v836415 3) w399838.T.w943200 fun c : ℕ => ∀ (D : w063846) k r (z : _ → Fin r → ℂ) (Δ N M : ℕ) δ w (g : w837581 D M δ w), D.n ≤ n → v200799 D 3 k z Δ →
  δ ≠ 1 → ∀ x ∈ D.X, (∀ a ∈ [δ, w], a ∈ Q D ∧ w962158 N a.1 ∧ w039537 a.1 x = x) →
  v523025 D g.Γ {y | ∃ q ∈ g.w421579, y = w039537 q⁻¹.1 x} ((∏ l ∈ g.T, g.I l) * (Δ + N + 2) ^ c)
def T.w339430 [w399838.T.Sc] [w399838.T.v686540 w063846] : Prop := ∀ D : w063846, v699051 D → ∀ f, w399838.T.w213904 (w399838.T.w632472.v873474 (w399838.T.w943200 D) (w399838.T.w943200 f)) (w399838.T.v836415 1) w399838.T.w943200 fun c : ℕ => ∀ (F : w870640) [NumberField F] (ε : w427199 D.n ℂ), w062698 F → Module.finrank ℚ F ≤ f → w650035 F ε →
  ε * ε = ε → ε ≠ 0 → ε ∈ w481399 D.L ℂ → (∀ ω ∈ w481399 D.L ℂ, ∃ z : ℂ, ε * ω = z • ε) → ∃ (D₁ : w063846) (q : ℕ), D₁.n ≤ c ∧
    q ≤ ((discr F).natAbs + 2) ^ c ∧ Nonempty (w708367 D D₁ F ε q)
def T.w950166 [w399838.T.Sc] [w399838.T.v686540 w063846] : Prop := ∀ D D' : w063846, v699051 D → w399838.T.w213904 (w399838.T.w632472.v873474 (w399838.T.w943200 D) (w399838.T.w943200 D')) (w399838.T.v836415 3) w399838.T.w943200 fun c₀ : ℕ => ∀ c, c₀ ≤ c → ∀ f, w399838.T.w213904 (w399838.T.w632472.v873474 (w399838.T.w632472.v873474 (w399838.T.w632472.v873474 (w399838.T.w943200 D) (w399838.T.w943200 D')) (w399838.T.w943200 c)) (w399838.T.w943200 f)) (w399838.T.v836415 3) w399838.T.w943200 fun n : ℕ => w399838.T.w213904 (w399838.T.w632472.v873474 (w399838.T.w632472.v873474 (w399838.T.w632472.v873474 (w399838.T.w943200 D) (w399838.T.w943200 D')) (w399838.T.w943200 c)) (w399838.T.w943200 f)) (w399838.T.v836415 3) w399838.T.w943200 fun C : ℕ => ∀ P : Polynomial ℚ, ∃ (K : w870640) (_ : NumberField K),
  Module.finrank ℚ K ≤ n ∧ f ≤ Module.finrank ℚ K ∧ ∀ y U t (E : ℕ) x 𝔱 δ, minpoly ℚ δ = P → v261831 D y U t E x 𝔱 δ →
    (discr K).natAbs ≤ (E + 2) ^ C ∧ ∀ y' U' (B : ℕ) β e e' ψ p p' x' w123008 δ' N, w997872 D y U t B → w767836 D' U' y' →
      (∃ N ≤ B, D'.v699124 (v657442 D' U') N) → v033979 ψ U U' β e e' → p.Prime → p'.Prime → (p * p').Coprime 3 → w420888 ψ p E δ →
      v261831 D y U t E x' w123008 δ' → w420888 ψ p' E δ' → w346320 D K e w123008 → IsLeast {N | w599269 ψ (p * p') N} N →
      ∃ q ≤ (B + E + p + p' + 2) ^ C, Nonempty (w329807 ⟨y, x, x', U, 𝔱, w123008, t, U', β, e, e', ψ, p, p', N, K⟩ c q)
def T.w159674 [w399838.T.Sc] [w399838.T.v686540 w063846] (𝔨 : ℕ) (P : ℕ → ∀ {D D' : w063846} {i : w231743 D D'} {c q : ℕ}, w329807 i c q → Prop) : Prop := ∀ D D' : w063846, w399838.T.w213904 (w399838.T.w632472.v873474 (w399838.T.w943200 D) (w399838.T.w943200 D')) 𝔨 w399838.T.w943200 fun c₀ : ℕ => ∀ c, c₀ ≤ c → w399838.T.w213904 (w399838.T.w632472.v873474 (w399838.T.w632472.v873474 (w399838.T.w943200 D) (w399838.T.w943200 D')) (w399838.T.w943200 c)) 𝔨 w399838.T.w943200 fun C : ℕ =>
  ∀ (i : w231743 D D') q (s : w329807 i c q), P C s
def T.w034446 [w399838.T.Sc] [w399838.T.v686540 w063846] : Prop := T.w159674 (w399838.T.v836415 6) fun C _ _ i _ q s => i.N ≤ q ^ C ∨ ∃ τ : w445784 s, i.N ≤ (q * τ.N) ^ C
def T.w868753 [w399838.T.Sc] : Prop := ∀ c₁, w399838.T.w213904 (w399838.T.w943200 c₁) (w399838.T.v836415 1) w399838.T.w943200 fun C : ℕ => ∀ (D D' D₁ : w063846) (i : w231743 D D') c q q₁ (s : w329807 i c q) (τ : w445784 s) (b : w708367 D D₁ i.F s.ε q₁) δ w δ₀,
  q * (2 * c₁).factorial * (w825663 D₁.L ℤ).det.natAbs ∣ q₁ → D₁.n + c ≤ c₁ → b.w938593 w s.w.1 → b.w938593 δ δ₀ → v405338 D.L τ.h s.u δ₀ →
  ∀ l ∈ τ.𝓛, ∀ β, C * q₁.factorization l ≤ β → (∀ ρ, (τ.v l).v821721 ρ → w822690 i.F ρ (.refl ℂ) → w822690 s.L ρ (.refl ℂ)) ∧
    ∃ (t₀ : _) (d : w449706 D₁.L l c₁ (τ.a l) β τ.B (w733344 l δ) (w733344 l w) t₀), d.t₀ = t₀ ∧ b.w528174 (τ.v l) s.L i.e τ.h τ.x d.e₁ d.e d.h d.h' d.x
def T.w794137 [w399838.T.Sc] : Prop := ∀ c₁, w399838.T.w213904 (w399838.T.w943200 c₁) (w399838.T.v836415 2) w399838.T.w943200 fun C : ℕ => ∀ (D D' D₁ : w063846) (i : w231743 D D') c q q₁ (s : w329807 i c q) (τ : w445784 s) (b : w708367 D D₁ i.F s.ε q₁), q ∣ q₁ →
  D₁.n + c ≤ c₁ → Module.finrank ℚ i.F ≤ c₁ → (∀ l ∈ τ.𝓛, ∀ ρ, (τ.v l).v821721 ρ → w822690 i.F ρ (.refl ℂ) → w822690 s.L ρ (.refl ℂ)) →
  ∃ (δ w t : w476069 D₁.n) (δ₀ : _) (m : ℕ), δ ≠ 1 ∧ b.w938593 w s.w.1 ∧ b.w938593 δ δ₀ ∧ v405338 D.L τ.h s.u δ₀ ∧ 0 < m ∧ m ≤ (q₁ + 2) ^ C ∧
    (∀ a ∈ [δ, w], a ∈ Q D₁ ∧ w962158 (q₁ ^ C) a.1 ∧ w039537 a.1 (w039537 (w622489 ℚ b.ι) i.x) = w039537 (w622489 ℚ b.ι) i.x) ∧ t ∈ Q D₁ ⊓ v888293 {δ.1, w.1} ∧
    ∀ l : w682678, (l.1 ∣ i.p * i.p' → w488775 (w972854 l) 1 (w733344 l t)) ∧ (l ∉ τ.𝓛 → w488775 (w972854 l) ‖((q₁ * m : ℕ) : ℚ_[l]) ^ C‖⁻¹ (w733344 l t)) ∧ (l ∈ τ.𝓛 →
      w488775 (w972854 l) (‖((q₁ * m : ℕ) : ℚ_[l]) ^ C‖⁻¹ * l.1 ^ (2 * τ.a l)) (w733344 l t) ∧ ∀ β t₀ (d : w449706 D₁.L l c₁ (τ.a l) β τ.B (w733344 l δ) (w733344 l w) t₀),
        b.w528174 (τ.v l) s.L i.e τ.h τ.x d.e₁ d.e d.h d.h' d.x → w488775 (w972854 l) ‖((q₁ * m : ℕ) : ℚ_[l]) ^ C‖⁻¹ (d.t₀⁻¹ * w733344 l t))
def T.w541794 [w399838.T.Sc] [w399838.T.v686540 w063846] : Prop := ∀ D D' : w063846, ∀ c f, w399838.T.w213904 (w399838.T.w632472.v873474 (w399838.T.w632472.v873474 (w399838.T.w943200 D) (w399838.T.w943200 c)) (w399838.T.w943200 f)) (w399838.T.v836415 7) w399838.T.w943200 fun c₁ : ℕ => w399838.T.w213904 (w399838.T.w632472.v873474 (w399838.T.w632472.v873474 (w399838.T.w943200 D) (w399838.T.w943200 c)) (w399838.T.w943200 f)) (w399838.T.v836415 7) w399838.T.w943200 fun C₀ : ℕ => ∀ C, C₀ ≤ C → w399838.T.w213904 (w399838.T.w632472.v873474 (w399838.T.w632472.v873474 (w399838.T.w632472.v873474 (w399838.T.w943200 D) (w399838.T.w943200 c)) (w399838.T.w943200 f)) (w399838.T.w943200 C)) (w399838.T.v836415 7) w399838.T.w943200 fun C' : ℕ => ∀ (i : w231743 D D') q (s : w329807 i c q) (τ : w445784 s),
  Module.finrank ℚ i.F ≤ f → ∃ (τ' : w445784 s) (q₁ : ℕ), q₁ ≤ (q + 2) ^ C' ∧ τ.N ≤ q₁ ^ C' * τ'.N ∧ Nonempty (w886229 τ' c₁ C C' q₁)
def T.w189009 [w399838.T.Sc] (𝔨 : ℕ) (x : w399838.T.w632472) (P : ℕ → ∀ {D D' : w063846} {i : w231743 D D'} {c q : ℕ} {s : w329807 i c q} {τ : w445784 s} {c₁ C C' q₁ : ℕ}, w886229 τ c₁ C C' q₁ → Prop) : Prop :=
  ∀ c c₁, w399838.T.w213904 (w399838.T.w632472.v873474 (w399838.T.w632472.v873474 x (w399838.T.w943200 c)) (w399838.T.w943200 c₁)) 𝔨 w399838.T.w943200 fun C₀ : ℕ => ∀ C C', C₀ ≤ C → w399838.T.w213904 (w399838.T.w632472.v873474 (w399838.T.w632472.v873474 (w399838.T.w632472.v873474 (w399838.T.w632472.v873474 x (w399838.T.w943200 c)) (w399838.T.w943200 c₁)) (w399838.T.w943200 C)) (w399838.T.w943200 C')) 𝔨 w399838.T.w943200 fun k : ℕ => ∀ (D D' : w063846) (i : w231743 D D') q (s : w329807 i c q) (τ : w445784 s) q₁ (κ : w886229 τ c₁ C C' q₁), P k κ
end w581521.w608183
end
set_option autoImplicit false
noncomputable section
namespace w581521.w608183
open Matrix NumberField
open L (w954675 w178655)
open w692049 (w962158)
open E (w870640)
open w209888 (w525304 v208099 w570455 w816164 v523025 w934757 w397177 w460300 w518530 w811879)
open w926680 (w871141 w770535)
open W (w039537 w093127)
def T.w518069 [w399838.T.Sc] [w399838.T.v686540 w063846] : Prop := T.w159674 (w399838.T.v836415 1) fun C D _ i _ _ s => ∀ τ : w445784 s, ∀ l ∈ τ.𝓛, ∀ (Γ : Type) [Group Γ] ρ ρ' (ϱ : Γ →* w872068 D.n l), v419327 i ρ ρ' →
  w670450 ρ ϱ → let Γ₁ := (v132881 τ l).comap ((w320304 (τ.v l)).comp ϱ); Γ₁.index ≠ 0 ∧ Γ₁.index ≤ C
def T.w879276 [w399838.T.Sc] : Prop := T.w189009 (w399838.T.v836415 2) .top fun _ D _ _ _ _ _ τ _ C _ q₁ κ => ∀ l ∈ τ.𝓛, ∀ k ∈ w943703 D.L (w972854 l) (l.1 ^ (C * q₁.factorization l))⁻¹,
  w320304 (τ.v l) k ∈ v132881 τ l → ∀ k₁ ∈ G κ.D₁.L ℚ_[l], k₁.1 = κ.b.ext _ k.1 → k₁ ∈ κ.g.P l
def T.w409836 [w399838.T.Sc] : Prop := ∀ C₃ : ℕ, T.w189009 (w399838.T.v836415 3) (w399838.T.w943200 C₃) fun k D _ i _ _ _ τ _ _ _ q₁ κ => ∃ 𝒢, (∀ R : Finset _, ↑R ⊆ κ.g.w421579 →
    (∀ q ∈ κ.g.w421579, ∃ q' ∈ R, q'⁻¹ * q ∈ κ.g.Γ.map w858857) → w397177 κ.g.Γ κ.M (κ.b.v159054 R) 𝒢) ∧
  ∀ (Γ : Type) [Group Γ] ρ, v208099 D ρ → (∀ l ∈ τ.𝓛, ∀ ϱ : Γ →* w872068 D.n l, w670450 ρ ϱ →
      let Γ₁ := (v132881 τ l).comap ((w320304 (τ.v l)).comp ϱ); Γ₁.index ≠ 0 ∧ Γ₁.index ≤ C₃) → ∃ Γ₁ : Subgroup Γ, Γ₁.index ≠ 0 ∧
    Γ₁.index ≤ (q₁ * i.N.divisors.card) ^ k ∧ ∀ g ∈ Γ₁, (ρ g (κ.M ^ 3)).map (Int.cast : ℤ → ZMod (κ.M ^ 3)) ∈ 𝒢
def T.w268837 [w399838.T.Sc] : Prop := ∀ n, w399838.T.w213904 (w399838.T.w943200 n) (w399838.T.v836415 1) w399838.T.w943200 fun c : ℕ => ∀ D : w063846, D.n ≤ n → ∀ y ∈ D.X, ∀ g : w476069 D.n, D.Hom D g.1 →
  (w770535 D y (w039537 g.1 y - y) ≤ 1 → ∀ j ≤ n, v840495 D y (g ^ j) ≤ c) ∧ ∀ Z : ℕ, g ∈ (D.w499190 3).map w858857 →
    (Z + (w825663 D.L ℤ).det.natAbs + 2) ^ c * w770535 D y (w039537 g.1 y - y) < 1 → ∃ a, IsNilpotent (ad D.L ℚ (w684624 a)) ∧
      ad D.L ℚ (w684624 a) ∈ Submodule.span ℚ {A | ∃ j ≤ n, A = (g ^ j).1} ∧ Z * w770535 D y (w729349 (w684624 a)) < 1 ∧ (a = 0 → g = 1)
def T.w697220 [w399838.T.Sc] : Prop := T.w189009 (w399838.T.v836415 3) .top fun k D _ i _ _ s τ _ _ _ q₁ κ => ∀ q₂ a a', κ.w062698 q₂ a → κ.w062698 q₂ a' → ∀ j, s.R'.z j ∈ lo D.L (-τ.hw) (-1) →
  ∀ l ∈ τ.𝓛, ∀ σ : ℂ ≃+* ℂ, let ξ := (τ.v l).ν (σ (s.R'.π j * κ.b.J' * w871141 (a * a'⁻¹).1 * κ.b.J * (1 - ∑ j, s.R'.π j) * κ.b.J' *
      w871141 (a * a'⁻¹)⁻¹.1 * κ.b.J).trace * q₁ ^ k)
    ξ ≤ l.1 ^ (8 * τ.a l) ∧ ((¬ ∃ ρ, (τ.v l).v821721 ρ ∧ w822690 i.F σ ρ) → ξ ≤ 1 ∧
      (w822690 (s.L ⊔ s.L') σ (.refl ℂ) → ξ ≤ max (τ.r l) (l.1 ^ τ.a l)⁻¹))
def T.w718370 [w399838.T.Sc] : Prop := T.w189009 (w399838.T.v836415 4) .top fun k _ _ i c _ _ τ _ _ _ q₁ κ => 20 * c ^ 6 ≤ Module.finrank ℚ i.F → ∀ (q₂ H : ℕ) a a', κ.w062698 q₂ a → κ.w062698 q₂ a' →
  v840495 κ.D₁ κ.x' (a * a'⁻¹) ≤ H → (q₁ + q₂ + H) ^ k < τ.N → κ.w563048 (a * a'⁻¹).1
def T.w676976 [w399838.T.Sc] : Prop := T.w189009 (w399838.T.v836415 2) .top fun k _ _ i _ _ _ _ _ _ _ _ κ => ∀ N : ℕ, 0 < N →
  {A | ∃ d ∈ Q κ.D₁, w962158 N d.1 ∧ κ.w563048 d.1 ∧ A = w871141 d⁻¹.1 * κ.b.J * i.e}.encard ≤ ((2 * N.divisors.card) ^ k : ℕ)
def T.w250134 [w399838.T.Sc] : Prop := T.w189009 (w399838.T.v836415 3) .top fun k _ _ _ _ _ _ _ _ _ _ q₁ κ => ∀ (q₂ : ℕ) a y y', κ.w062698 q₂ a → y' = a.1 *ᵥ w684624 y →
  IsNilpotent (ad κ.D₁.L ℚ y') → κ.w563048 (ad κ.D₁.L ℚ y') → (q₁ + q₂) ^ k * w770535 κ.D₁ κ.x' (w729349 y') < 1 → y = 0
def T.w830746 [w399838.T.Sc] : Prop := T.w189009 (w399838.T.v836415 5) .top fun k _ _ i c _ _ τ _ _ _ q₁ κ => 20 * c ^ 6 ≤ Module.finrank ℚ i.F → ∀ (E Z r : ℕ) (R R' : Finset _), R' ⊆ R →
  κ.g.v405171 R' → (q₁ + E) ^ k < τ.N → (q₁ + E) ^ k ≤ Z → r * ((q₁ + E) * i.N.divisors.card) ^ k ≤ R'.card →
  w934757 κ.g.Γ κ.M (κ.b.v159054 R) i.p i.p' E Z r i.x'
end w581521.w608183
end
