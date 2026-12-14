import P.M74626
import P.M94191
import P.M57658

set_option autoImplicit false
noncomputable section
namespace w581521.w167885
open Matrix MvPolynomial NumberField Filter Topology w581521.w933418
open w704916 (w544874 w452882 v463352 w915899)
open Subring (inclusion closure)

abbrev w559729 := IntermediateField ℚ ℂ
def v050344 (K : w559729) (σ : ℂ ≃+* ℂ) : Prop := ∀ a ∈ K, σ a = a
def w143928 (M : ℕ) : Prop := 0 < M ∧ 3 ∣ M
def w704268 {D : w063846} (C : D.v410370) (σ : ℂ ≃+* ℂ) (M : ℕ) : Prop := ∃ y y' u, C.w180751 σ y y' u ∧ w217210 M (u M) 1
structure w128585 (D : w063846) (C : D.v410370) (s : v088177) (K : w559729) where
  F : Type
  [w397363 : Field F]
  [alg : Algebra w340002 F]
  L : w295602 D.n ℝ → Subring F
  ev : ∀ y, L y →+* ℂ
  π : w427199 D.n ℚ → F ≃ₐ[w340002] F
  k : ℕ
  ζ : w427199 D.n ℚ → Fin (C.r 3) → F
  κ : 𝓞 K →+* F
  n : ℕ
  i : Fin n → Fin (C.r 3)
  U : Fin n → MvPolynomial (Fin (C.r 3)) (𝓞 K)
  S : Fin n → Subring F
  P : ∀ j, w544874 (S j) s.N s.m
  d : Fin n → Fin s.m → Derivation ℤ F F
  𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)
  E₀ : Matrix (Fin s.N) (Fin D.n) ℂ
  E : Fin n → w295602 D.n ℝ → Matrix (Fin s.N) (Fin D.n) ℂ
  c : Fin n → Fin n → w427199 D.n ℚ → w427199 s.N F
attribute [instance] w128585.w397363 w128585.alg
namespace w128585
variable {D : w063846} {C : D.v410370} {s : v088177} {K : w559729} (W : w128585 D C s K)
def w820043 (y : w295602 D.n ℝ) (a : W.F) (z : ℂ) : Prop := y ∈ D.X ∧ ∃ h : a ∈ W.L y, W.ev y ⟨a, h⟩ = z
def w300491 {S : Subring W.F} (y : w295602 D.n ℝ) (ε : S →+* ℂ) : Prop := ∀ a : S, W.w820043 y a (ε a)
def f (i l : Fin (C.r 3)) : W.F := W.ζ 1 l / W.ζ 1 i
def v080436 (M : ℕ) : Subring W.F := ⨅ γ ∈ D.w499190 M, RingHom.eqLocus (W.π (w277309 γ.1) : W.F →+* W.F) (.id _)
def Z (O : Subring ℂ) (i : Fin (C.r 3)) : Subring W.F := w220534 W.F O ⊔ closure (Set.range (W.f i))
def w473227 (S : Subring W.F) : Subring W.F := (integralClosure S W.F).toSubring
def B (O : Subring ℂ) (M : ℕ) (i : Fin (C.r 3)) : Subring W.F := W.v080436 M ⊓ W.w473227 (W.Z O i)
def h (i : Fin (C.r 3)) (j' : Fin W.n) (α : w427199 D.n ℚ) : W.F := eval₂ W.κ (fun l => W.ζ α l / W.ζ 1 i) (W.U j')
def pS (α : w427199 D.n ℚ) (S : Subring W.F) : Subring W.F := S.map (W.π α : W.F →+* W.F)
def w862183 (O : Subring ℂ) (M : ℕ) : Prop := ∀ j, ∃ l : W.S j ⊔ w220534 W.F O ≤ W.S j ⊔ W.B O M (W.i j), (inclusion l).Etale ∧ (inclusion l).Finite
def w773707 (σ : ℂ ≃+* ℂ) (M : ℕ) (u₀ : w427199 D.n ℤ) (a a' : W.F) : Prop :=
  ∀ y y' u z, C.w180751 σ y y' u → w217210 M (u M) u₀ → W.w820043 y a z → W.w820043 y' a' (σ z)
structure w696799 (σ : ℂ ≃+* ℂ) (u₀ : ℕ → w427199 D.n ℤ) (Ψ : W.F ≃+* W.F) : Prop where
  cs : ∀ c c' : w340002, c'.1 = σ c → Ψ (algebraMap _ _ c) = algebraMap _ _ c'
  fx : ∀ i l, Ψ (W.f i l) = W.f i l
  lv : ∀ M, w143928 M → ∀ a, (Ψ a ∈ W.v080436 M ↔ a ∈ W.v080436 M) ∧ (a ∈ W.v080436 M → W.w773707 σ M (u₀ M) a (Ψ a))
  hk : ∀ d α β x x' u, w940399 D D d α → w940399 D D d β → C.w180751 σ x x' u → w502244 u₀ u α β → ∀ i l, Ψ (W.ζ α l / W.ζ 1 i) = W.ζ β l / W.ζ 1 i
variable {l : ℕ} (H : w692049.w555103 s.N l) (N : ℕ)
structure w706838 : Prop where
  fin : FiniteDimensional ℚ K ∧ C.ζ 3 ∈ K ∧ 0 < N ∧ ∀ (a : 𝓞 K) (c : w340002), c.1 = (a : K) → W.κ a = algebraMap _ _ c
  loc : ∀ y ∈ D.X, (∀ c : w340002, W.w820043 y (algebraMap _ _ c) c) ∧ ∀ a : W.L y, W.ev y a ≠ 0 → a.1⁻¹ ∈ W.L y
  den : ∀ A : Finset W.F, ∃ y ∈ D.X, ∀ a ∈ A, ∃ z, W.w820043 y a z ∧ (z = 0 → a = 0)
  pull : ∀ d α, w940399 D D d α → ∀ y ∈ D.X, ∀ a z, W.w820043 y (W.π α a) z ↔ W.w820043 (v159054 α y) a z
  val : ∀ d α, w940399 D D d α → ∀ i l, W.ζ α l / W.ζ 1 i ∈ W.w473227 (W.Z ⊤ i) ∧ ∀ y ∈ D.X, D.w825404 (v083616 α) y ≠ 0 ∧ (C.θ 3 y i ≠ 0 →
    W.w820043 y (W.ζ α l / W.ζ 1 i) (C.θ 3 (v159054 α y) l / (D.w825404 (v083616 α) y ^ W.k * C.θ 3 y i)) ∧ W.w820043 y (W.f i l) (C.θ 3 y l / C.θ 3 y i))
  w692588 : ∀ d α d' β, w940399 D D d α → w940399 D D d' β → (∀ i l, W.π α (W.ζ β l / W.ζ 1 i) = W.ζ (β * α) l / W.ζ α i) ∧
    ∀ γ ∈ D.w499190 3, W.ζ (w277309 γ.1 * α) = W.ζ α
  w441847 : ∀ a, ∃ M, w143928 M ∧ a ∈ W.v080436 M
  reg : ∀ y ∈ D.X, ∀ i, C.θ 3 y i ≠ 0 ↔ W.ζ 1 i ≠ 0 ∧ W.w473227 (W.Z ⊤ i) ≤ W.L y
  w715738 : ∀ M i (ε : W.B ⊤ M i →+* ℂ), w143928 M → (∀ a (c : w340002), a.1 = algebraMap _ _ c → ε a = c) → W.ζ 1 i ≠ 0 →
    (∃ T ∈ C.𝒯 3, ∀ l ∈ T, ∀ a, a.1 = W.f i l → ε a ≠ 0) → ∃ y, W.w300491 y ε
  sep : ∀ M i (ε : W.B ⊤ M i →+* ℂ) y y', w143928 M → W.ζ 1 i ≠ 0 → W.w300491 y ε → W.w300491 y' ε → ∃ γ ∈ D.w499190 M, y' = v089970 γ y
  free : ∀ γ ∈ D.w499190 3, ∀ y ∈ D.X, v089970 γ y = y → γ = 1
  w225675 : ∀ i, W.B ⊤ 3 i ≤ W.Z ⊤ i
  act : ∀ σ y y' u, v050344 K σ → C.w180751 σ y y' u → ∃ Ψ, W.w696799 σ u Ψ
  w895915 : ∀ M, w143928 M → W.w862183 ⊤ M
  gen : ∀ j, W.S j = closure (Set.range W.κ ∪ Set.range (W.f (W.i j)) ∪ {(N : W.F)⁻¹, (W.h (W.i j) j 1)⁻¹}) ∧ W.h (W.i j) j 1 ≠ 0 ∧
    (∃ e, (W.U j).IsHomogeneous e) ∧ ∃ T ∈ C.𝒯 3, X (W.i j) * ∏ l ∈ T, X l ∣ W.U j
  w511153 : ∀ T ∈ C.𝒯 3, ∀ i, W.ζ 1 i ≠ 0 → ∃ (a n : ℕ) (b : Fin W.n → _),
    (N : W.F) ^ a * (∏ l ∈ T, W.f i l) ^ n = ∑ j, eval₂ W.κ (W.f i) (b j * W.U j)
  w955998 : ∀ M, w143928 M → ∀ a ∈ W.v080436 M, ∃ A : Finset w340002, ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ A, σ c = c) → w704268 C σ M ∧ W.w773707 σ M 1 a a
  w368920 : ∀ j, w957932 (W.P j).t ∧ (W.P j).v364617 ∧ w704916.w265173 s (W.S j) ∧ (∀ b a, ((W.P j).d b a).1 = W.d j b a) ∧
    ∀ κ' : 𝓞 K →+* W.S j, (∀ a, (κ' a).1 = W.κ a) → (eval₂Hom κ' (W.P j).t).Etale
  w657628 : ∀ j (p e : ℕ), p.Prime → 0 < e → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p] (x : W.S j →+* k), (∀ a, x a ^ p ^ e = x a) →
    ∃ (R : Type) (_ : CommRing R) (ι : W.S j →+* R) (g : w427199 s.N R) (y : R →+* k),
      ι.Etale ∧ v463352 (W.P j) W.𝒬 ι g ∧ y.comp ι = x ∧ ∀ r, y r ^ p ^ e = y r
  fr : ∀ j y (ε : W.S j →+* ℂ), W.w300491 y ε → (∃ g, v463352 (W.P j) W.𝒬 ε g) ∧ (∀ g, v463352 (W.P j) W.𝒬 ε g → Frame s y (g * W.E j y) ∧
    ∃ k ∈ w476069.G H ⊤ (⊤ : Subring ℂ), g * W.E j y = k * W.E₀) ∧ ∀ γ ∈ D.w499190 3, W.E j (w581521.v089970 γ y) * γ.1.map (Int.cast : ℤ → ℂ) = W.E j y
  w754461 : ∀ j y (ε₀ : W.S j →+* ℂ) w, W.w300491 y ε₀ → D.w676963 w → w 0 = y → ∃ ε : ℂ → W.S j →+* ℂ, ∀ᶠ z in 𝓝 (0 : ℂ), W.w300491 (w z) (ε z) ∧
    (∀ a, DifferentiableAt ℂ (ε · a) z) ∧ ∀ i k, HasDerivAt (fun z => W.E j (w z) i k)
      (((∑ b, deriv (ε · ((W.P j).t b)) z • ((W.P j).Γ b).map (ε z)) * W.E j (w z)) i k) z
  hk : ∀ j j' d α, w940399 D D d α → (W.P j).v838904 (W.S j).subtype (W.P j') ((W.π α : W.F →+* W.F).comp (W.S j').subtype) (W.d j) (W.c j j' α) ∧
    ∀ y ∈ D.X, W.S j ≤ W.L y → W.S j' ≤ W.L (v159054 α y) → ∃ c₀ : w427199 s.N ℂ, (∀ a b, W.w820043 y (W.c j j' α a b) (c₀ a b)) ∧
      W.E j' (v159054 α y) * v083616 α = c₀ * W.E j y
def w573637 (O : Subring ℂ) (d : ℕ) : Prop := W.w862183 O (3 * d ^ 2) ∧ ∀ α, w940399 D D d α → ∀ i l, W.ζ α l / W.ζ 1 i ∈ W.w473227 (W.Z O i)
def w298189 : Prop := ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ v : v921748 p, ∀ d ∈ w015331 D.n p, W.w573637 v.V.toSubring d
variable {p : ℕ} (v : v921748 p)
structure w022746 : Prop where
  pr : p.Prime ∧ ¬ p ∣ 3 * N ∧ w145145 p v.V ∧ ∀ a ∈ K, a ∈ v.V → ∃ z : ℤ, (a - z) / p ∈ v.V
  w368920 : ∀ M, w143928 M → M.Coprime p → W.w862183 v.V.toSubring M
  iso : ∀ d : ℕ, d.Coprime p → W.w573637 v.V.toSubring d
  w225675 : ∀ i, W.B v.V.toSubring 3 i ≤ W.Z v.V.toSubring i
  w236842 : ∀ d α y, w940399 D D d α → w605271 v C y → w605271 v C (v159054 α y)
  w222038 : ∀ M i, w143928 M → ∀ b ∈ W.B v.V.toSubring M i, ∃ g, w488775 v C M i g ∧ ∀ y ∈ D.X, C.θ 3 y i ≠ 0 → W.w820043 y b (g y)
  w265926 : ∀ M j g, w143928 M → M.Coprime p → w488775 v C M (W.i j) g → ∃ (n : ℕ) (a : Fin n → v.V) (b : Fin n → ↥(W.S j ⊔ W.B v.V.toSubring M (W.i j))),
    ∀ y ε, W.w300491 y ε → g y = ∑ l, a l * ε (b l)
  w711549 : ∀ σ M, w231743 v.V σ → w143928 M → M.Coprime p → ∃ y y' u, C.w180751 σ y y' u ∧ w217210 M (u M) 1 ∧ ∀ Ψ, W.w696799 σ u Ψ → ∀ i,
    ∀ b ∈ W.B v.V.toSubring M i, ∃ n : ℕ, (Ψ b - b) ^ n / p ∈ W.B v.V.toSubring M i
  off : ∀ [Fact p.Prime] σ d α β y y' u u', v050344 K σ → w940399 D D d α → C.w180751 σ y y' u → C.w180751 σ (v159054 α y) (v159054 β y') u' → w502244 u u' α β →
    w846758 v D α → w846758 v D β
  res : ∀ b ∈ v.V, ∃ c : w340002, v.V.valuation (b - c) < 1
def v869863 (S : Subring W.F) (σ : ℂ ≃+* ℂ) : Prop := ∀ c : w340002, algebraMap _ _ c ∈ S → σ c = c
def v522024 (O : Subring ℂ) (M : ℕ) (i : Fin (C.r 3)) (S : Subring W.F) : Prop := w143928 M ∧ S ≤ W.v080436 M ∧ ∃ h ∈ W.v080436 M, h ≠ 0 ∧
  h⁻¹ ∈ W.w473227 (S ⊔ w220534 W.F O) ∧ ∀ a ∈ S, ∃ n, h ^ (n + 1) * a ∈ W.w473227 (W.Z O i)
structure v031281 (V : ValuationSubring ℂ) (M : ℕ) (j : Fin W.n) (S : Subring W.F) : Prop where
  le : W.S j ≤ S
  w368920 : (inclusion le).Etale
  full : W.B V.toSubring M (W.i j) ≤ S ⊔ w220534 W.F V.toSubring
  w955998 : W.v522024 V.toSubring M (W.i j) S
  w609940 : ∀ σ, (W.v869863 S σ → w704268 C σ M) ∧ (W.v869863 S σ ∨ v821721 V σ → ∀ a ∈ S, W.w773707 σ M 1 a a)
abbrev w427383 {R : Type} [CommRing R] (x : R →+* v.V) : R →+* ℂ := v.V.subtype.comp x
structure w704127 (M : ℕ) (R : Type) [CommRing R] where
  j : Fin W.n
  S : Subring W.F
  w797567 : W.v031281 v.V M j S
  w073250 : M.Coprime p
  lam : S →+* R
  g : w427199 s.N R
  w779923 : w265480 p (lam.comp (inclusion w797567.le) ∘ (W.P j).t)
  iso : v463352 (W.P j) W.𝒬 (lam.comp (inclusion w797567.le)) g
  pt : ∃ (x : R →+* v.V) (y : _), W.w300491 y ((w427383 v x).comp lam)
variable {W v} {M M' : ℕ} {R R' : Type} [CommRing R] [CommRing R']
abbrev w704127.φ (δ : W.w704127 v M R) : W.S δ.j →+* R := δ.lam.comp (inclusion δ.w797567.le)
abbrev w704127.w588642 (δ : W.w704127 v M R) (x : R →+* v.V) (y : w295602 D.n ℝ) : Prop := W.w300491 y ((w427383 v x).comp δ.lam)
def w704127.v838904 (δ : W.w704127 v M R) (δ' : W.w704127 v M' R') (α : w427199 D.n ℚ) (η : R' →+* R) : Prop := (∃ d, w940399 D D d α) ∧
  (∀ a : δ'.S, ∃ h : W.π α a ∈ δ.S, η (δ'.lam a) = δ.lam ⟨_, h⟩) ∧ ∀ a b, (W.c δ.j δ'.j α)⁻¹ a b ∈ δ.S ∧ W.c δ.j δ'.j α a b ∈ δ.S
def w704127.w943200 (δ : W.w704127 v M R) (δ' : W.w704127 v M' R') (η : R' →+* R) : Prop := ∃ e : δ'.j = δ.j, δ'.g.map η = δ.g ∧
  ∀ a : W.S δ'.j, η (δ'.φ a) = δ.φ ⟨a.1, e ▸ a.2⟩
variable [Fact p.Prime]
structure v753664 (a : w289150 v C s M) (δ : W.w704127 v M R) (ι : R →+* a.R) : Prop where
  cp : w686899 p ι
  t : ∀ b, a.t b = ι (δ.φ ((W.P δ.j).t b)) ∧ w915899 (W.P δ.j) (ι.comp δ.φ) (δ.g.map ι) (a.d b) (a.A b)
  on : ∀ x y E, a.w662836 x y E ↔ δ.w588642 (x.comp ι) y ∧ E = δ.g.map (w427383 v (x.comp ι)) * W.E δ.j y
variable (W v)
def v117384 (M : ℕ) : Set (w289150 v C s M) := {a | ∃ (R : Type) (_ : CommRing R) (δ : W.w704127 v M R), ∃ ι, v753664 a δ ι}
structure w583043 {N : ℕ} (a : w132440 C s K N) (j : Fin W.n) (φ : W.S j →+* a.R) (g : w427199 s.N a.R) : Prop where
  w368920 : φ.Etale ∧ v463352 (W.P j) W.𝒬 φ g
  t : ∀ b, a.t b = φ ((W.P j).t b) ∧ w915899 (W.P j) φ g (a.d b) (a.A b)
  on : ∀ x y E, a.w662836 x y E ↔ W.w300491 y (RingHom.comp x φ) ∧ E = g.map x * W.E j y
def w369261 (𝒢 : Set (w132440 C s K N)) : Prop := 𝒢.Finite ∧ (∀ a ∈ 𝒢, ∃ j φ g, W.w583043 a j φ g) ∧ ∀ j (k : Type) [Field k] [IsAlgClosed k]
  (x : W.S j →+* k), ∃ a ∈ 𝒢, ∃ φ g, ∃ y : a.R →+* k, W.w583043 a j φ g ∧ y.comp φ = x
def w332507 : Subring ℂ := ⨅ σ, ⨅ _ : v821721 v.V σ, RingHom.eqLocus (σ : ℂ →+* ℂ) (.id _)
def w642718 (j : Fin W.n) (𝓗 : Set (w427199 D.n ℚ)) (q : 𝓗 → W.F) : Prop := ∀ β, q β ∈ W.w473227 (W.S j ⊔ w220534 W.F ⊤) ∧ ∀ σ y y' u u' β' z, v821721 v.V σ →
  C.w180751 σ y y' u → C.w180751 σ (v159054 β.1 y) (v159054 β'.1 y') u' → w502244 u u' β.1 β'.1 → W.w820043 y (q β) z → W.w820043 y' (q β') (σ z)
def w528174 {T : w397618.w534253} (o : w397618.w057085 T D) (m : T.w558391) (e : Fin (C.r 3) → m.κ) : Prop := ∀ y (τ : T.R →ₐ[w397618.w340002] v169275.v071449 T ℂ),
  (∀ f, MvPowerSeries.constantCoeff (τ f) = T.ev y f) → ∃ τ' : W.L (o.pr y) →+* v169275.v071449 T ℂ, (∀ a, MvPowerSeries.constantCoeff (τ' a) =
    W.ev _ a) ∧ ∀ i, C.θ 3 (o.pr y) i ≠ 0 → T.ev y (m.z (e i)) ≠ 0 ∧ ∀ β l a, a.1 = W.ζ (o.mat β) l / W.ζ 1 i →
      τ' a * τ (m.z (e i)) = τ (T.ρ β⁻¹ (m.z (e l)))
end w128585

end w581521.w167885
