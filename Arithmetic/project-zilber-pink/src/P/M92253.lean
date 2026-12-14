import P.M88368
import P.M63191

set_option autoImplicit false
noncomputable section
namespace w581521.w243304
open Matrix MvPowerSeries w581521.w397618 w581521.w397618.w534253 w581521.v169275
open w933418 (v921748 w940399 Eqv w932892 v261831 w014786 w524132 w277309 v083616 v159054 v836415 w015331 w605271 w151962 w467740 w488775 w265173 w581013 w733139 w838313 v527894 v025341 w396890)

abbrev w559729 := IntermediateField ℚ ℂ
def w565168 (K : w559729) (V : ValuationSubring ℂ) (p : ℕ) : Prop := ∀ a ∈ K, a ∈ V → V.valuation (a ^ p - a) < 1
def w119390 (P : ∀ p, v921748 p → Prop) : Prop := w274932 fun p V => ∀ h, P p ⟨V, h⟩
def v783488 (P : ∀ p, v921748 p → Prop) : Prop := ∃ K : w559729, FiniteDimensional ℚ K ∧ w119390 fun p v => w565168 K v.V p → P p v
variable {p : ℕ} (v : v921748 p) {D : w063846} (C : D.v410370) (c : w295602 D.n ℝ) (𝔱 : w508236 D.n)
def w822690 (M j : ℕ) (α β : w427199 D.n ℚ) : Prop := Eqv p M α β ∧ w932892 v D j α β
def w007812 (q : ℕ) (δ : w427199 D.n ℚ) (M j : ℕ) : Prop := ∀ σ u, w335949 v.V q σ → C.w180751 σ c c u → w822690 v M j δ (w277309 (u (M * p ^ j)))
def w463224 : Prop := ∀ σ u (π : ℂ), w335949 v.V 1 σ → C.w180751 σ c c u → π ^ (p - 1) = -p → ∀ i j, v.V.valuation
  ((v083616 (w277309 (u p)) - (1 + (σ π / π - 1) • D.pm c + (π / σ π - 1) • D.v132842 c)) i j) < 1
abbrev w568236 (δ : w427199 D.n ℚ) : Prop := v261831 v 𝔱 3 (Complex.I • v337716 c) δ
def w946120 : Prop := (w119390 fun p v => ∀ M ∈ w015331 D.n p, w007812 v C c 1 1 M 0) ∧
  v783488 fun p v => ∀ M j : ℕ, M.Coprime p → w007812 v C c 1 1 M j ∧ ∀ δ, w568236 v c 𝔱 δ → w007812 v C c p δ M j
def w470272 : Prop := w946120 C c 𝔱 ∧ v783488 fun _ v => w463224 v C c
def w189078 (h : w295602 D.n ℂ) : Prop := h ∈ Submodule.span ℂ (v337716 '' (w398963 𝔱 : Set (w295602 D.n ℝ))) ∧
  ∀ (x : w295602 D.n ℂ) (l : ℂ), x ≠ 0 → ad D.L ℂ h *ᵥ x = l • x → ∃ k : ℤ, l = k
def w851664 (D : w063846) (r M : ℕ) (α : w427199 D.n ℚ) : Prop := (∃ j, w940399 D D (r ^ j) α) ∧ Eqv r M α 1
def w570568 (r M : ℕ) (U : w508236 D.n) (α : w427199 D.n ℚ) : Prop := w851664 D r M α ∧ (∀ x ∈ U, α *ᵥ x ∈ U) ∧ ∀ a ∈ D.w481399 U, α *ᵥ a = a
structure w426908 (U : w508236 D.n) (D₁ : w063846) (w141602 : w508236 D₁.n) (φ : Matrix (Fin D.n) (Fin D₁.n) ℤ) (z : w295602 D.n ℝ) : Prop where
  one : One D₁ w141602 ∧ w524132 D c 𝔱 ∧ w014786 c 𝔱 U
  w384715 : Top.w925012 D₁ D (φ.map Int.cast) z ∧ Function.Injective φ.mulVec ∧ ∀ x, w684624 x ∈ U ↔ ∃ x₁, x = φ *ᵥ x₁
  pt : c = φ.map Int.cast *ᵥ D₁.y₀ + z ∧ D.v460018 U c = (φ.map Int.cast *ᵥ · + z) '' D₁.X
  tor : w141602.map (φ.map Int.cast).mulVecLin = U ⊓ 𝔱
variable {T : w534253} (o : w057085 T D) (m : T.w558391)
def w794411 (M j : ℕ) (A : Subgroup T.G) : Prop := ∀ g, g ∈ A ↔ ∃ γ ∈ v836415 v D M j, o.mat g = w277309 γ.1
def w696799 (M : ℕ) (σ : ℂ ≃+* ℂ) (u : ℕ → w427199 D.n ℤ) (Ψ : T.R ≃+* T.R) : Prop := T.w926396 σ Ψ ∧ (∀ i, Ψ (m.z i) = m.z i) ∧
  ∀ N (A : Subgroup T.G), 0 < N → (∀ g, ∀ γ ∈ D.w499190 N, o.mat g = w277309 γ.1 → g ∈ A) → ∀ x x' w,
    C.w180751 σ (o.pr x) (o.pr x') w → w217210 (M * N) (w (M * N)) (u (M * N)) → ∃ s : ℂˣ, T.w737117 σ Ψ A x (s • x')
def w956790 (A : Subgroup T.G) (O : Set (w295602 D.n ℝ)) : Prop := ∀ x, m.w300491 v.V x → o.pr x ∈ O → ∃ j, ∃ f ∈ m.B v.V A, T.v593690 j f ∧
  v.V.valuation (T.ev x f) = 1 ∧ ∀ x', m.w300491 v.V x' → m.v542217 w340002 x' → v.V.valuation (T.ev x' f) = 1 → o.pr x' ∈ O
def w689164 (I : w529675 m) (U : w508236 D.n) : Set (Fin (T.n + 1) → ℂ) := insert (fun b => T.ev (o.sec c) (m.z (I b)))
  {ξ | ∃ w, D.w676963 w ∧ w 0 = c ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, w t ∈ D.v460018 U c) ∧ ξ = fun b => deriv (fun t => T.ev (o.sec (w t)) (m.z (I b))) 0}
def w944105 (P : ∀ (D : w063846) (_ : D.v410370) (_ : ℕ) (T : w534253), w057085 T D → T.w558391 → Prop) : Prop :=
  ∀ D C M T o m, 0 < M → 3 ∣ M → Is o 1 C M m → P D C M T o m
def w265480 (P : w427199 D.n ℚ → Prop) (Δ : Subgroup T.G) : Prop := ∀ g, g ∈ Δ ↔ P (o.mat g)
def v699124 (M r : ℕ) : Prop := v783488 fun _ v => ∀ Δ x, w265480 o (w851664 D r M) Δ → o.pr x = c → m.w300491 v.V x → w962158 m v.V Δ x
def w414331 : Prop := v783488 fun p v => ∀ δ x I τ, w568236 v c 𝔱 (o.mat δ) → o.pr x = c → m.v542217 w340002 x → w082618 m v.V x I τ → ∃ s Φ,
  w931005 m v.V p s δ Φ x I τ ∧ ∀ w, w654877 m v.V τ w → ∃ j, ∃ h ∈ m.A v.V ⊤, T.v593690 j h ∧ v.V.valuation (T.ev x h) = 1 ∧ ∀ y,
    v.V.valuation (T.ev y h) = 1 → w662836 m v.V w (m.Γ ⊓ w391106 δ m.Γ) y → m.w300491 v.V (s • δ • y) ∧ w682062 m v.V Φ (m.Γ ⊓ w391106 δ m.Γ) y

def w804198 : Prop := ∀ D c 𝔱 m, w524132 D c 𝔱 → 0 < m → v783488 fun _ v => ∀ h, w189078 𝔱 h → ∃ δ, v261831 v 𝔱 m h δ
def w848704 : Prop := w139441 fun D _ _ M _ o m => v783488 fun r _ => v699124 D.y₀ o m M r
def w240465 : Prop := w944105 fun D C M _ o m => ∀ c 𝔱 r, w524132 D c 𝔱 → w470272 C c 𝔱 → r.Prime → ¬ r ∣ M → v699124 c o m M r → w414331 c 𝔱 o m
def w563079 : Prop := w944105 fun _ C M T o m => ∀ σ y y' u Ψ g g', C.w180751 σ y y' u → w217210 M (u M) 1 → w696799 C o m M σ u Ψ →
  w502244 u u (o.mat g) (o.mat g') → ∀ i, Ψ (T.ρ g⁻¹ (m.z i)) = T.ρ g'⁻¹ (m.z i)
def w363655 : Prop := w944105 fun D C M T o m => (∀ y, D.w296332 y → ∃ x, o.pr x = y ∧ m.v542217 w340002 x) ∧ w119390 fun p v => w161820 m v.V p ∧
  (∀ x, w605271 v C (o.pr x) ↔ ∃ t : ℂˣ, m.w300491 v.V (t • x)) ∧ (∀ k h, MvPolynomial.IsHomogeneous h k → w956790 v o m m.Γ {y | w265173 v C h y}) ∧
  (M = 3 → (∀ y y', w467740 v C 3 0 y y' ↔ ∃ i, w151962 v C i y ∧ w151962 v C i y' ∧
      ∀ j, v.V.valuation (C.θ 3 y j / C.θ 3 y i - C.θ 3 y' j / C.θ 3 y' i) < 1) ∧ ∀ j, ∀ f ∈ m.A v.V ⊤, T.v593690 j f →
      ∃ k h, MvPolynomial.IsHomogeneous h k ∧ ∀ x, m.w300491 v.V x → (w265173 v C h (o.pr x) ↔ v.V.valuation (T.ev x f) = 1)) ∧
  ∀ N j A, N.Coprime p → w794411 v o (M * N) j A → m.w862183 v.V A → w733139 v C (M * N) j ∧
    (∀ x x', w467740 v C (M * N) j (o.pr x) (o.pr x') ↔ ∃ t t' : ℂˣ, m.w217210 v.V A (t • x) (t' • x')) ∧
    ∀ i f, w488775 v C (3 * N) i f → w956790 v o m A {y | w151962 v C i y ∧ v.V.valuation (f y) = 1}

def w453791 : Prop := (∀ K : w559729, FiniteDimensional ℚ K → w119390 fun p v => ∀ σ, w335949 v.V 1 σ ∨ (w565168 K v.V p ∧ w335949 v.V p σ) → ∀ a ∈ K, σ a = a) ∧
  ∀ P, v783488 P → ∀ N, 0 < N → ∃ (r : ℕ) (w : v921748 r), r.Prime ∧ ¬ r ∣ N ∧ P r w
def w481760 : Prop := ∀ (D : w063846) (C : D.v410370) c M, D.w296332 c → 0 < M → 3 ∣ M → ∃ K : w559729, FiniteDimensional ℚ K ∧ ∀ σ : ℂ ≃+* ℂ,
  (∀ a ∈ K, σ a = a) → σ (C.ζ 3) = C.ζ 3 ∧ (∃ u, C.w180751 σ c c u) ∧ ∀ u, C.w180751 σ c c u → w217210 M (u M) 1
def w909851 : Prop := ∀ D c 𝔱, w524132 D c 𝔱 → D.w296332 c ∧ {U | w014786 c 𝔱 U}.Finite ∧ ∃ e : Module.Basis (Fin D.n) ℂ (w295602 D.n ℂ),
  (∀ i j, IsAlgebraic ℚ (e i j)) ∧ ∀ i, (∀ h ∈ v015092 𝔱, ∃ l : ℂ, ad D.L ℂ h *ᵥ e i = l • e i) ∧ ∀ g : w427199 D.n ℂ,
    (∀ x, g * ad D.L ℂ x = ad D.L ℂ (g *ᵥ x) * g) → (∀ h ∈ v015092 𝔱, g *ᵥ h = h) → ∃ l : ℂ, g *ᵥ e i = l • e i
def w873909 : Prop := ∀ D c 𝔱, w524132 D c 𝔱 → w189078 𝔱 (Complex.I • v337716 c) ∧ ∀ p (v : v921748 p) m h h' δ δ', p.Prime → p ≠ 3 → w189078 𝔱 h → w189078 𝔱 h' →
  v261831 v 𝔱 m h δ → v261831 v 𝔱 m h' δ' → v261831 v 𝔱 m (h + h') (δ * δ') ∧ (3 ∣ m → h = h' → δ = δ')
def w908667 : Prop := ∀ (D : w063846) d α (Λ : Set (w473129 D.n)), w940399 D D d α → Λ ⊆ D.w499190 3 → (∀ a, (∀ y ∈ D.X, w234091.w776185 D y a) → α *ᵥ a = a) →
  (∀ y ∈ D.X, ∃ γ ∈ Λ, v159054 α y = v089970 γ y) → ∃ γ ∈ Λ, α = w277309 γ.1
def w256755 : Prop := w944105 fun D _ M T o m => (∀ r N U, ∃ Δ Δ', w265480 o (w851664 D r N) Δ ∧ w265480 o (w570568 r N U) Δ') ∧ (w119390 fun p v => ∀ N j : ℕ,
    N.Coprime p → ∃ A, w794411 v o (M * N) j A ∧ v080436 m A ∧ (j = 0 → N ∈ w015331 D.n p → ¬ p ∣ A.relIndex m.Γ) ∧
      ∀ (d : ℕ) η A', d.Coprime p → w940399 D D d (o.mat η) → w794411 v o (M * N * d ^ 2) j A' → A' ≤ w391106 η A) ∧
  ∀ c 𝔱, w524132 D c 𝔱 → w119390 fun p v => ∀ (N : ℕ) j A δ, N.Coprime p → w794411 v o (M * N) j A → w568236 v c 𝔱 (o.mat δ) →
    ∀ γ ∈ m.Γ, (∀ f ∈ T.v062926 A, T.ρ (δ * γ * δ⁻¹) f = f) → γ ∈ A
def w692771 : Prop := w944105 fun _ C M T o m => w119390 fun p v => ∀ σ y y' u Ψ (N : ℕ) j A, C.w180751 σ y y' u → w217210 M (u M) 1 → w696799 C o m M σ u Ψ →
  N.Coprime p → w794411 v o (M * N) j A → (∀ f, Ψ f ∈ T.v062926 A ↔ f ∈ T.v062926 A) ∧ ∀ d ∈ m.Γ, ∀ d' ∈ m.Γ,
    (∀ f ∈ T.v062926 A, Ψ (T.ρ d f) = T.ρ d' (Ψ f)) → w822690 v N j (w277309 (u (N * p ^ j)) * o.mat d) (o.mat d' * w277309 (u (N * p ^ j)))
def w773707 (M e N j : ℕ) (δ : w427199 D.n ℚ) (u : ℕ → w427199 D.n ℤ) : Prop := ∀ γ ∈ D.w499190 M, ∃ d d' : w473129 D.n, d⁻¹ * γ ^ e ∈ v836415 v D N j ∧
  w430843 d' * δ = δ * w430843 d ∧ w822690 v N j (w277309 (u (N * p ^ j)) * w430843 d) (w430843 d' * w277309 (u (N * p ^ j)))
def w667309 : Prop := ∀ (D : w063846) M e, 0 < M → 3 ∣ M → 0 < e → D.v970510 ⊤ D.y₀ → ∃ N₀, 0 < N₀ ∧ ∀ p (v : v921748 p) a N₁ i δ u u', p.Prime →
  N₀ = p ^ a * N₁ → w940399 D D (p ^ i) δ → Eqv p 3 δ 1 → p ≠ 3 → w234091.w696482 D u u' → (∀ z : w427199 D.n ℤ, (∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) →
    ∀ N, 0 < N → w217210 N (u N * z) (z * u N)) → (∀ N, 0 < N → w773707 v M e (N * N₁) 0 δ u → Eqv p N δ (w277309 (u N))) ∧
    ((∀ j, w773707 v M e 1 j δ u) → ∀ j, w932892 v D j δ (w277309 (u (p ^ j))))
def w139888 : Prop := ∀ D 𝔱, One D 𝔱 → v783488 fun p _ => ∀ u u' j, w234091.w696482 D u u' → (∀ a ∈ 𝔱, w234091.w528174 u a a) → ∃ (d : ℕ) (θ : w427199 D.n ℚ) (B : w427199 D.n ℤ),
  d.Coprime p ∧ w940399 D D d θ ∧ (∀ a ∈ 𝔱, θ *ᵥ a = a) ∧ (d : ℚ) • (θ - w277309 (u (p ^ j))) = (p ^ j : ℚ) • w277309 B
def w329620 : Prop := ∀ D c 𝔱 U, w524132 D c 𝔱 → w014786 c 𝔱 U → ∃ D₁ w141602 φ z, w426908 c 𝔱 U D₁ w141602 φ z
def w097864 : Prop := ∀ (K : w559729) (N : ℕ), FiniteDimensional ℚ K → 0 < N → ∃ L : w559729, FiniteDimensional ℚ L ∧ ∀ b : ℂ, b ^ 2 ∈ K →
  (∀ O : ValuationSubring ℂ, O.valuation N = 1 → ∃ a ∈ K, O.valuation b = O.valuation a) → b ∈ L
def w140175 : Prop := ∀ D c 𝔱 U D₁ w141602 φ z r, w426908 (D := D) c 𝔱 U D₁ w141602 φ z → r.Prime → r ≠ 3 → ∃ (L : w559729) (d : ℕ), FiniteDimensional ℚ L ∧
  0 < d ∧ ∀ α₁, w851664 D₁ r 3 α₁ → ∃ g ∈ Algebra.adjoin ℂ (ad D.L ℂ '' v015092 U), (∀ x, g * ad D.L ℂ x = ad D.L ℂ (g *ᵥ x) * g) ∧ g.det ≠ 0 ∧
    (∀ a ∈ v015092 (D.w481399 U), g *ᵥ a = a) ∧ g * φ.map (Int.cast : ℤ → ℂ) = φ.map (Int.cast : ℤ → ℂ) * v083616 α₁ ∧
    ∀ i j, g i j ∈ L ∧ ∃ k : ℕ, IsIntegral ℤ (r ^ k * d * g i j) ∧ IsIntegral ℤ (r ^ k * d * g⁻¹ i j)
def w745613 : Prop := ∀ D c 𝔱 U D₁ w141602 φ z r M, w426908 (D := D) c 𝔱 U D₁ w141602 φ z → r.Prime → r ≠ 3 → 0 < M → ∃ S : Set (w427199 D₁.n ℚ), S.Finite ∧
  ∀ α₁, w851664 D₁ r 3 α₁ → ∃ t ∈ S, w851664 D₁ r 3 t ∧ ∃ α, w570568 r M U α ∧ α * φ.map (Int.cast : ℤ → ℚ) * t = φ.map (Int.cast : ℤ → ℚ) * α₁

def w579120 : Prop := ∀ D (C : D.v410370) 𝔱, One D 𝔱 → w946120 C D.y₀ 𝔱
def w261354 : Prop := w234091.v132643 → w234091.w001289 → w930257 → w701186.w193571 → w681509 → w256031 → w057177 → w790561 → w517581 → w379299 → w065527 → w804198 → w453791 → w481760 → w909851 → w873909 →
  w256755 → w692771 → w667309 → w579120
def w988264 : Prop := ∀ D (C : D.v410370) 𝔱, One D 𝔱 → v783488 fun _ v => w463224 v C D.y₀
def w080280 : Prop := F.w249175 → w234091.v132643 → w365847 → w700457 → w930257 → w701186.w785010 → w681509 → w256031 → w057177 → w719686 → w790561 → w885918 → w158891 → w517581 → w379299 → w878822 → w566216 →
  w513514 → w804198 → w563079 → w453791 → w481760 → w909851 → w873909 → w256755 → w139888 → w579120 → w988264
def w220669 : Prop := ∀ D (C : D.v410370) c 𝔱, Nonempty w911996 → w524132 D c 𝔱 → w470272 C c 𝔱
def w429750 : Prop := w933418.w057458 → F.w311857 → w234091.w825489 → w453791 → w481760 → w909851 → w873909 → w329620 → w579120 → w988264 → w220669

def w594545 : Prop := w944105 fun D _ _ _ o m => ∃ (T' : w534253) (m' : T'.w558391) (e : Ext m m'), T'.w878729 ∧ ∀ (j : ℕ) (F : T'.X → ℂ), w954675 j F →
  ((∃ f, ∀ y, T'.ev y f = F y) ↔ D.w750543 (fun y => F (e.x.symm (o.sec y))) ∧ ∃ P : Polynomial T'.R, P.Monic ∧
    ∀ y, P.eval₂ (T'.ev y : T'.R →+* ℂ) (F y) = 0)
def w254529 : Prop := w944105 fun D _ _ T o _ => w944105 fun D₁ _ _ _ o₁ m₁ => ∀ α z, Top.w925012 D₁ D α z → ∃ (T' : w534253) (m' : T'.w558391) (e : Ext m₁ m')
  (L : w779333 T T'), T'.w878729 ∧ (∀ y, o.pr (L.l y) = w343542 α *ᵥ o₁.pr (e.x y) + z) ∧ ∀ j f, T'.v593690 j f → D₁.w750543 fun y => T'.ev (e.x.symm (o₁.sec y)) f
def w305752 : Prop := w944105 fun D _ _ T o m => ∀ c 𝔱, w524132 D c 𝔱 → ∀ a ∈ m.χ, ∀ I, T.ev (o.sec c) (v674267 m a I) ≠ 0 →
  Submodule.span ℂ (⋃ U, ⋃ _ : w014786 c 𝔱 U, w689164 c o m I U) = ⊤
def w828008 : Prop := w944105 fun D C M _ o m => w119390 fun p v => (∀ d α y, w940399 D D d α → w605271 v C y → w605271 v C (v159054 α y)) → ∀ d : ℕ, d.Coprime p →
  (d ∈ w015331 D.n p ∨ ∀ (N : ℕ) A, N.Coprime p → w794411 v o (M * N) 0 A → m.w862183 v.V A) → ∀ η, w940399 D D d (o.mat η) → w646443 m v.V (.zpowers η)
def w773420 (M r : ℕ) (U : w508236 D.n) : Prop := ∀ x, o.pr x = c → m.v542217 w340002 x → ∀ I, ∃ W : Set (Fin (T.n + 1) → ℂ), W.Finite ∧
  (∀ ξ ∈ W, ∀ b, ξ b ∈ w340002) ∧ w689164 c o m I U ⊆ Submodule.span ℂ W ∧ v783488 fun _ v => (∀ y ∈ D.v460018 U c, w605271 v C y) ∧
    ∀ Δ j j', w265480 o (w570568 r M U) Δ → ∀ f ∈ m.B v.V ⊥, ∀ f' ∈ m.B v.V ⊥, T.v593690 j f → T.v593690 j' f' →
      (∀ y I τ, w082618 m v.V y I τ → w387077 v.V (τ f) ∧ w387077 v.V (τ f')) → w929671 v.V Δ x (f * f') → ∃ g ∈ ({f, f'} : Set T.R),
        (∀ y, m.w300491 v.V y → o.pr y ∈ D.v460018 U c → v.V.valuation (T.ev y g) < 1) ∧
          ∀ τ, w082618 m v.V x I τ → ∀ ξ ∈ W, v.V.valuation (∑ b, coeff (.single b 1) (τ g) * ξ b) < 1
def w159674 (P : ∀ (D : w063846) (_ : D.v410370) (_ : w295602 D.n ℝ) (_ : w508236 D.n) (_ : ℕ) (T : w534253), w057085 T D → T.w558391 → Prop) : Prop :=
  ∀ S : w911996, w933418.w588762 S → ∀ D c 𝔱 M T o m, w524132 D c 𝔱 → 0 < M → 3 ∣ M → Is o 1 (S.C D) M m → P D (S.C D) c 𝔱 M T o m
def w207121 : Prop := w159674 fun _ C c 𝔱 M _ o m => v783488 fun r _ => ∀ U, w014786 c 𝔱 U → w773420 C c o m M r U
def w174887 : Prop := w930257 → w701186.w337583 → w701186.w830746 → w681509 → w647341 → w456900 → w256031 → w057177 → w162231 → w885918 → w348657 → w252635 → w792789 → w987805 → w848704 → w363655 → w909851 → w256755 → w329620 →
  w745613 → w254529 → w828008 → w207121
def w241131 : Prop := w159674 fun _ _ c _ M _ o m => v783488 fun r _ => v699124 c o m M r
def w650826 : Prop := w701186.w830746 → w681509 → w456900 → w256031 → w303082 → w363655 → w909851 → w256755 → w305752 → w828008 → w207121 → w241131
def w557007 : Prop := w159674 fun _ _ _ _ M _ o m => v783488 fun p v => ∀ (N : ℕ) j A, N.Coprime p → w794411 v o (M * N) j A → m.w862183 v.V A
def w181931 : Prop := w701186.w830746 → w256031 → w379299 → w804198 → w240465 → w363655 → w453791 → w909851 → w873909 → w256755 → w220669 → w241131 → w557007

def w528717 (P : ∀ (D : w063846), D.v410370 → w295602 D.n ℝ → w508236 D.n → Prop) : Prop := ∀ S : w911996, w933418.w588762 S → ∀ D c 𝔱, w524132 D c 𝔱 → P D (S.C D) c 𝔱
def v692238 : Prop := w528717 fun D C c 𝔱 => ∀ m, 0 < m → v783488 fun r _ => v783488 fun p v => (v527894 v C r (3 * m) c ⊤ ∧ ∀ U, w014786 c 𝔱 U →
  v527894 v C r (3 * m) c U ∧ ∀ y ∈ D.v460018 U c, w605271 v C y) ∧ ∀ M : ℕ, M.Coprime p → ∀ U, U = ⊤ ∨ w014786 c 𝔱 U → v025341 v C r (3 * m) (3 * M) c U
def w734377 : Prop := w930257 → w701186.w830746 → w158891 → w147521 → w252635 → w363655 → w909851 → w256755 → w828008 → w207121 → w241131 → w557007 → v692238
def w142180 : Prop := w528717 fun D C _ _ => (w119390 fun p v => ∀ M ∈ w015331 D.n p, w581013 v C M 0) ∧ v783488 fun p v => ∀ M j : ℕ, M.Coprime p →
  w733139 v C (3 * M) j ∧ w581013 v C M j ∧ ∀ d : ℕ, d.Coprime p → w838313 v C C (3 * M) j d
def w884982 : Prop := w234091.v132643 → w234091.w001289 → w930257 → w701186.w193571 → w701186.w830746 → w681509 → w256031 → w147521 → w348657 → w051211 → w778952 → w363655 → w453791 → w481760 → w909851 → w256755 → w692771 → w220669 →
  w828008 → w557007 → w142180
def w944551 : Prop := w159674 fun _ C c 𝔱 M T o m => M = 3 → v783488 fun p v => ∀ s δ Φ x I τ w y, w568236 v c 𝔱 (o.mat δ) → o.pr x = c →
  T.ev x (m.z (I 0)) = 1 → w931005 m v.V p s δ Φ x I τ → w654877 m v.V τ w → m.w300491 v.V y → (∀ γ ∈ m.Γ, w662836 m v.V w (m.Γ ⊓ w391106 δ m.Γ) (γ • y) →
    m.w300491 v.V (s • δ • γ • y) ∧ w682062 m v.V Φ (m.Γ ⊓ w391106 δ m.Γ) (γ • y)) → ∃ γ ∈ m.Γ, w662836 m v.V w (m.Γ ⊓ w391106 δ m.Γ) (γ • y) ∧
      w933418.w196953 v C (o.mat (δ * γ)) (o.pr y)
def w301744 : Prop := w234091.v132643 → w234091.w001289 → w681509 → w456900 → w256031 → w147521 → w051211 → w778952 → w363655 → w453791 → w481760 → w909851 → w256755 → w692771 → w220669 → w557007 → w944551
def w775030 : Prop := w528717 fun D C c 𝔱 => ∀ m, 0 < m → (w119390 fun p v => ∀ M ∈ w015331 D.n p, w581013 v C M 0) ∧
  v783488 fun r _ => v783488 fun _ v => ∃ δ, w396890 v C r (3 * m) c 𝔱 δ
def w431272 : Prop := w234091.v132643 → w930257 → w701186.w830746 → w681509 → w456900 → w256031 → w348657 → w804198 → w240465 → w363655 → w453791 → w481760 → w909851 → w873909 → w220669 → w241131 → v692238 → w142180 → w944551 → w775030
def w217439 : Prop := w933418.w057458 → F.w311857 → w234091.w825489 → w930257 → w701186.w337583 → w792789 → w868536 → w987805 → w363655 → w254529 → w142180 → ∀ S, w933418.w588762 S → w933418.w494866 S

end w581521.w243304
