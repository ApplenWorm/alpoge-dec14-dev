import P.M79516
import P.M73067

set_option autoImplicit false
noncomputable section
namespace w581521.w438664
open Matrix w581521.w380013 Filter Topology
open w692049 (w793557 v080436)
open W (w134706)

def w599387 (s : w681938) (Λ : w476069.v574918 s.l) (a : w295602 s.s.N ℂ) : Prop := ∀ Z, w135607 s.H s.μ Λ Z → ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 →
  (ex s.H (-Z) *ᵥ a) i ≠ 0 → s.H.wt i ∈ Λ
def w144233 : Prop := w142417 fun D s E y => ∀ U t, v893965 D U t y → ∃ q ∈ w476069.G s.H ⊤ ⊤, w925180 s.H s.μ q ∧ ∃ Λ, w242892 s U t y Λ (q * E)
def w470008 : Prop := ∀ (D : w063846) s U t y Λ (E : w196953 s D), w242892 s U t y Λ E → ∀ a, a ∈ w778375 s Λ ↔
  ad s.H.L ℂ (E *ᵥ fun i => (t i : ℂ)) *ᵥ a = 0 ∧ w599387 s Λ a
def w758099 : Prop := ∀ (s : w681938) Λ q (T : Set (w295602 s.s.N ℂ)), Lie.v298013 s.H.L q → (∀ Z ∈ T, w135607 s.H s.μ Λ Z ∧ ∃ Z', w135607 s.H s.μ Λ Z' ∧
    w925180 s.H s.μ (ex s.H (-Z') * q * ex s.H Z)) → (∀ P : MvPolynomial _ ℂ, (∀ Z ∈ T, MvPolynomial.eval Z P = 0) →
    ∀ Z, w135607 s.H s.μ Λ Z → MvPolynomial.eval Z P = 0) → ∀ a, q *ᵥ a ∈ w778375 s Λ → w599387 s Λ a

def w673385 : Prop := ∀ (D : w063846) (p : ℕ), p.Prime → ∀ y ∈ D.X, ∀ t : w295602 D.n ℤ, w234091.w776185 D y (w684624 t) → ∃ θ N, Nat.Coprime N p ∧ w933418.w940399 D D N θ ∧
  θ ∈ Algebra.adjoin ℚ {ad D.L ℚ (w684624 t)} ∧ ∀ m : ℕ, 0 < m → ∀ a, θ ^ m *ᵥ a = a ↔ ad D.L ℚ (w684624 t) *ᵥ a = 0
def w166568 : Prop := w632955 fun {D _ p _} e _ => ∀ (P : w300491 e) b γ η j (t : w295602 D.n ℤ), w053045 P b γ → w728383 P γ η j → w234091.w776185 D P.y (w684624 t) →
  η *ᵥ w929975 p (w684624 t) = w929975 p (w684624 t) → ∀ a, ad e.H.L ℂ (P.E *ᵥ fun i => (t i : ℂ)) *ᵥ a = 0 ↔
    ad e.H.L ℂ (P.E *ᵥ fun i => (t i : ℂ)) *ᵥ e.C j *ᵥ a = 0
def w914429 : Prop := ∀ (𝕜 : Type) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] (ι ι' κ : Type) [Fintype ι] [Fintype ι'] [Fintype κ]
  (G : (ι → 𝕜) × (ι' → 𝕜) → κ → 𝕜) G' (φ : ℕ → (ι → 𝕜) → ι' → 𝕜) (ε : ℕ → NNReal) (r : ℝ), 0 < r → HasStrictFDerivAt (𝕜 := 𝕜) G G' 0 →
  Function.Injective G' → Tendsto ε atTop (𝓝 0) → (∀ n, LipschitzOnWith (ε n) (φ n) (Metric.ball 0 r) ∧ ‖φ n 0‖ ≤ ε n) →
  (∀ I : Option ι → κ, ∃ R : MvPolynomial (Option ι) 𝕜, R ≠ 0 ∧ ∀ n, ∀ z ∈ Metric.ball 0 r,
    MvPolynomial.eval (G (z, φ n z) ∘ I) R = 0) → ∃ n n', n ≠ n' ∧ ∃ z ∈ Metric.ball 0 r, φ n =ᶠ[𝓝 z] φ n'
def w294052 : Prop := w632955 fun {_ C p _} e _ => ∀ (P : w300491 e) h, w925012 P h → ∃ (i : _) (G : Fin (C.r 3) → MvPowerSeries (Fin e.s.m) e.w.V),
  Function.Injective (of fun a k => (MvPowerSeries.coeff (Finsupp.single k 1) (G a)).1).mulVec ∧
  ∀ (ev : MvPowerSeries (Fin e.s.m) e.w.V →ₐ[e.w.V] e.w.V) Q y E,
    v010796 P h (∑ k, ((p : ℂ) * (ev (.X k)).1) • Pi.single (e.s.low k).1 1) Q → w765278 3 1 Q y E →
      C.θ 3 y i ≠ 0 ∧ ∀ a, w810138.F.v343061 (C.θ 3) i y a = (ev (G a)).1
def w868058 : Prop := w632955 fun {D _ p _} e _ => ∀ U t Λ (P : w300491 e) b γ η j, v893965 D U t P.y → w714334 U t Λ P → w053045 P b γ → w728383 P γ η j →
  η *ᵥ w929975 p (w684624 t) = w929975 p (w684624 t) → (∀ a ∈ U, η *ᵥ w929975 p a ∈ Submodule.span (w119390 p) (w929975 p '' (U : Set (w295602 D.n ℚ)))) →
  ∃ n : ℕ, 0 < n ∧ ∀ a, e.C j ^ n *ᵥ a ∈ w778375 e.tow681938 Λ → w599387 e.tow681938 Λ a
def w372311 : Prop := w993993 → w275580 → w049651 → w366161 → w314186 → w988332 → w195365 → w108165 → w184742 → w193504 → w294052 → w914429 → w758099 → w868058
def v512523 : Prop := w225957 fun e _ => ∀ Λ b j ϱ (n : ℕ), 0 < n → (∃ k ∈ w476069.G e.H ⊤ e.W.toSubring, b = k * e.H.w857491 e.μ e.ϖ) → e.v261831 ⊤ ϱ →
  e.w036862 ϱ b → e.w036862 ϱ j → (∀ i, e.H.wt i ≠ 0 → (ϱ⁻¹ * e.C j * ϱ) i i ≠ 1) → (∀ i i', e.v.ν (((j - 1) ^ e.s.N) i i').1 < 1) →
  (∀ a, e.C j ^ n *ᵥ a ∈ w778375 e.tow681938 Λ → a ∈ w778375 e.tow681938 Λ) →
  (∃ k ∈ w476069.G e.H Λ e.W.toSubring, b = k * e.H.w857491 e.μ e.ϖ) ∧ ∃ w457498, e.v261831 Λ w457498 ∧ ∀ g, e.w036862 ϱ g → e.w036862 w457498 g
def w409429 : Prop := w476069.w243048 → w184742 → w470008 → w166568 → w868058 → v512523 → w889346

def w630828 (B : ℝ) (x : ℂ) : Prop := ∃ d, d ≠ 0 ∧ w134706 B d ∧ w134706 B (d * x)
def w224932 : Prop := ∀ D, Top.w976102 D → Lie.v114827 D.L → w926680.v782114 D
def w127046 : Prop := ∀ (D : w063846) (C : D.v410370) (s : w681938) K N (g : w933418.w132440 C s.s K N) x y E (σ : ℂ ≃+* ℂ) u M S Z w w', Top.w976102 D → 0 < M →
  3 ∣ M → g.w662836 x y E → (∀ r, σ (x r) = x r) → σ (C.ζ 3) = C.ζ 3 → C.w180751 σ y y u → w234091.w056596 D M S →
  w433119 s E Z w → w433119 s E (σ ∘ Z) w' →
  (∀ᶠ z in 𝓝 (0 : ℂ), w z ∈ S) → ∀ᶠ z in 𝓝 (0 : ℂ), w' z ∈ w810138.F.w373349 (C.w202300 σ u M) S
def w673791 (S : w911996) : Prop := ∀ D (g : w837581 D (S.C D)), Top.w976102 D → ∀ a ∈ g.𝒢, ∀ x y E U t (σ : ℂ ≃+* ℂ), a.w662836 x y E → v893965 D U t y →
  (∀ r, σ (x r) = x r) → ∀ z ∈ E.mulVec '' w341874 D U t y, σ ∘ z ∈ E.mulVec '' w341874 D U t y
def w883935 : Prop := ∀ d J : ℕ, ∃ c : ℕ, ∀ (X : ℝ) (τ : Fin d → ℂ) (φ : MvPowerSeries (Fin d) ℂ) (P : MvPolynomial (Option (Fin d)) ℂ),
  2 ≤ X → P ≠ 0 → (P.totalDegree : ℝ) ≤ X → (∀ μ, w134706 X (P.coeff μ)) → (∀ i, w630828 X (τ i)) →
  MvPolynomial.aeval (fun o : Option _ => o.elim φ fun i => .C (τ i) + .X i) P = 0 →
  ∀ ν : _ →₀ ℕ, ν.degree ≤ J → w630828 (X ^ c) (φ.coeff ν)
structure w651995 {D : w063846} {C : D.v410370} (s : w681938) {K N} (g : w933418.w132440 C s.s K N) (x : g.R →+* ℂ) {d : ℕ}
    (ψ : g.R →+* MvPowerSeries (Fin d) ℂ) (W : w295602 s.s.N (MvPowerSeries (Fin d) ℂ)) : Prop where
  pt : (∀ r, (ψ r).constantCoeff = x r) ∧ ∀ a, ψ (g.o a) = .C (x (g.o a))
  low : w135607 s.H s.μ ⊤ W ∧ ∀ i, (W i).constantCoeff = 0
  w064944 : ∃ Y : w427199 s.s.N (MvPowerSeries (Fin d) ℂ), Y.map MvPowerSeries.constantCoeff = 1 ∧ w925180 s.H s.μ (Y * ex s.H W) ∧
    ∀ δ : Derivation ℂ (MvPowerSeries (Fin d) ℂ) (MvPowerSeries (Fin d) ℂ),
      Y.map δ = ad s.H.L _ (∑ j, δ (ψ (g.t j)) • fun c => ψ (g.A j c)) * Y
def w476440 : Prop := ∀ (D : w063846) (C : D.v410370) (s : w681938) K N (g : w933418.w132440 C s.s K N) x y E Λ (q c : w427199 s.s.N ℂ) n δ, g.w662836 x y E → Lie.v298013 s.H.L q →
  w925180 s.H s.μ q → w933418.w940399 D D n δ → w933418.v159054 δ y = y → E * w933418.v083616 δ = c * E → ∃ (I : Fin (v231836 s Λ) → _) (ψ ψ' : _)
    (W W' Z : w295602 s.s.N (MvPowerSeries (Fin (v231836 s Λ)) ℂ)),
    w651995 s g x ψ W ∧ w651995 s g x ψ' W' ∧ (∀ i, ψ (g.f (I i)) = .C (x (g.f (I i))) + .X i) ∧ w135607 s.H s.μ Λ Z ∧
    Function.Injective (of fun a k => MvPowerSeries.coeff (Finsupp.single k 1) (Z a)).mulVec ∧
    w925180 s.H s.μ (ex s.H (-Z) * q.map MvPowerSeries.C * ex s.H W) ∧ w925180 s.H s.μ (ex s.H (-W') * c.map MvPowerSeries.C * ex s.H W) ∧
    ∀ R : MvPolynomial (Fin (C.r 3) ⊕ Fin (C.r 3)) ℂ, w141995 s Λ (q * E) {z | MvPolynomial.eval (Sum.elim (w810138.F.v343061 (C.θ 3) g.i z)
      (w810138.F.v343061 (C.θ 3) g.i (w933418.v159054 δ z))) R = 0} → MvPolynomial.aeval (Sum.elim (ψ ∘ g.f) (ψ' ∘ g.f)) R = 0
def w018287 : Prop := ∀ (D : w063846) (C : D.v410370) (s : w681938) K N (g : w933418.w132440 C s.s K N) (d J : ℕ), FiniteDimensional ℚ K → ∃ c : ℕ,
  ∀ (X : ℝ) (x : g.R →+* ℂ) (ψ : g.R →+* MvPowerSeries (Fin d) ℂ) (W : w295602 s.s.N (MvPowerSeries (Fin d) ℂ)), 2 ≤ X →
    (∀ a, x (g.o a) = (a : K)) → w651995 (d := d) s g x ψ W →
    (∀ j (ν : _ →₀ ℕ), ν.degree ≤ J → w630828 X ((ψ (g.f j)).coeff ν)) → ∀ i (ν : _ →₀ ℕ), ν.degree ≤ J → w630828 (X ^ c) ((W i).coeff ν)
def w928783 : Prop := ∀ s : w681938, (∀ a : w295602 s.s.N ℂ, (∀ Z, w135607 s.H s.μ ⊤ Z → ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 → (ex s.H Z *ᵥ a) i = 0) → a = 0) →
  ∃ c : ℕ, ∀ (X : ℝ) Λ (q : w427199 s.s.N ℂ) (W Z : w295602 s.s.N (MvPowerSeries (Fin (v231836 s Λ)) ℂ)), 2 ≤ X → Lie.v298013 s.H.L q → w135607 s.H s.μ ⊤ W →
    w135607 s.H s.μ Λ Z → (∀ i, (W i).constantCoeff = 0 ∧ (Z i).constantCoeff = 0) →
    Function.Injective (of fun a k => MvPowerSeries.coeff (Finsupp.single k 1) (Z a)).mulVec →
    w925180 s.H s.μ (ex s.H (-Z) * q.map MvPowerSeries.C * ex s.H W) → (∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → w630828 X ((W i).coeff ν)) →
    (∃ L : w427199 s.s.N ℂ, (∀ i j, w630828 (X ^ c) (L i j)) ∧ ∀ a, w599387 s Λ (q *ᵥ a) ↔ L *ᵥ a = 0) ∧
      (Λ = ⊤ → (∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → w630828 X ((Z i).coeff ν)) → ∀ i j, w630828 (X ^ c) (q i j))
def w064731 (S : w911996) : Prop := ∀ D (g : w837581 D (S.C D)), Top.w976102 D → w926680.v782114 D → ∃ c : ℕ, ∀ a ∈ g.𝒢, ∀ x y E k η U t (B : ℕ), a.w662836 x y E →
  (S.C D).w231743 k y → (S.C D).v489348 k y η → v893965 D U t y → D.v699124 U B → (∀ i, |t i| ≤ B) → ∃ L : Fin 2 → w427199 g.s.N ℂ,
    (∀ l i j, w630828 ((Module.finrank ℚ k + η + B + 2) ^ c) (L l i j)) ∧ ∀ z, z ∈ E.mulVec '' w341874 D U t y ↔ ∀ l, L l *ᵥ z = 0
def w996802 : Prop := ∀ S, w209888.w933428 S → w209888.w238320 → w635800 → w314186 → w988332 → w144233 → w470008 → w883935 → w476440 → w018287 → w928783 → w064731 S
def w312445 : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (𝓡 : Set (MvPolynomial (κ ⊕ κ') ℚ)), ∃ c : ℕ, ∀ (x : κ → ℂ) (k : H.w870640) (X : ℝ),
  FiniteDimensional ℚ k → 2 ≤ X → (∀ i, x i ∈ k ∧ w630828 X (x i)) → (∃ z : κ' → ℂ, ∀ f ∈ 𝓡, MvPolynomial.aeval (Sum.elim x z) f = 0) →
  ∃ (z : κ' → ℂ) (k' : H.w870640), k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧
    (∀ i, z i ∈ k' ∧ w630828 ((Module.finrank ℚ k + X) ^ c) (z i)) ∧ ∀ f ∈ 𝓡, MvPolynomial.aeval (Sum.elim x z) f = 0
def w102575 : Prop := ∀ s : w681938, ∃ c r : ℕ, ∀ (k : H.w870640) (X : ℝ) (L : Fin 2 → w427199 s.s.N ℂ) Λ, ∀ q ∈ w476069.G s.H ⊤ (⊤ : Subring ℂ), FiniteDimensional ℚ k →
  2 ≤ X → (∀ l i j, w630828 X (L l i j)) → (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∀ z, (∀ l, L l *ᵥ z = 0) → ∀ l, L l *ᵥ (σ ∘ z) = 0) →
  w925180 s.H s.μ q → (∀ z, q *ᵥ z ∈ w778375 s Λ ↔ ∀ l, L l *ᵥ z = 0) → ∃ (k' : H.w870640) (b : Fin r → ℂ), k ≤ k' ∧ FiniteDimensional ℚ k' ∧
    Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧ (∀ i, b i ∈ k' ∧ w630828 ((Module.finrank ℚ k + X) ^ c) (b i)) ∧
    ∃ q' ∈ w476069.G s.H ⊤ (Subring.closure (Set.range b)), w925180 s.H s.μ q' ∧ ∀ z, q' *ᵥ z ∈ w778375 s Λ ↔ ∀ l, L l *ᵥ z = 0
def w511138 : Prop := ∀ n : ℕ, ∃ c : ℕ, ∀ (k : H.w870640) (X : ℝ) (b : Fin n → ℂ), FiniteDimensional ℚ k → 2 ≤ X → (∀ i, b i ∈ k ∧ w630828 X (b i)) →
  ∃ (r : ℕ) (_ : NumberField (IntermediateField.adjoin ℚ (Set.range b))), 0 < r ∧ Real.log r ≤ (Module.finrank ℚ k + X) ^ c ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ NumberField.discr (IntermediateField.adjoin ℚ (Set.range b)) → q ∣ r) ∧
    ∀ p (v : w793557 p), ¬ p ∣ r → (∀ i, v.ν (b i) ≤ 1) ∧ ((∀ i, v.σ (b i) = b i) →
      ∀ a ∈ IntermediateField.adjoin ℚ (Set.range b), ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, v.ν (a - q) < ε)
def w002015 : Prop := ∀ S, Top.w811979 → w476069.w243048 → w460388 → w183076 → w920562 → w380013.w883958 → w049651 → w874511 → w224932 → w144233 → w673791 S → w064731 S → w102575 → w511138 → w461908 S
def w951386 : Prop := ∀ S, w926680.w926431 S → H.w876214 → w365847 → w224932 → w195365 → w231710 S

end w581521.w438664
