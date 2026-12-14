import P.M29319
import P.M95362

set_option autoImplicit false
noncomputable section
namespace w957154.W
open MvPolynomial IntermediateField w955610 Filter Topology Matrix MeasureTheory

structure w196953 (W : w689164) (K : W.F) (R : ℕ) where
  t : Fin R → W.Ω
  D : Fin R → Derivation ℂ W.Ω W.Ω
  kill : ∀ i, ∀ a ∈ K, D i a = 0
  dual : ∀ i j, D i (t j) = if i = j then 1 else 0
  gen : w949109 K ∧ v510590 (K ∪ Set.range t) = ⊤ ∧ ∃ m : w558391 W.s W.d ⊤, ∀ i, t i ∈ adjoin ℂ (v343061 m.y)
abbrev w772616 (k R : ℕ) := Fin k × (Fin R →₀ ℕ)
def v080436 {k R : ℕ} {A : Type} [CommRing A] (c : ℕ) (P : MvPolynomial (w772616 k R) A) : Prop := ∀ v ∈ P.vars, 0 < v.2.degree ∧ v.2.degree ≤ c
def v489123 {R : ℕ} {A : Type} (D : Fin R → A → A) (α : Fin R →₀ ℕ) (a : A) : A := α.toMultiset.toList.foldr D a
def v236714 {R : ℕ} (α : Fin R →₀ ℕ) : ℕ := ∏ i, (α i).factorial
section
variable {W : w689164} {K : W.F} {R k : ℕ} (f : w196953 W K R) (c : ℕ)
abbrev w632181 (W : w689164) (R : ℕ) := MvPolynomial (Fin R) W.Ω
def v325187 (z : Fin k → w632181 W R) : w772616 k R → W.Ω := fun v => (z v.1).coeff v.2
def w196953.w786356 (a : W.Ω) : w632181 W R :=
  ∑ α ∈ (Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => c)).erase 0, monomial α (v489123 (fun i x => f.D i x) α a / (v236714 α : W.Ω))
def w196953.v156606 (σ : W.Ω ≃ₐ[ℂ] W.Ω) (z : w632181 W R) : w632181 W R := aeval (fun i => f.w786356 c (σ (f.t i))) (MvPolynomial.map (σ : W.Ω →+* W.Ω) z)
def w263970 (Z : Set (Fin k → w632181 W R)) : Prop := ∃ T : Set (MvPolynomial (w772616 k R) W.Ω), (∀ P ∈ T, v080436 c P) ∧ Z = {z | ∀ P ∈ T, eval (v325187 z) P = 0}
def w196953.w386868 (Z : Set (Fin k → w632181 W R)) : Prop := w263970 c Z ∧ ∃ b, 0 < b ∧ (∀ a, (W.s ^ b) a ∈ K ↔ a ∈ K) ∧ ∀ z, f.v156606 c (W.s ^ b) ∘ z ∈ Z ↔ z ∈ Z
def w746031 (X : Fin R → w632181 W R) (Z : Set (Fin k → w632181 W R)) : Prop := ∀ P : MvPolynomial (w772616 k R) W.Ω, v080436 c P → (∀ z ∈ Z, eval (v325187 z) P = 0) → ∀ z ∈ Z,
  ∑ v ∈ P.vars, eval (v325187 z) (pderiv v P) * (∑ j, X j * pderiv j (z v.1)).coeff v.2 = 0
def w196953.v674267 : Set (Fin R → w632181 W R) := {X | (∀ j, (X j).coeff 0 = 0) ∧ ∀ k (Z : Set (Fin k → w632181 W R)), f.w386868 c Z → w746031 c X Z}
def w196953.w492462 (φ v : Fin R → W.Ω) : Prop := φ ⬝ᵥ v = 1 ∧ ∀ e, 0 < e → e ≤ c → ∃ Y ∈ f.v674267 c, ∀ j (α : Fin R →₀ ℕ), α.degree ≤ e →
  (Y j).coeff α = ((∑ i, φ i • X i : w632181 W R) ^ e).coeff α * v j
def w196953.v722125 : Prop := ∀ c (Y : Fin R → w632181 W R), (∀ j, (Y j).coeff 0 = 0) → Y ∈ f.v674267 c
def w196953.v644959 (u : Fin R → W.Ω) (a : W.Ω) : W.Ω := ∑ i, u i * f.D i a
def w196953.w946834 (U : Submodule W.Ω (Fin R → W.Ω)) : Prop := ∃ b, 0 < b ∧ ∀ u ∈ U, ∃ u' ∈ U, ∀ a, (W.s ^ b) (f.v644959 u a) = f.v644959 u' ((W.s ^ b) a)
def w196953.w573266 (U : Submodule W.Ω (Fin R → W.Ω)) : Prop := f.w946834 U ∧ ∀ u ∈ U, ∀ u' ∈ U, (fun i => f.v644959 u (u' i) - f.v644959 u' (u i)) ∈ U
def w196953.w996845 (g : Fin R → w632181 W R) : Prop := (∀ j, (g j).coeff 0 = 0) ∧ (of fun i j => (g i).coeff (.single j 1)).det ≠ 0 ∧
  ∀ k (Z : Set (Fin k → w632181 W R)), f.w386868 c Z ↔ (∀ Y ∈ f.v674267 c, w746031 c Y Z) ∧ ∃ T : Set (MvPolynomial (w772616 k R) ℂ), (∀ P ∈ T, v080436 c P) ∧ w263970 c Z ∧
    ∀ z : Fin k → w632181 W R, aeval g ∘ z ∈ Z ↔ ∀ P ∈ T, aeval (v325187 z) P = 0
def w329431 (K : W.F) (P : W.V → W.Ω → W.F → Prop) : Prop := ∀ (m : w558391 W.s W.d ⊤) (Z : Finset W.Ω), 0 ∉ Z → ∃ (V : W.V) (D : Ideal m.S.R) (u : W.Ω) (n : ℕ),
  (∀ a ∈ K, a ∈ V) ∧ w137743 V m.y D ∧ Algebra.trdeg ℂ (m.S.R ⧸ D) + 2 = m.S.n ∧ (∀ a ∈ Z, V.valuation a = 1) ∧ u ∈ adjoin ℂ (v343061 m.y) ∧ V.valuation u < 1 ∧
    (∀ a ∈ adjoin ℂ (v343061 m.y), V.valuation a < 1 → V.valuation a ≤ V.valuation u) ∧ P V u (adjoin ℂ (v343061 ((W.s ^ (m.b * n)) ∘ m.y)))
def w196953.w253276 (U : Submodule W.Ω (Fin R → W.Ω)) : Prop := w329431 K fun V u F => ∃ v ∈ U, (∀ i, v i ∈ V) ∧ f.v644959 v u = 1 ∧ ∀ a ∈ F, a ∈ V → V.valuation (f.v644959 v a) < 1
def w196953.w813652 (U : Submodule W.Ω (Fin R → W.Ω)) : Prop := w329431 K fun V u _ => ∀ v ∈ U, (∀ i, v i ∈ V) → V.valuation (f.v644959 v u) < 1
def w196953.w016332 (U : Submodule W.Ω (Fin R → W.Ω)) (K₁ : W.F) : Prop := ∀ a, a ∈ K₁ ↔ ∀ u ∈ U, f.v644959 u a = 0
end
def w558847 (P : ∀ {W : w689164} {K : W.F} {R : ℕ}, w196953 W K R → Prop) : Prop := ∀ W K R (f : w196953 W K R), P f
def w863079 : Prop := w558847 fun f => ∀ c, ∃ g, f.w996845 c g
def w843082 : Prop := w558847 fun {_ K _} f => ∀ U, f.w573266 U → f.w813652 U → ¬ f.w016332 U K
def w232049 : Prop := w558847 fun {W K _} f => ∀ U K₁, f.w573266 U → f.w016332 U K₁ → w627172 K₁ + Module.finrank W.Ω U = w627172 (⊤ : W.F) ∨
  ∃ U' < U, f.w946834 U' ∧ ∃ (m : w558391 W.s W.d ⊤) (Z : Finset W.Ω), 0 ∉ Z ∧ ∀ (V : W.V) D (n : ℕ), w137743 V m.y D → Algebra.trdeg ℂ (m.S.R ⧸ D) + 2 = m.S.n →
    (∀ a ∈ K, a ∈ V) → (∀ a ∈ Z, V.valuation a = 1) → ∀ v ∈ U, (∀ i, v i ∈ V) →
      (∀ a ∈ adjoin ℂ (v343061 ((W.s ^ (m.b * n)) ∘ m.y)), a ∈ V → V.valuation (f.v644959 v a) < 1) → ∃ v' ∈ U', ∀ i, V.valuation (v i - v' i) < 1
def w706111 : Prop := w558847 fun {W K _} f => w069822 K ⊤ → ∀ c, (∃ φ v, f.w492462 c φ v) ∧ ∀ U U', f.w946834 U → f.w946834 U' →
  (∀ φ v, f.w492462 c φ v → v ∈ U ∨ ∀ u ∈ U', φ ⬝ᵥ u = 0) → ∃ K₁ : W.F, w949109 K₁ ∧
    (K ≤ K₁ ∧ K₁ < ⊤ ∧ (∀ u, (∀ a ∈ K₁, f.v644959 u a = 0) → u ∈ U) ∨ K < K₁ ∧ ∀ u ∈ U', ∀ a ∈ K₁, f.v644959 u a = 0)
def w854589 : Prop := w558847 fun {_ K _} f => v192946 K ⊤ → w069822 K ⊤ → f.v722125

section
variable {W : w689164} {N s κ : ℕ}
structure w740453 (W : w689164) (N : ℕ) where
  A : Subalgebra ℂ W.Ω
  U : Set (E N)
  ι : A →ₐ[ℂ] E N → ℂ
  op : IsOpen U ∧ IsConnected U
  w464246 : ∀ a, AnalyticOnNhd ℂ (ι a) U ∧ (a ≠ 0 → ∃ x ∈ U, ι a x ≠ 0)
def w740453.Le (b b' : w740453 W N) : Prop := b'.U ⊆ b.U ∧ ∀ a : b.A, ∃ a' : b'.A, a'.1 = a.1 ∧ Set.EqOn (b'.ι a') (b.ι a) b'.U
structure w528174 (W : w689164) (X : Box N s κ) extends w740453 W N where
  m : w558391 W.s W.d ⊤
  j : m.S.ι
  t : Fin N → A
  dom : U = B N ∧ X.d = (m.S.d : NNReal) ∧ m.S.n = N + 1 ∧ m.y j ≠ 0 ∧ (∀ i, m.y i / m.y j ∈ A) ∧ ∀ a ∈ A, a ∈ adjoin ℂ (v343061 m.y)
  co : ∀ i, ∀ x ∈ B N, ι (t i) x = x i
  w059037 : ∀ i (a a' a'' : A), (W.s ^ (m.b * X.n i)) a * a'' = a' → ∀ x ∈ B N, ι a x * ι a'' (X.β i x) = ι a' (X.β i x)
def w934057 {R k : ℕ} (e : Fin R → Fin N) (p : E N × (Fin k → E N → ℂ)) (P : MvPolynomial (w772616 k R) (E N → ℂ)) : ℂ :=
  eval (fun (v : w772616 k R) (x : E N) => v489123 (fun i (u : E N → ℂ) y => fderiv ℂ u y (Pi.single (e i) 1)) v.2 (p.2 v.1) x / (v236714 v.2 : ℂ)) P p.1
section
variable (X : Box N s κ) {R k : ℕ} (e : Fin R → Fin N) (c : ℕ) (𝓕 : Filter (E N × (Fin k → E N → ℂ)))
def w017811 : Prop := ∀ i, ∀ S ∈ 𝓕, ∀ᶠ p in 𝓕, ∃ z, (X.β i p.1, z) ∈ S ∧ ∀ l, z l ∘ X.β i =ᶠ[𝓝 p.1] p.2 l
def w763203 : Prop := ∀ i, ∀ S ∈ 𝓕, ∀ᶠ p in 𝓕, ∀ x ∈ X.V, X.β i x = p.1 → ∃ z, (x, z) ∈ S ∧ ∀ l, p.2 l ∘ X.β i =ᶠ[𝓝 x] z l
def w287700 (U : Set (E N)) (P : MvPolynomial (w772616 k R) (E N → ℂ)) : Prop := v080436 c P ∧ (∀ α, AnalyticOnNhd ℂ (P.coeff α) U) ∧ (∃ α, ∃ x ∈ U, P.coeff α x ≠ 0) ∧
  ∀ᶠ p in 𝓕, p.1 ∈ U → w934057 e p P = 0
def w859874 : Prop := ∀ U ⊆ B N, IsOpen U → IsConnected U → X.μ U ≠ 0 → ∀ P, w287700 e c 𝓕 U P → ∃ P', P'.support ⊆ P.support ∧ w287700 e c 𝓕 (B N) P'
end
variable {X : Box N s κ} (L : w528174 W X)
def w936480 (W : w689164) := ∀ K : W.F, w949109 K → Σ m : w558391 W.s W.d K, {j : m.S.ι // m.y j ≠ 0}
def w879198 (O : W.V) (μ : w936480 W) {r : ℕ} (ψ : E r → E N) : Prop := ∀ (K : W.F) (k : w949109 K) (b : w740453 W N) (q : (μ K k).1.S.ι → b.A), L.tow740453.Le b →
  (∀ i, (q i).1 = (μ K k).1.y i / (μ K k).1.y (μ K k).2) → ∃ (σ : W.Ω ≃ₐ[ℂ] W.Ω) (n : ℕ), w949109 (W := W) (K.map (σ : W.Ω →ₐ[ℂ] W.Ω)) ∧ w806956 O (K.map (σ : W.Ω →ₐ[ℂ] W.Ω)) n ∧
    ∀ᵐ t ∂X.X.T (B r) ψ, ψ t ∈ b.U → n ≤ Module.finrank ℂ (LinearMap.range (fderiv ℂ (fun u i => b.ι (q i) (ψ u)) t).toLinearMap)
end
def w655437 : Prop := ∀ (W : w689164) (N s κ : ℕ) (X : Box N s κ) (L : w528174 W X) (K : W.F) (R : ℕ) (f : w196953 W K R) (e : Fin R → Fin N) (k c : ℕ) (𝓕 : Filter (E N × (Fin k → E N → ℂ))),
  (∀ i, f.t i = L.t (e i)) → (∀ j ∉ Set.range e, (L.t j).1 ∈ K) → (∀ a, (W.s ^ L.m.b) a ∈ K ↔ a ∈ K) →
  Tendsto Prod.fst 𝓕 (MeasureTheory.ae X.μ) → (∀ᶠ p in 𝓕, ∀ i, AnalyticAt ℂ (p.2 i) p.1) →
  w017811 X 𝓕 ∨ w763203 X 𝓕 ∧ w859874 X e c 𝓕 →
  ∃ Z : Set (Fin k → w632181 W R), f.w386868 c Z ∧ ∀ Y : Finset W.Ω, ∃ b : w740453 W N, L.tow740453.Le b ∧ ↑Y ⊆ (b.A : Set W.Ω) ∧ X.μ b.U ≠ 0 ∧
    (∀ P : MvPolynomial (w772616 k R) b.A, v080436 c P → ((∀ z ∈ Z, aeval (v325187 z) P = 0) ↔ ∀ᶠ p in 𝓕, p.1 ∈ b.U → w934057 e p (MvPolynomial.map b.ι.toRingHom P) = 0)) ∧
    ∀ n (Q : Fin n → MvPolynomial (w772616 k R) b.A) (g : Fin n → E N → ℂ), (∀ i, v080436 c (Q i) ∧ AnalyticOnNhd ℂ (g i) b.U) →
      (∀ᶠ p in 𝓕, p.1 ∈ b.U → ∑ i, g i p.1 * w934057 e p (MvPolynomial.map b.ι.toRingHom (Q i)) = 0) →
      LinearIndependent W.Ω (fun i (z : Z) => aeval (v325187 z.1) (Q i)) → ∀ i, Set.EqOn (g i) 0 b.U
def v691239 (H : w954675) : Prop := w558847 fun {W K R} f => ∀ K₀, H W K₀ → ¬ K₀ ≤ K → ∃ (ω : Fin R → W.Ω) (b : ℕ) (c : ℂ), ω ≠ 0 ∧ 0 < b ∧ (∀ i j, f.D i (ω j) = f.D j (ω i)) ∧
  ∀ i, ∑ j, (W.s ^ b) (ω j) * f.D i ((W.s ^ b) (f.t j)) = c • ω i

structure w704127 where
  W : w689164
  O : W.V
  K : W.F
  R : ℕ
  s : ℕ
  κ : ℕ
  r : ℕ
  j : ℕ
  X : Box (R + s) s κ
  L : w528174 W X
  f : w196953 W K R
  μ : w936480 W
  S : w823593 X (r + j) fun ψ => w812906 X r j (B _) ψ ∧ w879198 L O μ ψ
  fr : (∀ i, f.t i = L.t (Fin.castAdd s i)) ∧ (∀ i, (L.t (Fin.natAdd R i)).1 ∈ K ∧ ∀ x ∈ B _, X.q x i = x (Fin.natAdd R i)) ∧
    ∀ a, (W.s ^ L.m.b) a ∈ K ↔ a ∈ K
  hyp : v527894 O ∧ v192946 K ⊤ ∧ w069822 K ⊤ ∧ w377504 O ⊤ ∧ w806956 O ⊤ (r + j) ∧ ∀ T, w949109 T → w806956 O T 0 → w627172 T = 0
def w001552 (H : w954675) (h : w384056) : Prop := ¬ w710748 H h → Nonempty w704127
def w259598 : Prop := ∀ (D : w704127) (Z : v528738 D.X), D.f.v722125 → ¬ w860751 Z
def w649498 : Prop := ∀ D : w704127, ¬ v810589 D.S
theorem v791119 {H h} (a : w001552 H h) (w086941 : v896959) (e : w565871) (w609940 : w854589) (w042391 : w259598) (w136255 : w649498) : w710748 H h := by
  by_contra n
  obtain ⟨D⟩ := a n
  obtain ⟨Z⟩ := w086941 _ _ _ D.X
  exact (e _ _ _ _ _ _ _ D.S Z fun _ p => p.1).elim (w136255 D) (w042391 D Z (w609940 _ _ _ D.f D.hyp.2.1 D.hyp.2.2.1))

end w957154.W
