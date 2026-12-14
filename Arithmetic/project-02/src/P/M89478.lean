import P.M66492
import P.M90412
import P.M45727

noncomputable section

namespace w439130.w893729

open Module w902588 IntermediateField NumberField w848704 MvPolynomial
open scoped Classical

def ht {ι : Type} [Finite ι] (a : ι → w687479) : ℝ := v319926 fun o : Option ι => o.elim 1 a

abbrev up {E : Type} [Field E] [Algebra E w687479] (a : E) : w687479 := algebraMap E w687479 a

def w231743 (E : Type) [Field E] [Algebra E w687479] (a : w687479) : Prop := ∃ c : E, up c = a

structure Ext (E : Type) [Field E] [NumberField E] [Algebra E w687479] where
  inf : InfinitePlace E → AbsoluteValue w687479 ℝ
  fin : FinitePlace E → AbsoluteValue w687479 ℝ
  inf_eq : ∀ v (a : E), inf v (up a) = v a
  w427449 : ∀ v (a : E), fin v (up a) = v a

def Ext.v333875 {E : Type} [Field E] [NumberField E] [Algebra E w687479] (T : Ext E) (φ : AbsoluteValue w687479 ℝ → ℝ) : ℝ :=
  ∑ v, v.mult * φ (T.inf v) + ∑ᶠ v, φ (T.fin v)

structure w209440 (F K : Type) [Field F] [Algebra F w687479] [Field K] [Algebra w687479 K] (n : ℕ) where
  ρ : (w687479 ≃ₐ[F] w687479) →* (K ≃+* K)
  z : Fin 2 → K
  G : MvPolynomial (Fin 2) w687479
  w144029 : ∀ γ c, ρ γ (algebraMap w687479 K c) = algebraMap w687479 K (γ c)
  fix : ∀ γ i, ρ γ (z i) = z i
  w284285 : w285463.w486150 n z G
  rat : ∀ m, w231743 F (G.coeff m)

variable {F K : Type} [Field F] [Algebra F w687479] [Field K] [Algebra w687479 K] {n : ℕ} (C : w209440 F K n)

def w209440.H : ℝ := ht fun m : C.G.support => C.G.coeff m

def w209440.v542217 (E : Type) [Field E] [Algebra E w687479] (φ : K) : Prop := ∀ γ, (∀ a : E, γ (up a) = up a) → C.ρ γ φ = φ

def v673867 (n₀ n₁ : ℕ) : Finset ℕ := {2, n₀, n₁, 2 * n₀ + n₁ - 1, 2 * n₀ + n₁ + 1}

def w678714 {s r n' : ℕ} (p : Fin n' → MvPolynomial (Fin s) ℤ) (b : Fin s → w687479) (u : Fin r → Fin s → w687479) : Prop :=
  n' + r = s ∧ LinearIndependent w687479 u ∧ LinearIndependent w687479 (fun j i => aeval b (pderiv i (p j))) ∧
    ∀ j, aeval b (p j) = 0 ∧ ∀ a, ∑ i, u a i * aeval b (pderiv i (p j)) = 0

section

variable (g n₀ n₁ N₀ m : ℕ) (X : Frame w687479 K) {s : ℕ} (b : Fin s → w687479) (e : ∀ w, Fin (dim g w) → K)

def w881399 {k K : Type} [Field k] [Field K] [Algebra k K] (v : k → ℝ) (X : Frame k K) {s r : ℕ} (b : Fin s → k) (w : ℕ)
    (f : Fin r → K) (Q : Fin r → w877358 k K) : ℝ :=
  v (Matrix.of fun i j => (Q j).val (f i)).det * ∏ j, (⨅ l, v ((Q j).val X.x - b l)) ^ w

structure v721114 [NumberField F] (A₀ : ℝ) : Prop where
  branch : v782116 X b
  card : v957260 X + s ≤ N₀
  ne : ∀ i, b i ≠ 0
  w050415 : ∀ (γ : w687479 ≃ₐ[F] w687479) i, ∃ j, γ (b i) = b j
  rat : C.v542217 F X.x ∧ ∀ w ∈ v673867 n₀ n₁, ∀ j, C.v542217 F (e w j)
  height : ht b ≤ A₀ * (C.H + 1)
  w305471 : ∃ M : ℕ, M ≠ 0 ∧ Real.log M ≤ finrank ℚ F * (A₀ * (C.H + 1)) ∧ ∀ v : AbsoluteValue w687479 ℝ,
    IsNonarchimedean v → v (N₀.factorial : w687479) = 1 → ∀ w ∈ v673867 n₀ n₁, w623087 v X b w (e w) (-Real.log (v M))

def w076759 {r : ℕ} (u : Fin r → Fin s → w687479) (ε A : ℝ) : Prop := ∀ f : Fin (dim g m) → K,
  Submodule.span w687479 (.range f) = X.R m 0 → ∃ Z : Finset w687479, ∀ (E : Type) [Field E] [NumberField E]
  [Algebra E w687479] (T : Ext E) (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) E)
  (q : Fin g → E) (h : ℝ) (y l : AbsoluteValue w687479 ℝ → ℝ), (∀ a ∈ Z, w231743 E a) →
  (∀ ν, q ν ≠ 0 ∧ ∀ w ∈ v673867 n₀ n₁, (c ν w).det ≠ 0 ∧ ∀ i, ht (fun j => up (c ν w i j)) ≤ h) →
  ht (fun ν => up (q ν)) ≤ h → (∀ a, ht (u a) ≤ h) →
  (Function.support fun v => y (T.fin v)).Finite → (Function.support fun v => l (T.fin v)).Finite →
  (∀ v ∈ Set.range T.inf ∪ Set.range T.fin, ∀ Q : Fin (dim g m) → w877358 w687479 K, (∀ j, (Q j).v494659 0 X.x) →
    Real.exp (l v) * w881399 v X b m f Q ≤ 1) →
  (∀ v, (2 * g - 2) * v798554 (T.inf v) b u r ≤ y (T.inf v)) →
  (∀ v, (2 * g - 2) * v798554 (T.fin v) b u r ≤ y (T.fin v) ∨ T.fin v (N₀.factorial : w687479) = 1 ∧ ∃ (ν : Fin g) (θ : ℝ),
    0 ≤ θ ∧ v692232 (T.fin v) X b n₀ n₁ (fun w i => ∑ j, up (c ν w i j) • e w j) (up (q ν)) ν u 0 θ ∧
    (2 * g - 2) * (θ + v798554 (T.fin v) b u r - v798554 (T.fin v) b u 1) + 3 * ν * v918804 (T.fin v) (up (q ν)) ≤ y (T.fin v)) →
    T.v333875 l ≤ m * (m - 1) / 2 * T.v333875 y + finrank ℚ E * (A + ε * h)

end

def v724242 : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (n₀ n₁ N₀ : ℕ) (A₀ : ℝ), 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧
  ∃ A : ℕ → ∀ s n', (Fin n' → MvPolynomial (Fin s) ℤ) → ℝ → ℝ, ∀ (F K : Type) [Field F] [NumberField F]
    [Algebra F w687479] [Field K] [Algebra w687479 K] [w030724 w687479 K] (C : w209440 F K n), w236986 w687479 K = g →
    ∃ (X : Frame w687479 K) (s : ℕ) (b : Fin s → w687479) (e : ∀ w, Fin (dim g w) → K), v721114 C g n₀ n₁ N₀ X b e A₀ ∧
      ∀ m ≥ 2, ∀ (r n' : ℕ) p (u : Fin r → Fin s → w687479), w678714 p b u → ∀ ε > 0,
        w076759 g n₀ n₁ N₀ m X b e u ε (A₀ * (C.H + 1) + A m s n' p ε)

section

variable (X : Frame w687479 K)

def w070328 (V : ValuationSubring K) (v : AbsoluteValue w687479 ℝ) : Prop := ∀ a, algebraMap w687479 K a ∈ V ↔ v a ≤ 1

def w483372 (A : Set K) (w : ℕ) (φ : K) : Prop := ∃ c ∈ A, ∃ u, φ = c * (X.D u / u) ^ w

def w163250 [NumberField F] (g : ℕ) (l : FinitePlace F) (ν : ℕ) : Prop := ∃ (G : ∀ w, Fin (dim g w) → K)
  (T : Finset (Set K)), (∀ w ≥ 2, Submodule.span w687479 (.range (G w)) = X.R w 0 ∧ ∀ j, C.v542217 F (G w j)) ∧
  ∀ v : AbsoluteValue w687479 ℝ, (∀ a : F, v (up a) ≤ 1 ↔ l a ≤ 1) →
    (∀ w ≥ 2, ∀ (a : Fin (dim g w) → w687479) (U : Finset K), (∀ j, v (a j) ≤ 1) → (∃ j, v (a j) = 1) → ∃ V, w070328 V v ∧
      ∀ u ∈ U, (X.D u / u) ^ w / ∑ j, a j • G w j ∈ V) ∧
    ∀ V, w070328 V v → ∃ θ, θ ≠ 0 ∧ w483372 X V 1 θ ∧ (∀ w ≥ 2, ∀ j, G w j / θ ^ w ∈ V) ∧ ({φ ∈ V | C.v542217 F φ} ∉ T →
      (∀ w ≥ 2, ∀ j, ∃ a, G w j / θ ^ w - algebraMap w687479 K a ∈ V.nonunits) ∧
        ∀ j : Fin (dim g 2), ν ≤ j → w483372 X V.nonunits 2 (G 2 j))

def w837924 (σ : w687479 →+* ℂ) (m : ℕ) (φ : K) : Prop := ∀ (Y : Frame w687479 K) (d p : Polynomial w687479) (i : ℕ),
  C.v542217 F Y.x → 0 < i → Polynomial.aeval (AdjoinSimple.gen w687479 Y.x) p =
    Algebra.trace w687479⟮Y.x⟯ K ((φ * (Y.D X.x * Polynomial.aeval Y.x d) ^ m) ^ i) →
    ∫⁻ T : ℂ, ENNReal.ofReal (‖p.eval₂ σ T‖ ^ (2 / (m * i) : ℝ) / ‖d.eval₂ σ T‖ ^ 2) ≤ 1

end

def w887588 : Prop := ∀ (g d n : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ A : ℝ,
  ∀ (F E K : Type) [Field F] [NumberField F] [Algebra F w687479] [Field E] [NumberField E] [Algebra E w687479] [Field K]
    [Algebra w687479 K] [w030724 w687479 K] (C : w209440 F K n) (X : Frame w687479 K) (r : FinitePlace F →₀ ℕ) (N : ℕ) (s : Fin N → K)
    (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E),
    w231743 F ≤ w231743 E → finrank ℚ F ≤ d → w236986 w687479 K = g → C.v542217 F X.x →
    (∀ l, 2 * g - 2 ≤ r l ∨ ∃ ν, w163250 C X g l ν ∧ 3 * ν ≤ r l) → (∀ j, C.v542217 E (s j)) → LinearIndependent w687479 s →
    Submodule.span w687479 (.range s) = X.R m 0 →
    (∀ v, (γ v).det ≠ 0 ∧ ∀ i (σ : w687479 →+* ℂ), (∀ a : E, ‖σ (up a)‖ = v a) → w837924 C X σ m (∑ j, up (γ v i j) • s j)) →
    (∀ v, (γ' v).det ≠ 0 ∧ ∀ i (v' : AbsoluteValue w687479 ℝ) (V : ValuationSubring K), (∀ a : E, v' (up a) = v a) →
      w070328 V v' → w483372 X V m (∑ j, up (γ' v i j) • s j)) → {v : FinitePlace E | v (γ' v).det ≠ 1}.Finite →
      ∑ v : InfinitePlace E, v.mult * Real.log (v (γ v).det) + ∑ᶠ v : FinitePlace E, Real.log (v (γ' v).det) ≤
        finrank ℚ E * (m ^ 2 / 2 * ((r.sum (fun l k => k * Real.log (Ideal.absNorm l.maximalIdeal.asIdeal)) +
          (2 * g - 2 + ε) * Real.log |(discr F : ℝ)|) / finrank ℚ F + ε * C.H) + A)

end w439130.w893729
