import P.M81157

set_option autoImplicit false
noncomputable section
namespace w581521.w397618
open Matrix MvPolynomial
open scoped Classical

abbrev w340002 := algebraicClosure ℚ ℂ
def w954675 {X : Type} [MulAction ℂˣ X] (j : ℕ) (f : X → ℂ) : Prop := ∀ (s : ℂˣ) x, f (s • x) = s.1 ^ j * f x
structure w534253 where
  X : Type
  [sc : MulAction ℂˣ X]
  R : Type
  [ring : CommRing R]
  [dom : IsDomain R]
  [alg : Algebra w340002 R]
  [w225675 : IsIntegrallyClosed R]
  ev : X → R →ₐ[w340002] ℂ
  w779923 : ∀ f : R, ∃ (N : ℕ) (g : ℕ → R), (∀ j, w954675 j (ev · (g j))) ∧ f = ∑ j ∈ Finset.range N, g j
  ind : ∀ s : Set R, LinearIndepOn w340002 id s → LinearIndepOn ℂ (fun f x => ev x f) s
  Ω : Type
  [w397363 : Field Ω]
  [w749369 : Algebra R Ω]
  [w348245 : IsFractionRing R Ω]
  F : Type
  [w461042 : Field F]
  φ : F →+* Ω
  w101846 : ∀ a, a ∈ φ.range ↔ ∃ (j : ℕ) (f g : R), w954675 j (ev · f) ∧ w954675 j (ev · g) ∧ a = algebraMap R Ω f / algebraMap R Ω g
  G : Type
  [grp : Group G]
  [act : MulAction G X]
  w067924 : ∀ (g : G) (s : ℂˣ) (x : X), g • s • x = s • g • x
  ρ : G →* (R ≃ₐ[w340002] R)
  w231077 : ∀ g f x, ev (g • x) (ρ g f) = ev x f
  Op : Set (Subgroup G)
  up : ∀ A ∈ Op, (∀ B, A ≤ B → B ∈ Op) ∧ (∀ B ∈ Op, A ⊓ B ∈ Op) ∧ ∀ g, A.map (MulAut.conj g).toMonoidHom ∈ Op
  w955998 : ∀ f, ∃ A ∈ Op, ∀ g ∈ A, ρ g f = f
  n : ℕ
  k : ℕ
  kpos : 0 < k
  d : Module.Basis (Fin n) F (Derivation ℤ F F)
  ν : R
  w450665 : ν ≠ 0 ∧ w954675 1 (ev · ν)
  h : Fˣ
attribute [instance] w534253.sc w534253.ring w534253.dom w534253.alg w534253.w225675 w534253.w397363 w534253.w749369 w534253.w348245 w534253.w461042 w534253.grp w534253.act
namespace w534253
variable (T : w534253)
abbrev ι : T.R →+* T.Ω := algebraMap _ _
abbrev v593690 (j : ℕ) (f : T.R) : Prop := w954675 j (T.ev · f)
def w907786 (t : Fin T.n → T.F) : T.Ω := T.ι T.ν * T.φ (T.h * (Matrix.of fun a b => T.d a (t b)).det ^ T.k)
def ext (Φ : T.R ≃+* T.R) : T.Ω ≃+* T.Ω := IsFractionRing.ringEquivOfRingEquiv Φ
def w926396 (σ : ℂ ≃+* ℂ) (Φ : T.R ≃+* T.R) : Prop := (∀ (a : w340002) x, T.ev x (Φ (algebraMap w340002 _ a)) = σ a) ∧
  (∀ j f, T.v593690 j f → T.v593690 j (Φ f)) ∧ ∀ t t' : Fin T.n → T.F, (∀ b, T.φ (t' b) = T.ext Φ (T.φ (t b))) → T.w907786 t' = T.ext Φ (T.w907786 t)
def w878729 : Prop := ∀ g, T.w926396 (.refl ℂ) (T.ρ g).toRingEquiv
def v062926 (A : Subgroup T.G) : Set T.R := {f | ∀ g ∈ A, T.ρ g f = f}
def w737117 (σ : ℂ ≃+* ℂ) (Φ : T.R ≃+* T.R) (A : Subgroup T.G) (x x' : T.X) : Prop := ∀ f ∈ T.v062926 A, T.ev x' (Φ f) = σ (T.ev x f)
def w169058 (x : T.X) (t₀ : T.R) (t : Fin T.n → T.R) (τ : T.R →ₐ[w340002] MvPowerSeries (Fin T.n) ℂ) : Prop :=
  (∀ f, MvPowerSeries.constantCoeff (τ f) = T.ev x f) ∧ τ t₀ = .C (T.ev x t₀) ∧ ∀ b, τ (t b) = .C (T.ev x (t b)) + .X b
structure w558391 where
  κ : Type
  [fin : Fintype κ]
  z : κ → T.R
  w617143 : ∀ i, T.v593690 1 (z i)
  Γ : Subgroup T.G
  op : Γ ∈ T.Op ∧ ∀ A ∈ T.Op, A.relIndex Γ ≠ 0
  full : ∀ f, f ∈ T.v062926 Γ ↔ f ∈ Algebra.adjoin w340002 (Set.range z)
  free : ∀ g ∈ Γ, ∀ (x : T.X) (s : ℂˣ), g • x = s • x → g = 1
  sep : ∀ A ∈ T.Op, A ≤ Γ → ∀ x x', T.w737117 (.refl ℂ) (.refl _) A x x' → ∃ g ∈ A, x' = g • x
  e : ℕ
  χ : Finset (κ →₀ ℕ)
  w872670 : 0 < e ∧ ∀ c ∈ χ, c.degree = e
  w715738 : ∀ w : κ → ℂ, (∃ x, w = fun i => T.ev x (z i)) ↔ (∃ c ∈ χ, ∀ i ∈ c.support, w i ≠ 0) ∧
    ∀ P : MvPolynomial κ w340002, aeval z P = 0 → aeval w P = 0
  J : (Fin (T.n + 1) → κ) → T.R
  jac : ∀ I (t : Fin T.n → T.F), (∀ b, T.φ (t b) = T.ι (z (I b.succ)) / T.ι (z (I 0))) →
    T.ι (J I) = T.ι (z (I 0)) ^ (T.k * (T.n + 1)) * T.w907786 t
  w353905 : ∀ I, J I ∈ T.v062926 Γ
  w729444 : ∀ x, ∃ I, T.ev x (z (I 0) * J I) ≠ 0 ∧ ∃! τ, T.w169058 x (z (I 0)) (fun b => z (I b.succ)) τ
attribute [instance] w558391.fin
variable {T} (m : T.w558391) (V : ValuationSubring ℂ) (K : IntermediateField ℚ ℂ)
def w558391.v454453 (c : m.κ →₀ ℕ) : T.R := c.prod fun i j => m.z i ^ j
def w220534 (T : w534253) (V : ValuationSubring ℂ) (K : IntermediateField ℚ ℂ) : Subring T.R :=
  ((V.toSubring ⊓ K.toSubalgebra.toSubring).comap (algebraMap w340002 ℂ)).map (algebraMap w340002 T.R)
def w558391.A : Subring T.R := .closure ((T.w220534 V K : Set T.R) ∪ Set.range m.z)
def w558391.w388782 : Prop := ∀ i, ∃ (N : ℕ) (a : (m.κ →₀ ℕ) → m.A V ⊤), m.z i ^ N = ∑ c ∈ m.χ, (a c).1 * m.v454453 c
def w558391.v657442 : Ideal (m.A V K) := .span {a | ∃ b : w340002, V.valuation (b : ℂ) < 1 ∧ a.1 = algebraMap w340002 T.R b}
def w558391.B (A : Subgroup T.G) : Subring T.R := .closure {f | f ∈ T.v062926 A ∧ IsIntegral (m.A V ⊤) f}
def w558391.w300491 (x : T.X) : Prop := (∀ i, T.ev x (m.z i) ∈ V) ∧ ∃ c ∈ m.χ, V.valuation (T.ev x (m.v454453 c)) = 1
def w558391.w217210 (A : Subgroup T.G) (x x' : T.X) : Prop := m.w300491 V x ∧ m.w300491 V x' ∧ ∀ f ∈ m.B V A, V.valuation (T.ev x f - T.ev x' f) < 1
def w558391.w862183 (A : Subgroup T.G) : Prop := ∃ l : m.A V ⊤ ≤ m.B V A, ∀ c ∈ m.χ, ∀ a : m.A V ⊤, a.1 = m.v454453 c →
  (Localization.awayMap (Subring.inclusion l) a).Etale ∧ (Localization.awayMap (Subring.inclusion l) a).Finite
def w558391.v878938 (w : ValuationSubring T.Ω) : Prop := ∀ a : m.A V ⊤, T.ι a.1 ∈ w ∧ (w.valuation (T.ι a.1) < 1 ↔ a ∈ m.v657442 V ⊤)
def w558391.v282432 : Prop := FiniteDimensional ℚ K ∧ ∀ s : Set T.R, s ⊆ m.A ⊤ K → LinearIndepOn (T.w220534 ⊤ K) id s → LinearIndepOn w340002 id s
def w558391.v542217 (x : T.X) : Prop := ∀ i, T.ev x (m.z i) ∈ K
structure w558391.w767388 (π : Matrix (Fin (T.n + 1)) m.κ ℤ) (s : m.κ → ℤ) (p : ℕ) : Prop where
  w420516 : V.valuation p < 1 ∧ ∀ a ∈ K, V.valuation a < 1 → a / p ∈ V
  w844389 : (m.v657442 V ⊤).IsPrime
  w942729 : ∀ K', K ≤ K' → ∀ c ∈ m.χ, ∀ (a : m.A V K') (l : T.w220534 V K' ≤ m.A V K'), a.1 = m.v454453 c →
    ((algebraMap (m.A V K') (Localization.Away a)).comp (Subring.inclusion l)).Smooth
  gen : (∀ I, m.J I ∈ m.A V K) ∧ ∀ c ∈ m.χ, ∃ (N : ℕ) (a : (Fin (T.n + 1) → m.κ) → m.A V K), m.v454453 c ^ N = ∑ I, (a I).1 * (m.z (I 0) * m.J I)
  w344779 : ∃ x, m.w300491 V x
  w368920 : ∀ K', K ≤ K' → ∀ c ∈ m.χ, ∀ I (a : m.A V K') (l : T.w220534 V K' ≤ m.A V K') (y : Fin (T.n + 1) → m.A V K'),
    a.1 = m.v454453 c * (m.z (I 0) * m.J I) → (∀ b, (y b).1 = m.z (I b)) →
    ((algebraMap (m.A V K') (Localization.Away a)).comp (eval₂Hom (Subring.inclusion l) y)).Etale
  w187008 : ∃ S, LinearIndepOn w340002 id S ∧ ∀ K', K ≤ K' → ∀ f, f ∈ m.A V K' ↔ f ∈ Submodule.span (T.w220534 V K') S
  w853816 : let x := π.map (Int.cast : ℤ → T.R) *ᵥ m.z
    let A₀ := Subring.closure ((T.w220534 V K : Set T.R) ∪ Set.range x)
    AlgebraicIndependent w340002 x ∧ (∀ i, IsIntegral A₀ (m.z i)) ∧ ∀ D : m.A V ⊤,
      D.1 = Polynomial.aeval (∑ i, s i • m.z i) (minpoly A₀ (∑ i, s i • m.z i)).derivative →
        D ∉ m.v657442 V ⊤ ∧ ∀ i, D.1 * m.z i ∈ Algebra.adjoin A₀ {∑ i, s i • m.z i}
def w274932 (P : ℕ → ValuationSubring ℂ → Prop) : Prop :=
  ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ → ∀ V : ValuationSubring ℂ, V.valuation p < 1 → P p V
def w558391.v463352 (m' : T.w558391) (g : T.G) : Prop := (∀ f, T.ρ g f ∈ m'.B V ⊥ ↔ f ∈ m.B V ⊥) ∧ ∀ x, m'.w300491 V (g • x) ↔ m.w300491 V x
def w558391.v494048 (m' : T.w558391) (p : ℕ) (g : T.G) (x : T.X) (w : ℤ) : Prop :=
  m.w300491 V x ∧ ∃ s : ℂˣ, V.valuation s.1 = V.valuation p ^ (-w) ∧ m'.w300491 V (s • g • x)
end w534253

structure w057085 (T : w534253) (D : w063846) where
  pr : T.X → w295602 D.n ℝ
  mat : T.G →* w427199 D.n ℚ
  im : Set.range pr = D.X ∧ ∀ x x', pr x = pr x' ↔ ∃ s : ℂˣ, x' = s • x
  inj : Function.Injective mat ∧ ∀ α, α ∈ Set.range mat ↔ ∃ d, w933418.w940399 D D d α
  eqv : ∀ g x, pr (g • x) = w933418.v159054 (mat g) (pr x)
  op : ∀ A, A ∈ T.Op ↔ ∃ M, 0 < M ∧ ∀ g, ∀ γ ∈ D.w499190 M, mat g = w933418.w277309 γ.1 → g ∈ A
  can : T.w878729 ∧ T.n = w293545 D.L D.y₀
  sec : w295602 D.n ℝ → T.X
  sc : ∀ y ∈ D.X, pr (sec y) = y ∧ ∀ g, ∃ s : ℂˣ, sec (w933418.v159054 (mat g) y) = s • g • sec y ∧ s.1 = D.w825404 (w933418.v083616 (mat g)) y ^ T.k
  w357546 : ∀ M j (f : w295602 D.n ℝ → ℂ), 0 < M → (D.w387038 M (T.k * j) f ↔ ∃ (l : ℕ) (c : Fin l → ℂ) (g : Fin l → T.R), (∀ i, T.v593690 j (g i) ∧
    ∀ a, ∀ γ ∈ D.w499190 M, mat a = w933418.w277309 γ.1 → T.ρ a (g i) = g i) ∧ ∀ y ∈ D.X, f y = ∑ i, c i * T.ev (sec y) (g i))
structure Is {T : w534253} {D D' : w063846} (o : w057085 T D) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (C : D'.v410370) (M : ℕ) (m : T.w558391) : Prop where
  w499190 : ∀ g, g ∈ m.Γ ↔ ∃ γ ∈ D'.w499190 M, α * o.mat g = w933418.w277309 γ.1 * α
  w644741 : ∃ (a : ℕ) (e : m.κ ≃ (Fin (a + 1) → Fin (C.r M))), (∀ x, ∃ s : ℂ, ∀ i, T.ev x (m.z i) = s * ∏ j, C.θ M (w933418.v159054 α (o.pr x)) (e i j)) ∧
    (∀ A ∈ C.𝒯 M, A.card ≤ m.e) ∧ ∀ c, c ∈ m.χ ↔ c.degree = m.e ∧ ∃ A ∈ C.𝒯 M, ∀ l ∈ A, ∃ i ∈ c.support, ∃ j, e i j = l
  w083164 : ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ σ y y' u, σ ζ = ζ → C.w180751 σ y y' u → w217210 M (u M) 1 → ∃ Φ, T.w926396 σ Φ ∧ (∀ i, Φ (m.z i) = m.z i) ∧
    ∀ N (A : Subgroup T.G), 0 < N → (∀ g, ∀ γ ∈ D'.w499190 N, α * o.mat g = w933418.w277309 γ.1 * α → g ∈ A) → ∀ x x' v,
      C.w180751 σ (w933418.v159054 α (o.pr x)) (w933418.v159054 α (o.pr x')) v → w217210 (M * N) (v (M * N)) (u (M * N)) → ∃ s : ℂˣ, T.w737117 σ Φ A x (s • x')
def w930257 : Prop := ∀ (D : w063846) (l : ℕ) (D' : Fin l → w063846) (C : ∀ i, (D' i).v410370) (α : ∀ i, Matrix (Fin (D' i).n) (Fin D.n) ℚ) (M : Fin l → ℕ),
  0 < l → (∀ i, (∃ d, w933418.w940399 D (D' i) d (α i)) ∧ 0 < M i ∧ 3 ∣ M i) → ∃ (T : w534253) (o : w057085 T D), ∀ i, ∃ m, Is o (α i) (C i) (M i) m

open w534253
def w536639 : Prop := ∀ (T : w534253) (m : T.w558391), ∃ K₀ π s, m.v282432 K₀ ∧ ∀ K, K₀ ≤ K → FiniteDimensional ℚ K →
  m.v282432 K ∧ w274932 fun p V => m.w767388 V K π s p
def w552517 : Prop := ∀ (T : w534253) (m : T.w558391) V K π s (p : ℕ), p.Prime → m.v282432 K → m.w767388 V K π s p → ∀ A ∈ T.Op, A ≤ m.Γ →
  (A.subgroupOf m.Γ).Normal → (¬ p ∣ A.relIndex m.Γ ∨ ∃ x I τ, m.w300491 V x ∧ m.v542217 w340002 x ∧ V.valuation (T.ev x (m.z (I 0) * m.J I)) = 1 ∧
    T.w169058 x (m.z (I 0)) (fun b => m.z (I b.succ)) τ ∧ ∀ f ∈ m.B V A, ∀ a, MvPowerSeries.coeff a (τ f) ∈ V) → m.w862183 V A
def w019460 : Prop := ∀ (T : w534253) (m m' : T.w558391) V K π s π' s' (p : ℕ) g, T.w878729 → p.Prime → m.v282432 K → m'.v282432 K → m.w767388 V K π s p →
  m'.w767388 V K π' s' p → ∀ A ∈ T.Op, A ≤ m.Γ → A.map (MulAut.conj g).toMonoidHom ≤ m'.Γ → m.w862183 V A →
    m'.w862183 V (A.map (MulAut.conj g).toMonoidHom) → (∀ x, (∃ s : ℂˣ, m.w300491 V (s • x)) ↔ ∃ s : ℂˣ, m'.w300491 V (s • g • x)) → m.v463352 V m' g
def w911734 : Prop := ∀ (T : w534253) (m : T.w558391) V K π s (p : ℕ), p.Prime → m.v282432 K → m.w767388 V K π s p → m.w388782 V → ∀ A ∈ T.Op, A ≤ m.Γ →
  m.w862183 V A → ∀ w w', m.v878938 V w → m.v878938 V w' → ∀ f ∈ m.B V A, w.valuation (T.ι f) < 1 → w'.valuation (T.ι f) < 1

end w581521.w397618
