import P.M73250
import P.M89319

noncomputable section

namespace w439130.w893729.v024315

open Module w902588
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ}

abbrev w467740 (F : Type) (ρ : ℕ) : Type := (Fin ρ → F) × F

variable (F) in
def up (e : Fin ρ → Ω) : w467740 F ρ := (fun j => algebraMap Ω F (e j), 0)

def w687699 (κ : Fin ρ → Ω) (g : w467740 F ρ) : F × F := (∑ j, κ j • g.1 j, g.2)

def v231836 (a a' : F → F) (f : F) : F × F := (a f / f, a' f / f)

def v088177 (E P : Set (Fin ρ → Ω)) (G : Set (w467740 F ρ)) (V : ValuationSubring F) (u x σ : F) : Prop :=
  ∃ p ∈ E, (∃ c : Ω, ∃ p₀ ∈ P, p = c • p₀) ∧ ∃ w,
    Submodule.span V G = .span V ((fun e => u • up F e) '' E ∪ {(u / x) • up F p, (w, σ)})

section Base

variable {t : Ω} {V : Type} [AddCommGroup V] [Module Ω V]

def v791119 (ν : w267866 L t → V → ℝ≥0) (ε : Fin r → V) (i : Fin r) : ℝ :=
  w180682 ν (.span Ω (ε '' {j | j ≤ i})) - w180682 ν (.span Ω (ε '' {j | j < i}))

variable (ν : w267866 L t → (Fin r → Ω) → ℝ≥0)

def w258027 (κ : Fin r → Ω) : Prop :=
  ∃ Z : Finset L, ∀ b, ∃ c ∈ Z, ∀ v, ν b v ≤ 1 → b.1 (κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1

def w279396 (ε : Matrix (Fin r) (Fin r) Ω) (m : w267866 L t → Matrix (Fin r) (Fin r) Ω) : Prop :=
  ∀ b, (∀ i j, i < j → m b i j = 0) ∧ w430315 b.1 (ν b) (m b * ε)

def w630835 (Ξ : Matrix (Fin ρ) (Fin r) Ω) (b : w267866 L t) : ℝ :=
  drop (ν b) (ν b ⊔ fun v => Finset.univ.sup fun a => b.1 ((Ξ *ᵥ v) a)) (⊤ : Submodule Ω (Fin r → Ω))

end Base

def w206673 {t : Ω} (ν : w267866 L t → (Fin (r + 1) → Ω) → ℝ≥0) (P : Finset (Fin (r + 1) → Ω)) (a : Ω)
    (ε : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω) : Prop := ∀ b, b.1 a ≠ 1 → ∀ p ∈ P,
  ∀ v ∈ Submodule.span Ω (Set.range fun i : Fin r => ε i.castSucc), ν b p ≤ ν b (p + v)

section w291194

variable {K : Type} [Field K] [Algebra Ω K]

variable (L) in
structure w053146 (t : Ω) (x : K) (A A' : Derivation ℤ K K) : Prop where
  const : ∀ c : L, A (w220534 Ω c) = 0
  w578634 : A (algebraMap Ω K t) = 1
  vert : ∀ c, A' (algebraMap Ω K c) = 0
  one : A' x = 1

structure w681938 {t : Ω} (A A' : Derivation ℤ K K) (κ : Fin r → Ω) (ν : w267866 L t → (Fin r → Ω) → ℝ≥0)
    (P : Finset (Fin r → Ω)) (G : Finset (w467740 K r)) (D w859874 w418122 : v445937 K) : Prop where
  w246212 : w092911 ν (⊤ : Submodule Ω (Fin r → Ω))
  shape : ∀ b V, w165908 b.1 V → ∃ u θ x, v893965 D V u ∧ v893965 w859874 V θ ∧ v893965 (-w418122) V x ∧ x ∈ V ∧
    v088177 {v | ν b v ≤ 1} P G V u x (u * θ * x)
  flat : w181039 fun b : w267866 L t => ∀ V, w165908 b.1 V → v893965 w418122 V 1
  log : ∃ Ψ : Finset K, ∀ V, Over L Ω V → ∀ u, v893965 D V u → ∀ g ∈ G,
    w687699 κ g ∈ Submodule.span V ((fun f => u • v231836 A A' f) '' Ψ)

def w916388 (ε : Matrix (Fin r) (Fin r) Ω) (e : Basis (Fin (r + 1)) K (w467740 K r)) : Prop :=
  (∀ i, e i.castSucc = up K (ε i)) ∧ e (Fin.last r) = (0, 1)

variable (L Ω) in
def w081366 (B : v445937 K →ₗ[ℚ] v445937 K →ₗ[ℚ] ℝ) (H : v445937 K) : Prop := ∀ E, w618655 L Ω E → 0 ≤ B H E

variable (L) in
structure w306008 (t : Ω) (B : v445937 K →ₗ[ℚ] v445937 K →ₗ[ℚ] ℝ) (D w859874 w418122 : v445937 K) (z : ℝ) : Prop where
  w762640 : w081366 L Ω B D
  w396091 : w081366 L Ω B w859874
  w511031 : B (v892529 K t) (v892529 K t) = 0
  fL : 0 < B (v892529 K t) w859874
  w169090 : 0 ≤ B w859874 w859874
  w461042 : B (v892529 K t) w418122 = 0
  w396564 : B D w418122 = 0
  w441269 : B w859874 w418122 = 0
  w857780 : -z ≤ B w418122 w418122

end w291194

variable (Ω F ρ r) in
structure Ext where
  X : Frame Ω F
  a : Derivation ℤ F F
  h : Fin ρ → F
  κ : Fin ρ → Ω
  Ξ : Matrix (Fin r) (Fin ρ) Ω
  l : Finset F
  k : ℕ

variable (Ω F ρ) in
structure w702225 where
  g : w467740 F ρ
  s : F
  e : Fin ρ → Ω
  c : Ω
  φ : F

def w702225.w942729 (c : Ω) (i : w702225 Ω F ρ) : w702225 Ω F ρ := ⟨c • i.g, c • i.s, c • i.e, c * i.c, i.φ⟩

def w702225.v481252 (j : w205338 Ω F F) (i : w702225 Ω F ρ) : w702225 Ω F ρ :=
  ⟨(j.σ ∘ i.g.1, j.σ i.g.2), j.σ i.s, j.τ ∘ i.e, j.τ i.c, j.σ i.φ⟩

def w702225.v157470 (m : Matrix (Fin ρ) (Fin ρ) Ω) (i : w702225 Ω F ρ) : w702225 Ω F ρ :=
  ⟨(i.g.1 ᵥ* m.map (algebraMap Ω F), i.g.2), i.s, i.e ᵥ* m, i.c, i.φ⟩

variable (L) in
def w714403 (t : Ω) (X : Frame Ω F) (l : Finset F) (k : ℕ) : Prop := ∀ b : w267866 L t,
  (∀ q ∈ l, q ∈ X.R 3 0 ∧ w460837 X 3 b.1 q ≤ max 1 (b.1 t) ^ k) ∧ ∀ v ∈ X.R 3 0, w460837 X 3 b.1 v ≤ max 1 (b.1 t) ^ k →
    ∃ c : F → Ω, (∀ q, b.1 (c q) ≤ 1) ∧ v = ∑ q ∈ l, c q • q

def w218967 (X : Frame Ω F) (μ : w877358 Ω F → ℝ) (n : ℤ) (q : F) : ℝ := (v964276 Ω q + n • X.K).sum fun y k => k * μ y

namespace Ext

variable (E : Ext Ω F ρ r)

def v674267 (V : ValuationSubring F) (j : Fin ρ) : F := if E.X.x ∈ V then 0 else E.h j

def v157470 (m : Matrix (Fin ρ) (Fin ρ) Ω) : Ext Ω F ρ r :=
  { E with h := E.h ᵥ* m⁻¹.map (algebraMap Ω F), κ := m *ᵥ E.κ, Ξ := E.Ξ * mᵀ }

variable (L) in
structure Is (t : Ω) (η : Fin ρ → F) (ξ : Fin r → F →ₗ[Ω] Ω) : Prop where
  span : Submodule.span Ω (Set.range η) = E.X.R 2 0
  ind : LinearIndependent Ω η
  dual : ∀ i j, ∑ᶠ y : w877358 Ω F, E.X.v163401 y (E.v674267 y.R i * η j) = if i = j then 1 else 0
  lift : ∃ d : Derivation ℤ Ω Ω, d t = 1 ∧ (∀ c, d (algebraMap L Ω c) = 0) ∧ w076961 d E.a
  pair : ∀ j, E.κ j = w076561 E.X E.a (η j)
  reg : ∀ y : w877358 Ω F, y.v494659 (E.X.K y) (E.a y.v901826 / E.X.D y.v901826 - ∑ j, E.κ j • E.v674267 y.R j)
  w382262 : ∀ a j, E.Ξ a j = ξ a (η j)
  can : w714403 L t E.X E.l E.k

variable (L) in
structure v414455 (t : Ω) (j : w205338 Ω F F) : Prop where
  const : ∀ c, j.τ (algebraMap L Ω c) = algebraMap L Ω c
  base : j.τ t = t
  x : j.σ E.X.x = E.X.x
  a : ∀ f, E.a (j.σ f) = j.σ (E.a f)
  h : ∀ i, j.σ (E.h i) = E.h i
  κ : ∀ i, j.τ (E.κ i) = E.κ i
  Ξ : ∀ a i, j.τ (E.Ξ a i) = E.Ξ a i
  l : ∀ q ∈ E.l, j.σ q = q

end Ext

section w767388

variable (t : Ω) (E : Ext Ω F ρ r) (n : ℕ) (b : Valuation Ω ℝ≥0) (d : Finset (w702225 Ω F ρ))

def w648733 : Finset (w467740 F ρ) := d.image w702225.g

def w410163 : Finset (Fin ρ → Ω) := d.image w702225.e

def w592866 (V : ValuationSubring F) : V.ValueGroup := d.sup fun i => V.valuation i.s

def v458770 (V : ValuationSubring F) : V.ValueGroup := d.sup fun i => V.valuation i.g.2

def w731930 (V : ValuationSubring F) : V.ValueGroup := max 1 (V.valuation (algebraMap Ω F t)) ^ E.k

def v142819 : Set (Fin ρ → Ω) := {v | ∀ i ∈ d, i.c • v ∈ Submodule.span b.integer (w410163 d : Set (Fin ρ → Ω))}

structure w668408 : Prop where
  base : (∃ i ∈ d, i.c ≠ 0) ∧ Submodule.span Ω (w410163 d : Set (Fin ρ → Ω)) = ⊤
  sec : ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → w592866 d V ^ 3 = E.l.sup V.valuation ^ n ∧
    v458770 d V ^ 3 = E.l.sup V.valuation ^ (n + 1) ∧ ∀ i ∈ d, ∀ j, V.valuation (i.g.1 j - i.g.2 * E.v674267 V j) ≤ w592866 d V

def w514595 (V : ValuationSubring F) : Prop := ∃ u x σ : F, u ≠ 0 ∧ x ≠ 0 ∧ σ ≠ 0 ∧ V.valuation u = w592866 d V ∧ x ∈ V ∧
  v088177 (v142819 b d) (w410163 d) (w648733 d) V u x σ ∧
    V.valuation σ ^ 3 * w731930 t E V = V.valuation (x * u) ^ 3 * E.l.sup V.valuation

def w411677 (V : ValuationSubring F) : Prop :=
  ∀ i ∈ d, w687699 E.κ i.g ∈ Submodule.span V {ω | ∃ i' ∈ d, ∃ i'' ∈ d, ω = i'.s • v231836 E.a E.X.D i''.φ}

variable (L) in
structure w042895 : Prop where
  adm : w668408 E n d
  w253013 : ∀ V, w165908 b V → w514595 t E b d V
  log : ∀ V, w165908 b V → w411677 E d V
  w422886 : ∃ c : L, ∀ v ∈ v142819 b d, b (E.κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1

def w711897 (z y : ℝ) : Prop := ∃ m m' : Matrix (Fin ρ) (Fin ρ) Ω,
  (∀ v ∈ v142819 b d, v ∈ Submodule.span b.integer (Set.range m)) ∧
  (∀ j, m' j ∈ v142819 b d ∧ ∀ a, b ((E.Ξ *ᵥ m' j) a) ≤ 1) ∧ m'.det ≠ 0 ∧
    (2 * w236986 Ω F - 2) * (w553964 (b m'.det) - w553964 (b m.det)) + 3 * z ≤ y

def v148612 (μ : w877358 Ω F → ℝ) : Prop := ∀ (y : w877358 Ω F) (V : ValuationSubring F),
  (∀ f, f ∈ V ↔ y.v494659 0 f ∧ b (y.val f) ≤ 1) → ∃ c : Ω, c ≠ 0 ∧ w553964 (b c) ≤ μ y ∧
    (V.valuation (algebraMap Ω F c) * w592866 d V) ^ 3 * E.l.sup V.valuation ≤ v458770 d V ^ 3 * w731930 t E V

structure v028199 (μ : w877358 Ω F → ℝ) (𝒱 : Finset (ValuationSubring F)) (z : ℝ) : Prop where
  w765667 : ∀ V ∈ 𝒱, w165908 b V
  depth : v148612 t E b d μ
  top : ∀ q ∈ E.X.R (n + 1) 0, q ≠ 0 → (∀ V ∈ 𝒱, V.valuation q = v458770 d V) → w218967 E.X μ (n + 1) q ≤ z
  twist : ∀ q ∈ E.X.R n 0, q ≠ 0 → (∀ V ∈ 𝒱, V.valuation q = w592866 d V) → w218967 E.X μ n q ≤ 0
  can : ∀ q ∈ E.X.R 3 0, q ≠ 0 → (∀ V ∈ 𝒱, V.valuation q = E.l.sup V.valuation) → w218967 E.X μ 3 q ≤ 0

variable (L) in
def w767388 (y : ℝ) : Prop := w042895 L t E n b d ∧ ∃ z μ 𝒱, w711897 E b d z y ∧ v028199 t E n b d μ 𝒱 z

def v441415 (i : w702225 Ω F ρ) : Prop :=
  (∀ V, w165908 b V → i.g ∈ w502884 (w648733 d) V ∧ V.valuation i.s ≤ w592866 d V) ∧
    i.e ∈ Submodule.span b.integer (w410163 d : Set (Fin ρ → Ω)) ∧ b i.c ≤ d.sup fun i' => b i'.c

end w767388

section Model

variable {S : w753444 L} (E : Ext Ω F ρ r) (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (M : w289150 Ω F S) (P : Finset S.w931005)

def w353121 (ξ : Fin r → F →ₗ[Ω] Ω) : ℝ := (2 * w236986 Ω F - 2) * drop (v386819 b (w717762 X b M P))
  (v386819 b (w717762 X b M P) ⊔ fun η => Finset.univ.sup fun a => b (ξ a η)) (X.R 2 0) + 3 * ∑ β ∈ P, M.v725453 β

def w351761 (β : S.w931005) : F := if β ∈ P ∨ S.w224517 β ∈ P then M.par β else 1

structure w524132 (n : ℕ) (G : S.w931005 → F) : Prop where
  w083519 : w076709 M G
  w574403 : w157548 M G = n • X.K
  deg : ∀ i, S.d i + S.val i + 2 < w246623 M G i

structure v976633 (η : Fin ρ → F) (w : Fin ρ → Ω) (io : S.w931005 → Fin ρ) : Prop where
  on : w430315 b (w460837 X 2 b) fun j => (w j)⁻¹ • η j
  ball : w430315 b (v386819 b (w717762 X b M P)) η
  edge : ∀ β ∈ P, S.w224517 β ∉ P
  w224517 : ∀ β, io (S.w224517 β) = io β
  inj : Set.InjOn io P
  width : ∀ β ∈ P, M.par β * M.par (S.w224517 β) = algebraMap Ω F (w (io β))
  one : ∀ j, (∀ β ∈ P, io β ≠ j) → w j = 1
  value : ∀ β ∈ P, ∀ j, ∃ a ∈ M.v129527 β, ∃ a' ∈ M.v129527 β,
    (w j)⁻¹ • η j * M.gen X β ^ 2 - (if j = io β then 1 else 0) = M.par β * a + M.par (S.w224517 β) * a'

structure v249888 (io : S.w931005 → Fin ρ) (f : Fin ρ → F) (lam : S.w931005 → Fin ρ → F) : Prop where
  reg : ∀ β y, M.Over y β → ∀ j, y.v494659 0 ((E.v674267 y.R j - lam β j) / M.gen E.X β)
  w305471 : ∀ β j, M.v β.1 ((lam β j - f j) / M.gen E.X β) ≤ 1
  w126701 : ∀ β j, lam (S.w224517 β) j = lam β j +
    if (β ∈ P ∨ S.w224517 β ∈ P) ∧ j = io β then M.gen E.X β / (M.par β * M.par (S.w224517 β)) else 0

def w991681 (lam : S.w931005 → Fin ρ → F) (β : S.w931005) : w467740 F ρ := (w351761 M P β / M.gen X β) • (lam β, 1)

def v932501 (lam : S.w931005 → Fin ρ → F) (G : S.w931005 → F) (β : S.w931005) (g : w467740 F ρ) (a a' : F) : Prop :=
  ∃ o : Fin ρ → F, (∀ j, o j ∈ M.v129527 β) ∧ g = G β • ((o, 0) + a • w991681 X M P lam β + a' • w991681 X M P lam (S.w224517 β))

structure w062374 (τ : Ω) (lam : S.w931005 → Fin ρ → F) : Prop where
  base : ∀ j, b (τ * E.κ j) ≤ 1
  lift : ∀ β, τ • (∑ j, E.κ j • lam β j - E.a (M.par β) / E.X.D (M.par β)) / M.gen E.X β ∈ M.v129527 β
  keep : ∀ β, ∀ o ∈ M.v129527 β, τ • (E.a o - E.a (M.par β) / E.X.D (M.par β) * E.X.D o) ∈ M.v129527 β

structure w997197 (τ : Ω) (lam : S.w931005 → Fin ρ → F) (G : S.w931005 → F) (d : Finset (w702225 Ω F ρ)) : Prop where
  w739279 : (∀ i ∈ d, i.c = 1) ∧ (w410163 d : Set (Fin ρ → Ω)) = insert 0 (Set.range fun j => Pi.single j 1)
  size : ∀ β (V : ValuationSubring F), (∀ a ∈ M.v129527 β, a ∈ V) → w592866 d V = V.valuation (G β)
  span : ∀ β (V : ValuationSubring F), (∀ a ∈ M.v129527 β, a ∈ V) → w502884 (w648733 d) V = .span V ((G β • ·) ''
    (Set.range (fun j => (Pi.single j 1, 0)) ∪ {w991681 X M P lam β, w991681 X M P lam (S.w224517 β)}))
  base : ∃ i ∈ d, i.φ = algebraMap Ω F τ
  node : ∀ β ∈ S.v259673, ∃ i ∈ d, i.φ = M.par β
  smooth : ∀ β ∉ S.v259673, ∃ i ∈ d, i.φ ∈ M.v129527 β ∧ X.D i.φ ≠ 0 ∧ M.gen X β * X.D i.φ ∈ M.v129527 β ∧
    (M.gen X β * X.D i.φ)⁻¹ ∈ M.v129527 β

end Model

end w439130.w893729.v024315
