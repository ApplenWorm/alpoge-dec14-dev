import P.M84265
import P.M17385
set_option autoImplicit false
noncomputable section
namespace w581521.v783488
open Matrix Complex Filter Topology Metric w810138.w468798 w228282.w468798

structure w207321 where
  κ : Type
  n : Type
  Γ : Type
  [w872919 : Fintype κ]
  [w382465 : DecidableEq κ]
  [fn : Fintype n]
  [w807418 : DecidableEq n]
  [w779923 : Group Γ]
  X : Set (κ → ℂ)
  a : Γ → (κ → ℂ) → κ → ℂ
  ρ : Γ →* Matrix n n ℤ
  w418446 : Matrix n n (MvPolynomial κ ℂ)
  w193074 : Matrix n n (MvPolynomial κ ℂ)
  E : Matrix n n ℂ
  op : IsOpen X
  law : ∀ v ∈ X, a 1 v = v ∧ ∀ γ, a γ v ∈ X ∧ AnalyticAt ℂ (a γ) v ∧ ∀ δ, a (δ * γ) v = a δ (a γ v)
  inv : w193074 * w418446 = 1 ∧ E * E = E
attribute [instance] w207321.w872919 w207321.w382465 w207321.fn w207321.w807418 w207321.w779923
abbrev w612121 (g : w207321) := g.κ
abbrev w768082 (g : w207321) := g.n
abbrev w467740 (g : w207321) := g.Γ
abbrev w541248 (g : w207321) := w612121 g → ℂ
abbrev v460876 (g : w207321) (R : Type) := Matrix (w768082 g) (w768082 g) R
variable {g : w207321}
open Classical in
def w177209 (γ : w467740 g) (v : w541248 g) : w541248 g := if v ∈ g.X then g.a γ v else v
theorem w300216 (γ : w467740 g) {v : w541248 g} (h : v ∈ g.X) : w177209 γ v = g.a γ v := if_pos h
def v014755 (_ : w467740 g) (v : w541248 g) : Prop := v ∈ g.X
def w154094 (R : Type) [CommRing R] (γ : w467740 g) : v460876 g R := (g.ρ γ).map (Int.cast : ℤ → R)
def w919917 (R : Type) [CommRing R] (γ : w467740 g) (b : v460876 g R) : v460876 g R := w154094 R γ * b * w154094 R γ⁻¹
def v173046 (v : w541248 g) (y : v460876 g ℂ) : Prop := (1 - g.E) * g.w193074.map (MvPolynomial.eval v) * y * g.E = 0
def ev (v : w541248 g) (a : v460876 g ℂ) : v460876 g ℂ :=
  (1 - g.E) * g.w193074.map (MvPolynomial.eval v) * a * g.w418446.map (MvPolynomial.eval v) * g.E
def w490032 : Prop := ∀ (g : w207321) (v : w541248 g), w177209 1 v = v ∧ ∀ γ : w467740 g, v014755 γ v → AnalyticAt ℂ (w177209 γ) v ∧ True ∧ True ∧
  ∀ γ' : w467740 g, v014755 γ' (w177209 γ v) ∧ w177209 (γ' * γ) v = w177209 γ' (w177209 γ v)
theorem w345179 : w490032 := fun g v => ⟨by
  by_cases h : v ∈ g.X
  exacts [(w300216 1 h).trans (g.law v h).1, if_neg h], fun γ h => by
  obtain ⟨h1, h2, h3⟩ := (g.law v h).2 γ
  exact ⟨h2.congr ((g.op.eventually_mem h).mono fun _ hy => (w300216 γ hy).symm), trivial, trivial,
    fun δ => by rw [w300216 γ h, w300216 _ h, w300216 δ h1]; exact ⟨h1, h3 δ⟩⟩⟩
structure w369767 (g : w207321) (m : Type) [Fintype m] where
  Γ : Subgroup (w467740 g)
  Ω : Set (w541248 g)
  x : w541248 g → m → ℂ
  isOpen : IsOpen Ω
  w795163 : ∀ γ ∈ Γ, ∀ v ∈ Ω, v014755 γ v
  w050415 : ∀ γ ∈ Γ, ∀ v ∈ Ω, w177209 γ v ∈ Ω ∧ x (w177209 γ v) = x v
  w464246 : AnalyticOnNhd ℂ x Ω
  w729444 : ∀ v ∈ Ω, ∃ f : w612121 g → m, Function.Injective (fderiv ℂ (fun y p => x y (f p)) v)
  proper : ∀ K : Set (m → ℂ), IsCompact K → ∃ K' ⊆ Ω, IsCompact K' ∧
    ∀ v ∈ Ω, x v ∈ K → ∃ γ ∈ Γ, w177209 γ v ∈ K'
structure w591428 {m : Type} [Fintype m] (U : w369767 g m) (v1 : w541248 g) where
  w517287 : w541248 g → v460876 g ℂ
  μ : w541248 g → ℂ
  f : w612121 g → m
  W : Set (w541248 g)
  B : w612121 g → w541248 g → v460876 g ℂ
  w681595 : w906474 ℂ w517287 U.Ω
  w163620 : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∃ κ : ℂ, κ ≠ 0 ∧ w517287 (w177209 γ v) = κ • (w154094 ℂ γ * w517287 v)
  flag : ∀ v ∈ U.Ω, v173046 v (w517287 v)
  isOpen : IsOpen W
  mem : v1 ∈ W
  sub : W ⊆ U.Ω
  w667821 : ∀ v ∈ W, Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v)
  w835628 : AnalyticOnNhd ℂ μ W
  ne : ∀ v ∈ W, μ v ≠ 0 ∧ (w517287 v).det ≠ 0
  w587397 : ∀ k, w906474 ℂ (B k) W
  conn : ∀ v ∈ W, ∀ w, w069117 ℂ (fun y => (μ y)⁻¹ • w517287 y) v w =
    ((μ v)⁻¹ • w517287 v) * ∑ k, fderiv ℂ (fun y => U.x y (f k)) v w • B k v
  w846424 : ∀ j, w073487 W (fun v p => U.x v (f p)) (fun v => U.x v j)
  w474799 : ∀ k i j, w073487 W (fun v p => U.x v (f p)) (fun v => B k v i j)
abbrev v996760 (g : w207321) (e : Type) := w541248 g × (e → ℂ)
abbrev w052118 (g : w207321) (d e : Type) := (d → ℂ) × v996760 g e
def w468274 {e : Type} (γ : w467740 g) (q : v996760 g e) : v996760 g e := (w177209 γ q.1, q.2)
section
variable {G : w207321} {m d e : Type} [Fintype m] [Fintype d] [Fintype e]
def w897359 (U : w369767 g m) (Q : w273579 d (m ⊕ e)) (w : d → ℂ) (q : v996760 g e) : Prop :=
  MvPolynomial.eval w Q.h ≠ 0 ∧ q.1 ∈ U.Ω ∧ ∀ j, w634623 (Q.P j) w (Sum.elim (U.x q.1) q.2 j) = 0
def w364208 (U : w369767 g m) (Q : w273579 d (m ⊕ e)) : Set (w052118 g d e) :=
  {p | ∃ σ : (d → ℂ) → v996760 g e, AnalyticAt ℂ σ p.1 ∧ σ p.1 = p.2 ∧ ∀ᶠ w in 𝓝 p.1, w897359 U Q w (σ w)}
structure w925139 (h : MvPolynomial d ℂ) (S : Set (w052118 g d e)) (Γ : Subgroup (w467740 g)) : Prop where
  ne : h ≠ 0
  mem : ∀ p ∈ S, MvPolynomial.eval p.1 h ≠ 0 ∧ ∀ γ ∈ Γ, v014755 γ p.2.1
  w050415 : ∀ γ ∈ Γ, ∀ p ∈ S, (p.1, w468274 γ p.2) ∈ S
  loc : ∀ w579066, MvPolynomial.eval w579066 h ≠ 0 → ∃ r > 0, ∃ 𝓑 : Set ((d → ℂ) → v996760 g e), 𝓑.Finite ∧
    (∀ σ ∈ 𝓑, AnalyticOnNhd ℂ σ (Metric.ball w579066 r) ∧ ∀ w ∈ Metric.ball w579066 r, (w, σ w) ∈ S) ∧
    ∀ p ∈ S, p.1 ∈ Metric.ball w579066 r → ∃ γ ∈ Γ, ∃ σ ∈ 𝓑, p.2 = w468274 γ (σ p.1)
  inj : ∀ p ∈ S, ∃ W ∈ 𝓝 p, Set.InjOn Prod.fst (S ∩ W)
def w840301 (U : w369767 G m) (β : ℂ → w541248 G) : Prop := AnalyticOnNhd ℂ β v017302 ∧ Set.MapsTo β v017302 U.Ω ∧
  ∃ C : ℝ, ∀ u ∈ v017302, ‖U.x (β u)‖ ≤ C * Real.exp (C * u.im)
def w733139 (U : w369767 G m) (φ : w541248 G → ℂ) : Prop := ∀ β, w840301 U β → w623612 fun u => φ (β u)
def w067645 (U : w369767 G m) (P : Ideal (MvPolynomial m ℂ)) : Prop := P.IsPrime ∧ MvPolynomial.zeroLocus ℂ P = U.x '' U.Ω
def v405171 (U : w369767 G m) : Prop := ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → ∃ γ ∈ U.Γ, v' = w177209 γ v
end
structure Lift {G : w207321} {d e : Type} [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (w052118 G d e))
    (β : ℂ → w052118 G d e) : Prop where
  w464246 : AnalyticOnNhd ℂ β v017302
  mem : ∀ u ∈ v017302, β u ∈ S
  w050328 : ∃ C : ℝ, ∀ u ∈ v017302, ‖(β u).1‖ ≤ C * Real.exp (C * u.im) ∧
    ‖MvPolynomial.eval (β u).1 h‖⁻¹ ≤ C * Real.exp (C * u.im)
section
variable {m d1 d2 : Type} [Fintype m] [Fintype d1] [Fintype d2] {U : w369767 g m} {v1 : w541248 g}
def w591428.G (C : w591428 U v1) (v : w541248 g) : v460876 g ℂ := (C.μ v)⁻¹ • C.w517287 v
structure v930451 (C : w591428 U v1) (α : ℂ → w541248 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) : Prop where
  pos : 0 < ρ
  w408794 : AnalyticOnNhd ℂ α (ball 0 ρ)
  mem : Set.MapsTo α (ball 0 ρ) C.W
  w513605 : AnalyticOnNhd ℂ a (ball 0 ρ)
  ind : w804539 (ball 0 ρ) a
  ne : Nonempty d1
  w978944 : ∀ p, w073487 (ball 0 ρ) (fun u i => a u (.inl i)) (fun u => α u p)
  w846424 : ∀ j, w073487 (ball 0 ρ) (fun u i => a u (.inl i)) (fun u => U.x (α u) j)
  w944036 : ∀ i j, w073487 (ball 0 ρ) a (fun u => C.G (α u) i j)
structure v375591 (C : w591428 U v1) (α : ℂ → w541248 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) where
  Δ : Set ℂ
  D : Set (d1 ⊕ d2 → ℂ)
  Q : w273579 (d1 ⊕ d2) (m ⊕ w768082 g × w768082 g)
  σ : (d1 ⊕ d2 → ℂ) → w541248 g
  ξ : (d1 ⊕ d2 → ℂ) → m → ℂ
  w656176 : (d1 ⊕ d2 → ℂ) → v460876 g ℂ
  w754461 : w309090 a Δ D
  sub : Δ ⊆ ball 0 ρ
  w754151 : ∀ u ∈ Δ, ∃ i, deriv (fun t => a t (.inl i)) u ≠ 0
  w484214 : AnalyticOnNhd ℂ σ D
  w004171 : AnalyticOnNhd ℂ ξ D
  w779332 : w906474 ℂ w656176 D
  w395416 : ∀ p, w305501 D fun w => σ w p
  w228561 : ∀ w ∈ D, MvPolynomial.eval w Q.h ≠ 0 ∧
    ∀ j, w634623 (Q.P j) w (Sum.elim (ξ w) (fun e : w768082 g × w768082 g => w656176 w e.1 e.2) j) = 0
  val : ∀ u ∈ Δ, σ (a u) = α u ∧ ξ (a u) = U.x (α u) ∧ w656176 (a u) = C.G (α u)
structure w289150 (C : w591428 U v1) (α : ℂ → w541248 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) extends v375591 C α ρ a where
  s : (d1 ⊕ d2 → ℂ) → w541248 g
  w548328 : AnalyticOnNhd ℂ s D
  w086263 : ∀ w ∈ D, s w ∈ C.W ∧ (w656176 w).det ≠ 0 ∧ ∀ p, U.x (s w) (C.f p) = ξ w (C.f p)
  w479701 : ∀ u ∈ Δ, s (a u) = α u
def w289150.c {C : w591428 U v1} {α : ℂ → w541248 g} {ρ : ℝ} {a : ℂ → d1 ⊕ d2 → ℂ} (X : w289150 C α ρ a)
    (w : d1 ⊕ d2 → ℂ) : v460876 g ℂ := X.w656176 w * (C.G (X.s w))⁻¹
end
def w950737 : Prop := ∀ (g : w207321) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : w369767 g m)
  (Q : w273579 d (m ⊕ e)) (w579066 : d → ℂ) (q0 : v996760 g e), w897359 U Q w579066 q0 → ∃ σ : (d → ℂ) → v996760 g e,
    AnalyticAt ℂ σ w579066 ∧ σ w579066 = q0 ∧ ∀ᶠ p in 𝓝 (w579066, q0), w897359 U Q p.1 p.2 → p.2 = σ p.1
def w223608 : Prop := v458626 → w218678 → w950737
def w350070 : Prop := ∀ (g : w207321) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : w369767 g m)
  (Q : w273579 d (m ⊕ e)) (w579066 : d → ℂ), MvPolynomial.eval w579066 Q.h ≠ 0 → ∃ K : Set (v996760 g e), IsCompact K ∧
    (∀ q ∈ K, q.1 ∈ U.Ω) ∧ ∀ᶠ w in 𝓝 w579066, ∀ q, w897359 U Q w q → ∃ γ ∈ U.Γ, w468274 γ q ∈ K
def w121584 : Prop := ∀ (g : w207321) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : w369767 g m)
  (Q : w273579 d (m ⊕ e)) (w579066 : d → ℂ), MvPolynomial.eval w579066 Q.h ≠ 0 → ∃ r > 0,
    ∃ 𝓑 : Set (((d → ℂ) → v996760 g e) × Set (v996760 g e)), 𝓑.Finite ∧
      (∀ w ∈ ball w579066 r, MvPolynomial.eval w Q.h ≠ 0) ∧
      (∀ b ∈ 𝓑, AnalyticOnNhd ℂ b.1 (ball w579066 r) ∧ IsOpen b.2 ∧
        ∀ w ∈ ball w579066 r, (b.1 w).1 ∈ U.Ω ∧ ∀ q ∈ b.2, w897359 U Q w q → q = b.1 w) ∧
      ∀ w ∈ ball w579066 r, ∀ q, w897359 U Q w q → ∃ γ ∈ U.Γ, ∃ b ∈ 𝓑, w468274 γ q ∈ b.2
def w016923 : Prop := w950737 → w350070 → w121584
def v739701 : Prop := ∀ (g : w207321) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : w369767 g m)
  (Q : w273579 d (m ⊕ e)), w925139 Q.h (w364208 U Q) U.Γ
def w011384 : Prop := w490032 → w950737 → w121584 → v739701
def w817818 : Prop := ∀ (g : w207321) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (w052118 g d e)) (Γ : Subgroup (w467740 g)), w925139 h S Γ → ∀ p ∈ S,
    ∃ w543939 ≤ Γ, w925139 h (connectedComponentIn S p) w543939
def w512401 : Prop := w490032 → w817818
def w106873 : Prop := ∀ (g : w207321) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (w052118 g d e)) (Γ : Subgroup (w467740 g)), w925139 h S Γ → S.Nonempty →
    ∀ w, MvPolynomial.eval w h ≠ 0 → ∃ q, (w, q) ∈ S
def w526327 : Prop := w183544 → w106873
def w980996 : Prop := ∀ (g : w207321) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (w052118 g d e)) (Γ : Subgroup (w467740 g)), w925139 h S Γ → IsPreconnected S → ∀ F : w052118 g d e → ℂ,
    (∀ p ∈ S, AnalyticAt ℝ F p) →
    (∃ w579066 σ, ContinuousAt σ w579066 ∧ ∀ᶠ w in 𝓝 w579066, (w, σ w) ∈ S ∧ F (w, σ w) = 0) → ∀ p ∈ S, F p = 0
def w651484 : Prop := w490032 → w980996
def w451262 : Prop := ∀ (g : w207321) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (w052118 g d e)) (Γ : Subgroup (w467740 g)), w925139 h S Γ →
    IsCoveringMapOn (fun p : S => p.1.1) {w | MvPolynomial.eval w h ≠ 0}
def w693615 : Prop := w490032 → w451262
def w526187 : Prop := ∀ (g : w207321) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (w052118 g d e)) (Γ : Subgroup (w467740 g)), w925139 h S Γ → ∀ f : ℂ → d → ℂ, AnalyticOnNhd ℂ f v017302 →
    (∀ u ∈ v017302, MvPolynomial.eval (f u) h ≠ 0) → ∀ u0 ∈ v017302, ∀ q, (f u0, q) ∈ S →
      ∃ β : ℂ → v996760 g e, AnalyticOnNhd ℂ β v017302 ∧ β u0 = q ∧ ∀ u ∈ v017302, (f u, β u) ∈ S
def w673058 : Prop := w490032 → w451262 → w526187
def w279442 : Prop := ∀ (g : w207321) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (w052118 g d e)) (Γ : Subgroup (w467740 g)), w925139 h S Γ → IsPreconnected S → ∀ F F' : w052118 g d e → ℂ,
    (∀ p ∈ S, AnalyticAt ℂ F p ∧ AnalyticAt ℂ F' p ∧ F p * F' p = 0) → (∀ p ∈ S, F p = 0) ∨ ∀ p ∈ S, F' p = 0
def w172869 : Prop := w980996 → w279442
def w931733 : Prop := ∀ (g : w207321) (m d : Type) [Fintype m] [Fintype d] (U : w369767 g m) (Q : w273579 d (m ⊕ Empty))
  (Z : Set (m → ℂ)) (i : d → m), IsClosed Z → Z ⊆ U.x '' U.Ω →
    (∀ z ∈ Z, ∀ j, w634623 (Q.P (.inl j)) (z ∘ i) (z j) = 0) →
    (∀ w, MvPolynomial.eval w Q.h ≠ 0 → ∃ z ∈ Z, z ∘ i = w) →
    ∃ (w579066 : d → ℂ) (σ : (d → ℂ) → v996760 g Empty), AnalyticAt ℂ σ w579066 ∧
      ∀ᶠ w in 𝓝 w579066, w897359 U Q w (σ w) ∧ U.x (σ w).1 ∈ Z ∧ U.x (σ w).1 ∘ i = w
def w181639 : Prop := w183544 → w121584 → w931733
def w421781 : Prop := ∀ (g : w207321) (m : Type) [Fintype m] (U : w369767 g m) (n : ℕ) (P : Ideal (MvPolynomial m ℂ))
  (i : Fin n → m) (h : MvPolynomial (Fin n) ℂ) (S : Set (w052118 g (Fin n) Empty)) (Γ : Subgroup (w467740 g)), P.IsPrime →
    w804539 (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) →
    (∀ j, w073487 (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) fun z => z j) → Γ ≤ U.Γ → w925139 h S Γ → S.Nonempty →
    (∀ p ∈ S, p.2.1 ∈ U.Ω ∧ U.x p.2.1 ∈ MvPolynomial.zeroLocus ℂ P ∧ U.x p.2.1 ∘ i = p.1) →
    ∀ z ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval (z ∘ i) h ≠ 0 → ∃ p ∈ S, U.x p.2.1 = z
def w502435 : Prop := w810138.w666576 → w367924 → w421781
def w827647 : Prop := ∀ (G : w207321) (m : Type) [Fintype m] (U : w369767 G m) (P : Ideal (MvPolynomial m ℂ)), P.IsPrime →
  MvPolynomial.zeroLocus ℂ P ⊆ U.x '' U.Ω → ∃ (n : ℕ) (i : Fin n → m) (Q : w273579 (Fin n) (m ⊕ Empty))
    (S : Set (w052118 G (Fin n) Empty)) (Γ : Subgroup (w467740 G)), Γ ≤ U.Γ ∧ w925139 Q.h S Γ ∧ IsConnected S ∧
      (∀ p ∈ S, w897359 U Q p.1 p.2 ∧ U.x p.2.1 ∈ MvPolynomial.zeroLocus ℂ P ∧ U.x p.2.1 ∘ i = p.1) ∧
      ∀ z ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval (z ∘ i) Q.h ≠ 0 → ∃ p ∈ S, U.x p.2.1 = z
def w681391 : Prop := w971535 → w006284 → v739701 → w817818 → w980996 → w459039 → w931733 → w421781 → w827647
def w502376 : Prop := ∀ (g : w207321) (m : Type) [Fintype m] (U : w369767 g m) (α : ℂ → w541248 g) (C : w591428 U (α 0)),
  AnalyticAt ℂ α 0 → ¬ (∀ᶠ u in 𝓝 (0 : ℂ), α u = α 0) →
    ∃ (s : Finset (w612121 g ⊕ w612121 g)) (t : Finset (w768082 g × w768082 g)) (ρ : ℝ) (a : ℂ → s ⊕ t → ℂ), v930451 C α ρ a ∧
      w531691 0 fun u (i : s) => Sum.elim (α u) (fun p => U.x (α u) (C.f p)) i.1
def w868029 : Prop := w966260 → w021813 → w223579 → w971535 → w502376
def w447469 : Prop := ∀ (g : w207321) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : w369767 g m) (v1 : w541248 g)
  (C : w591428 U v1) (α : ℂ → w541248 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), v930451 C α ρ a → Nonempty (v375591 C α ρ a)
def w735134 : Prop := v458626 → w966260 → w006284 → w447469
def w518247 : Prop := ∀ (g : w207321) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : w369767 g m) (v1 : w541248 g)
  (C : w591428 U v1) (α : ℂ → w541248 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), v930451 C α ρ a → v375591 C α ρ a → Nonempty (w289150 C α ρ a)
def w813478 : Prop := w383021 → w218678 → w518247
def w065105 : Prop := ∀ (g : w207321) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : w369767 g m) (v1 : w541248 g)
  (C : w591428 U v1) (α : ℂ → w541248 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), v930451 C α ρ a → ∀ X : w289150 C α ρ a, ∀ w ∈ X.D,
    U.x (X.s w) = X.ξ w ∧ v173046 (X.σ w) (X.w656176 w) ∧
    ∀ z : d1 ⊕ d2 → ℂ, (∀ i, z (.inl i) = 0) → fderiv ℂ X.σ w z = 0 ∧ fderiv ℂ X.s w z = 0
def w227278 : Prop := w314287 → w966260 → w021813 → w223579 → w677466 → w065105
def w927262 : Prop := ∀ (g : w207321) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] [DecidableEq d1] [DecidableEq d2]
  (U : w369767 g m) (v1 : w541248 g) (C : w591428 U v1) (α : ℂ → w541248 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) (X : w289150 C α ρ a),
    w906474 ℂ X.c X.D ∧ (∀ w ∈ X.D, (X.c w).det ≠ 0) ∧ (∀ u ∈ X.Δ, X.c (a u) = 1) ∧
    (∀ i p q, w305501 X.D fun w => v407895 X.c i w p q) ∧ ∀ w ∈ X.D, ∀ i, fderiv ℂ X.s w (Pi.single i 1) = 0 →
      v407895 X.c i w = w069117 ℂ X.w656176 w (Pi.single i 1) * (X.w656176 w)⁻¹
def w047983 : Prop := w383021 → w851666 → w314287 → w021813 → w223579 → w677466 → w927262
def w827510 : Prop := ∀ (g : w207321) (d : Type) [Fintype d] (w656176 : (d → ℂ) → v460876 g ℂ) (σ : (d → ℂ) → w541248 g) (w z : d → ℂ),
  w906474 ℂ w656176 {w} → AnalyticAt ℂ σ w → (∀ᶠ y in 𝓝 w, v173046 (σ y) (w656176 y)) →
    (w656176 w).det ≠ 0 → fderiv ℂ σ w z = 0 → ev (σ w) (w069117 ℂ w656176 w z * (w656176 w)⁻¹) = 0
def w759328 : Prop := w383021 → w827510
def w525363 : Prop := ∀ (g : w207321) (d1 d2 : Type) [Fintype d1] [Fintype d2] (τ : w541248 g) (ω : d1 ⊕ d2 → v460876 g ℂ)
  (t : d1 ⊕ d2 → ℂ), (∀ i, ev τ (ω (.inr i)) = 0) → ∑ i, t i • ω i = 0 → (∃ i, t (.inl i) ≠ 0) →
    ∃ E : Submodule ℂ (v460876 g ℂ), Module.finrank ℂ E + 1 ≤ Fintype.card d1 ∧
      ∀ b ∈ Submodule.span ℂ (Set.range ω), ev τ b ∈ E
def v999912 : Prop := ∀ (g : w207321) (m d : Type) [Fintype m] [Fintype d] (U : w369767 g m) (v1 : w541248 g) (C : w591428 U v1)
  (h : MvPolynomial d ℂ) (S : Set (w052118 g d (w768082 g × w768082 g))) (Γ : Subgroup (w467740 g)) (𝔥 : Submodule ℂ (v460876 g ℂ))
  (s : (d → ℂ) → w541248 g) (w656176 : (d → ℂ) → v460876 g ℂ) (w579066 : d → ℂ), w925139 h S Γ → IsPreconnected S → Γ ≤ U.Γ →
    (∀ p ∈ S, p.2.1 ∈ U.Ω) → ContinuousAt s w579066 → w906474 ℂ w656176 {w579066} → w656176 w579066 = C.G (s w579066) →
    (∀ᶠ w in 𝓝 w579066, (w, s w, fun e : w768082 g × w768082 g => w656176 w e.1 e.2) ∈ S ∧ s w ∈ C.W ∧ w656176 w * (C.G (s w))⁻¹ ∈ w384056 𝔥) →
    ∀ γ ∈ Γ, w337852 𝔥 (w919917 ℂ γ)
def w737235 : Prop := w383021 → w980996 → v999912
def w811879 : Prop := ∀ (g : w207321) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] [DecidableEq d1]
  [DecidableEq d2] (U : w369767 g m) (v1 : w541248 g) (C : w591428 U v1) (α : ℂ → w541248 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ),
    v930451 C α ρ a → ∀ X : w289150 C α ρ a, ∃ w780697 ∈ X.Δ, ∃ (S : Set (w052118 g (d1 ⊕ d2) (w768082 g × w768082 g)))
      (Γ : Subgroup (w467740 g)) (𝔥 : Submodule ℂ (v460876 g ℂ)) (E : Submodule ℂ (v460876 g ℂ)),
      Γ ≤ U.Γ ∧ w925139 X.Q.h S Γ ∧ IsConnected S ∧ (∀ p ∈ S, p.2.1 ∈ U.Ω) ∧
      (∀ w ∈ X.D, (w, X.s w, fun e : w768082 g × w768082 g => X.w656176 w e.1 e.2) ∈ S ∧ ∀ j, v407895 X.c j w ∈ 𝔥) ∧
      𝔥 = Submodule.span ℂ (Set.range fun i => v407895 X.c i (a w780697)) ∧ w598045 𝔥 ∧ (∀ γ ∈ Γ, w337852 𝔥 (w919917 ℂ γ)) ∧
      Module.finrank ℂ E + 1 ≤ Fintype.card d1 ∧ ∀ b ∈ 𝔥, ev (α w780697) b ∈ E
def w170018 : Prop := v739701 → w817818 → w065105 → w927262 → w971503 → w643057 → w827510 → w525363 → v999912 → w811879
def w850570 : Prop := ∀ (G : w207321) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (w052118 G d e))
  (Γ : Subgroup (w467740 G)), w925139 h S Γ → ∀ f : ℂ → d → ℂ, AnalyticOnNhd ℂ f v017302 →
    (∀ u ∈ v017302, MvPolynomial.eval (f u) h ≠ 0) → ∃ 𝓑 : Set (ℂ → v996760 G e), 𝓑.Finite ∧
      (∀ β ∈ 𝓑, AnalyticOnNhd ℂ β v017302 ∧ ∀ u ∈ v017302, (f u, β u) ∈ S) ∧
      ∀ u ∈ v017302, ∀ q, (f u, q) ∈ S → ∃ γ ∈ Γ, ∃ β ∈ 𝓑, q = w468274 γ (β u)
def w023611 : Prop := w490032 → w526187 → w850570
def w872626 : Prop := ∀ (G : w207321) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (w052118 G d e))
  (Γ : Subgroup (w467740 G)), w925139 h S Γ → IsPreconnected S → ∀ φ : w052118 G d e → ℝ, (∀ p ∈ S, AnalyticAt ℝ φ p) →
    (∀ γ ∈ Γ, ∀ p ∈ S, φ (p.1, w468274 γ p.2) = φ p) →
    (∀ (β : ℂ → w052118 G d e) (u : ℂ), AnalyticAt ℂ β u → (∀ᶠ t in 𝓝 u, β t ∈ S) → 0 ≤ w183201 (fun t => φ (β t)) u) →
    (∀ β, Lift h S β → w743514 fun u => φ (β u)) → ∀ p ∈ S, ∀ q ∈ S, φ p = φ q
def w162009 : Prop := w106873 → w980996 → v952115 → w850570 → w872626
def w943318 : Prop := ∀ (G : w207321) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (w052118 G d e))
  (Γ : Subgroup (w467740 G)), w925139 h S Γ → IsPreconnected S → ∀ φ : w052118 G d e → ℝ, (∀ p ∈ S, AnalyticAt ℝ φ p) →
    (∀ β : ℂ → w052118 G d e, AnalyticAt ℂ β 0 → (∀ᶠ t in 𝓝 0, β t ∈ S) → fderiv ℝ (fun t => φ (β t)) 0 1 = 0) →
    ∀ p ∈ S, ∀ q ∈ S, φ p = φ q
def w144929 : Prop := w980996 → w943318
def w028416 : Prop := ∀ (G : w207321) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : w369767 G m) (Q : w273579 d (m ⊕ e))
  (S : Set (w052118 G d e)) β, (∀ p ∈ S, w897359 U Q p.1 p.2) → Lift Q.h S β →
    w840301 U (fun u => (β u).2.1) ∧ ∀ j, w623612 fun u => (β u).2.2 j

end w581521.v783488
