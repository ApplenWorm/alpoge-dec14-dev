import P.M02966
import P.M57821

noncomputable section
namespace w439130.E.w541061
open w357961
open w357961.w560388 (w689164 w816080)
open w357961.w560388.w779380 (w756867)

def w470919 (F : ℕ → ℕ) : Prop := ∀ (T : w439130.w673368) (s : w816080) (m : ℕ), T.v855993 → (∀ l, T.τ l ≤ 1) → T.k ≤ m →
  s.A ≤ m → s.ε ≤ 1 → s.N ≤ 1 → 1 ≤ m * s.N → ∀ J : ℝ, F m ≤ J → w436298 T s m (F m) J
def w473839 : Prop := ∀ F : ℕ → ℕ, w470919 F → w439130.E.w537860 F

def w672668 : Prop := ∀ (T : w439130.w673368) (s : w816080) (m : ℕ), v724991 T s m → ∀ (b : Bool) (x : w689164 (w439130.w667447 T.ι T.V)),
  w756867 (up T s b x) ≤ 7 * m ^ 2 * w756867 x
def w778789 : Prop := ∀ (T : w439130.w673368), T.v855993 → ∀ r ∈ T.rules,
  w756867 (r.K T.o) = 1 + (r.pl.map fun f => w756867 f.P + 1).sum ∧
  ∀ f ∈ r.pl, f.P.v783589 (fun a => a.v364617 T.k ∧ a.w231743 T.small) ∧
    (w439130.w667447.t T.o {f.ϖ} (f.g + r.θ) : w439130.w667447 T.ι T.V).v364617 T.k

def w557635 : Prop := ∀ (T : w439130.w673368) (s : w816080) (m : ℕ), v724991 T s m →
  (G.w816080.M T.dep s : w689164 (w588642 T)).v783589 (fun a => w588642.v364617 T m a ∧ w588642.v414455 T a) ∧
  (G.w816080.v129527 T.dep s : w689164 (w588642 T)).v783589 (fun a => w588642.v364617 T m a ∧ w588642.v414455 T a)
def w208370 : Prop := ∀ (T : w439130.w673368) (s : w816080) (m : ℕ), v724991 T s m → ∀ x : w689164 (w439130.w667447 T.ι T.V),
  x.v783589 (fun a => a.v364617 T.k ∧ a.w231743 T.small) → (up T s false x).v783589 (fun a => w588642.v364617 T m a ∧ w588642.v561655 T none a)
def w636202 : Prop := ∀ (T : w439130.w673368) (s : w816080) (m : ℕ), v724991 T s m → ∀ (z : T.V) (U : Finset T.ι) (θ : ℝ),
  (w439130.w667447.t z U θ : w439130.w667447 T.ι T.V).v364617 T.k →
  (up T s true (.atom (.t z U θ))).v783589 (fun a => w588642.v364617 T m a ∧ w588642.v561655 T (some z) a)
def w652842 : Prop := ∀ (T : w439130.w673368) (s : w816080) {𝔏 : Type} [Lattice 𝔏] (val : w588642 T → 𝔏) (b : Bool)
  (x : w689164 (w439130.w667447 T.ι T.V)), (up T s b x).eval val ≤ (G.w816080.M T.dep s : w689164 (w588642 T)).eval val
def w263817 : Prop := ∀ (T : w439130.w673368) (s : w816080) {𝔏 : Type} [Lattice 𝔏] (val : w588642 T → 𝔏) (β : G.w036615 T.dep),
  (G.w816080.M T.dep s : w689164 (w588642 T)).eval val ≤ val ⟨0, 0, Pi.single β 1, 0⟩

def w382404 : Prop := ∀ (T : w439130.w673368) (s : w816080) {𝔏 : Type} [Lattice 𝔏] (val : w588642 T → 𝔏) (r : w439130.v922959 T.ι T.V),
  (up T s false (.atom (.c r.ω r.γ))).eval val ≤ (up T s false (r.K T.o)).eval val ∧
  ∀ f ∈ r.pl, (up T s false f.P).eval val ⊓ (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))).eval val ≤
    (up T s false (r.K T.o)).eval val

def w104676 : Prop := ∀ (T : w439130.w673368) (s : w816080) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : w182208 T s m dp w ε) (v : Option T.V) (x : w689164 (w588642 T)), x.v783589 (fun a => w588642.v364617 T m a ∧ w588642.v561655 T v a) → w756867 x ≤ w →
  -((3 * (w756867 x : ℝ) - 2) * ε) ≤ L.Ψ v (x.eval L.val)
def w211965 : Prop := ∀ (T : w439130.w673368) (s : w816080) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : w182208 T s m dp w ε), 0 ≤ ε → ∀ (v : Option T.V) (x x' : w689164 (w588642 T)),
  x.v783589 (fun a => w588642.v364617 T m a ∧ w588642.v561655 T v a) → x'.v783589 (fun a => w588642.v364617 T m a ∧ w588642.v561655 T v a) → w756867 x + w756867 x' ≤ w →
  L.io (x.eval L.val) (x'.eval L.val) ≤ 3 * w * ε
def w470454 : Prop := w104676 → w211965

def w999369 : Prop := ∀ (T : w439130.w673368) (s : w816080) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : w182208 T s m dp w ε), v724991 T s m → 0 ≤ ε → 14 * m ^ 3 ≤ w → ∀ r ∈ T.rules, ∀ f ∈ r.pl,
  L.w899098 r f (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))) (L.ev T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ 7 * w * ε
def w731391 : Prop := w211965 → w557635 → w636202 → w208370 → w672668 → w778789 → w746893 → w999369
def w522045 : Prop := ∀ (T : w439130.w673368) (s : w816080) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : w182208 T s m dp w ε), v724991 T s m → 0 ≤ ε → 14 * m ^ 3 ≤ w → ∀ r ∈ T.rules, ∀ f ∈ r.pl,
  L.w899098 r f (L.ev T true r.S) (L.ev T false (r.K T.o)) ≤
    dp r.z f.ϖ * (f.g * s.N) * (w919496.rel (L.ev T true r.S) (L.ev T false f.P) +
      w919496.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ)))) + 10 * w * ε
def w924553 : Prop := w211965 → w999369 → w208370 → w636202 → w672668 → w778789 → w746893 → w382404 → w522045
def w371437 : Prop := ∀ (T : w439130.w673368) (s : w816080) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : w182208 T s m dp w ε), v724991 T s m → 0 ≤ ε → 14 * m ^ 3 ≤ w → ∀ r ∈ T.rules,
  ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * w919496.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g * (w919496.rel (L.ev T true r.S) (L.ev T false f.P) +
      w919496.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))).sum + 14 * (m : ℝ) * (w : ℝ) * ε / s.N
def w886660 : Prop := w522045 → w104676 → w208370 → w636202 → w672668 → w652842 → w263817 → w778789 → w746893 → w382404 → w371437

def w300915 : Prop := ∀ (T : w439130.w673368) (s : w816080) (p : ℕ) [Fact p.Prime] [NeZero p] (W : w080701.w630197 p)
  (ζ : w075803.w745122 W T.n) (σ : ℝ) (E : G.w536022 T.dep → w080701.w131897 → ZMod (p ^ T.n)) (y' : T.V → T.ι → ℤ),
  (∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0) → ∀ (b : Bool) (x : w689164 (w439130.w667447 T.ι T.V)),
  G.w634623 s ζ E σ y' x =
    ((up T s b x).map (G.v995607.map fun v : w300491 T => fun l => ((y' v.1 l : ℤ) : ZMod (p ^ T.n)))).eval (G.w616971 ζ E σ)
def w695776 : Prop := ∀ (T : w439130.w673368) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ)
  (p : ℕ) (y' : T.V → T.ι → ℤ), T.v855993 → w439130.E.w077423 T Q J q y e →
  (∀ v, w439130.E.w093809 q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) → ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0
def w761117 : Prop := ∀ (T : w439130.w673368) (s : w816080) (m : ℕ), v724991 T s m →
  (∀ x ∈ w395860 T s, x.v783589 (w588642.v364617 T m) ∧ w756867 x ≤ 35 * m ^ 3) ∧ ((w395860 T s).map w756867).sum ≤ 35 * m ^ 3 ∧
  ∀ r ∈ T.rules, up T s true r.S ∈ w395860 T s ∧ (up T s true r.S ⊓ up T s false (r.K T.o)) ∈ w395860 T s ∧
    ∀ f ∈ r.pl, (up T s true r.S ⊓ up T s false f.P) ∈ w395860 T s ∧
      (up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))) ∈ w395860 T s
def w109802 : Prop := w672668 → w208370 → w636202 → w778789 → w746893 → w761117

def w503787 : Prop := ∀ {L₁ L₂ : Type} [Lattice L₁] [w919496 L₁] [Lattice L₂] [w919496 L₂] (a b : L₁) (a' b' : L₂)
  (α β : ℝ), |w919496.val a - w919496.val a'| ≤ α → |w919496.val (a ⊓ b) - w919496.val (a' ⊓ b')| ≤ β →
  |w919496.rel a b - w919496.rel a' b'| ≤ α + β
def w177130 : Prop := ∀ (T : w439130.w673368) (s : w816080) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : w182208 T s m dp w ε), v724991 T s m → 0 ≤ ε → 35 * m ^ 3 ≤ w →
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w080701.w630197 p) (ζ : w075803.w745122 W T.n) (σ : ℝ)
    (E : G.w536022 T.dep → w080701.w131897 → ZMod (p ^ T.n)) (y' : T.V → T.ι → ℤ),
  (∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0) →
  L.w784696 T (w395860 T s) ζ σ E (fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))) → ∀ r ∈ T.rules,
  |w919496.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) -
      w919496.rel (G.w634623 s ζ E σ y' r.S) (G.w634623 s ζ E σ y' (r.K T.o))| ≤ 2 * (w * ε) ∧
  ∀ f ∈ r.pl, |w919496.rel (L.ev T true r.S) (L.ev T false f.P) -
      w919496.rel (G.w634623 s ζ E σ y' r.S) (G.w634623 s ζ E σ y' f.P)| ≤ 2 * (w * ε) ∧
    |w919496.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))) -
      w919496.rel (G.w634623 s ζ E σ y' r.S) (G.w634623 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ)))| ≤ 2 * (w * ε)
def w820028 : Prop := w300915 → w761117 → w503787 → w177130
def w934986 : Prop := ∀ {α : Type} (pl : List α) (c a b a' b' : α → ℝ) (γ R R' e δ : ℝ),
  0 ≤ δ → (∀ f ∈ pl, 0 ≤ c f) → |R - R'| ≤ δ → (∀ f ∈ pl, |a f - a' f| ≤ δ ∧ |b f - b' f| ≤ δ) →
  ((pl.map c).sum - γ) * R ≤ (pl.map fun f => c f * (a f + b f)).sum + e →
  ((pl.map c).sum - γ) * R' ≤ (pl.map fun f => c f * (a' f + b' f)).sum + (e + (|(pl.map c).sum - γ| + 2 * (pl.map c).sum) * δ)
def w535833 : Prop := ∀ (k m : ℕ) (C γ w114542 : ℝ), 1 ≤ k → k ≤ m → 1 ≤ (m : ℝ) * w114542 → 0 ≤ C → C ≤ k * k → 0 ≤ γ → γ ≤ k →
  14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / w114542 +
    (|C - γ| + 2 * C) * (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) ≤ 1 / (m : ℝ)

end w439130.E.w541061
