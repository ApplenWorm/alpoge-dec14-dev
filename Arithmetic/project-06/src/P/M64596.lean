import P.M44363

noncomputable section
namespace w439130.E.w541061
open w357961
open w357961.w560388 (w689164 w816080)
open w357961.w560388.w779380 (w756867)

variable (T : w439130.w673368)

def w300491 : Type := T.V × Bool
instance : Zero (w300491 T) := ⟨(T.o, false)⟩
abbrev w588642 : Type := G.v995607 T.dep (w300491 T)
def w588642.v364617 (m : ℕ) (a : w588642 T) : Prop := (∀ β, a.s β ≤ 1 ∧ a.t β ≤ 1) ∧ (∃ β, 1 / 2 ≤ a.s β ∨ 1 / 2 ≤ a.t β) ∧
  |a.β| ≤ 2 * (m : ℝ) ^ 3 ∧ (a.y.2 = false → a.y.1 ∈ T.small)
def w588642.v414455 (a : w588642 T) : Prop := a.y = 0 ∧ a.s ≤ a.t
def w588642.v561655 : Option T.V → w588642 T → Prop
  | some z, a => a.y = (z, true) ∨ w588642.v414455 T a
  | none, a => a.y.2 = false
def up (s : w816080) (b : Bool) (x : w689164 (w439130.w667447 T.ι T.V)) : w689164 (w588642 T) :=
  x.v011456 fun a => G.w816080.S T.dep s (G.w984794 (fun v => ((v, b) : w300491 T)) a)

structure w182208 (s : w816080) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ) : Type 1 where
  𝔏 : Type
  [rk : w694147 𝔏]
  val : w588642 T → 𝔏
  Ψ : Option T.V → 𝔏 → ℝ
  io : 𝔏 → 𝔏 → ℝ
  w899098 : w439130.v922959 T.ι T.V → w439130.w793557 T.ι T.V → 𝔏 → 𝔏 → ℝ
  w599941 : ∀ x x' : w689164 (w588642 T), 0 ≤ io (x.eval val) (x'.eval val)
  w101339 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ S S', w899098 r f S S' ≤ dp r.z f.ϖ * (f.g * s.N) * w919496.rel S S'
  w699220 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ S S' S'', w899098 r f S S'' ≤ w899098 r f S S' + w899098 r f S' S''
  w315026 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ (x x' : w689164 (w588642 T)) S, w899098 r f (x.eval val ⊔ x'.eval val) S ≤
    w899098 r f (x.eval val) S + w899098 r f (x'.eval val) S + io (x.eval val) (x'.eval val)
  w144267 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ (x x' : w689164 (w588642 T)) S, w899098 r f S (x.eval val ⊓ x'.eval val) ≤
    w899098 r f S (x.eval val) + w899098 r f S (x'.eval val) + io (x.eval val) (x'.eval val)
  top : ∀ v (x : w689164 (w588642 T)), x.v783589 (w588642.v364617 T m) → w756867 x ≤ w → Ψ v (x.eval val) ≤ ε
  w853319 : ∀ v (x x' : w689164 (w588642 T)), Ψ v (x.eval val) + Ψ v (x'.eval val) + io (x.eval val) (x'.eval val) ≤
    Ψ v (x.eval val ⊔ x'.eval val) + Ψ v (x.eval val ⊓ x'.eval val) + ε
  w983705 : ∀ v a, w588642.v364617 T m a → w588642.v561655 T v a → -ε ≤ Ψ v (val a)
  con : ∀ r ∈ T.rules, ∀ f ∈ r.pl, w899098 r f (val (G.w816080.w305471 T.dep s ((r.z, true) : w300491 T) {f.ϖ} r.θ))
    (val (G.w816080.w305471 T.dep s (0 : w300491 T) {f.ϖ} (f.g + r.θ))) ≤ ε
  w060706 : ∀ r ∈ T.rules, ∀ x x' : w689164 (w588642 T), x.v783589 (w588642.v364617 T m) → x'.v783589 (w588642.v364617 T m) → x.v783589 (w588642.v561655 T (some r.z)) →
    x'.v783589 (w588642.v561655 T none) → w756867 x + w756867 x' ≤ w →
    (∀ β, x.eval val ≤ val ⟨0, 0, Pi.single β 1, 0⟩) →
    (x.eval val ⊔ x'.eval val) ⊓ val (G.w816080.v036057 T.dep s r.ω r.γ) ≤ x'.eval val →
    ((r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum - r.γ * s.N) * w919496.rel (x.eval val) (x'.eval val) ≤
      (r.pl.map fun f => w899098 r f (x.eval val) (x'.eval val)).sum - Ψ (some r.z) (x.eval val) - Ψ none (x'.eval val) + ε
attribute [instance] w182208.rk

def w182208.w784696 {s : w816080} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : w182208 T s m dp w ε)
    (𝒲 : List (w689164 (w588642 T))) {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : w080701.w630197 p} (ζ : w075803.w745122 W T.n) (σ : ℝ) (E : G.w536022 T.dep → w080701.w131897 → ZMod (p ^ T.n))
    (w917920 : T.V → T.ι → ZMod (p ^ T.n)) : Prop :=
  ∀ x ∈ 𝒲, |w919496.val (x.eval L.val) -
    w919496.val ((x.map (G.v995607.map fun v : w300491 T => w917920 v.1)).eval (G.w616971 ζ E σ))| ≤ w756867 x * ε

def w395860 (s : w816080) : List (w689164 (w588642 T)) := T.rules.flatMap fun r =>
  up T s true r.S :: (up T s true r.S ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
    [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]

def w436298 (s : w816080) (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : ℤ, M ≠ 0 → w439130.v023688 M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, w439130.E.w077423 T Q J q y e →
    ∃ L : w182208 T s m (fun v l => w439130.v023688 (y v l) / J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
        ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : w080701.w630197 p) (ζ : w075803.w745122 W T.n) (σ : ℝ)
          (E : G.w536022 T.dep → w080701.w131897 → ZMod (p ^ T.n)), ¬ (p : ℤ) ∣ q * M ∧ w560388.v307400 ζ (σ ^ 2) ∧
          w080701.w369767 (fun ω α => E α ω) ∧ (m : ℝ) ≤ σ ∧ σ ^ 3 ≤ p ∧
          ∀ y' : T.V → T.ι → ℤ, (∀ v, w439130.E.w093809 q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) →
            L.w784696 T (w395860 T s) ζ σ E fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))

variable {T}
structure v724991 (T : w439130.w673368) (s : w816080) (m : ℕ) : Prop where
  wf : T.v855993
  tau : ∀ l, T.τ l ≤ 1
  k : T.k ≤ m
  A : s.A ≤ m
  e : s.ε ≤ 1
  N : s.N ≤ 1
  w098071 : 1 ≤ m * s.N

variable (T)
def w182208.ev {s : w816080} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : w182208 T s m dp w ε) (b : Bool)
    (x : w689164 (w439130.w667447 T.ι T.V)) : L.𝔏 :=
  (up T s b x).eval L.val

end w439130.E.w541061
