import P.M44363

noncomputable section

namespace w403962.w300987
open w357961 w439130
open w357961.w560388 (w689164 w816080)
open w357961.w560388.w779380 (w756867)

variable (T : w439130.w673368)

def w127686 : Type := T.V × Bool

instance : Zero (w127686 T) := ⟨(T.o, false)⟩

abbrev w226221 : Type := G.v995607 T.dep (w127686 T)

def w226221.v732368 (m : ℕ) (a : w226221 T) : Prop :=
  (∀ β, a.s β ≤ 1 ∧ a.t β ≤ 1) ∧ (∃ β, 1 / 2 ≤ a.s β ∨ 1 / 2 ≤ a.t β) ∧
    |a.β| ≤ 2 * (m : ℝ) ^ 3 ∧ (a.y.2 = false → a.y.1 ∈ T.small)

def w226221.v414455 (a : w226221 T) : Prop := a.y = 0 ∧ a.s ≤ a.t

def w226221.w229208 : Option T.V → w226221 T → Prop
  | some z, a => a.y = (z, true) ∨ w226221.v414455 T a
  | none, a => a.y.2 = false

def w124215 (s : w816080) (b : Bool) (x : w689164 (w439130.w667447 T.ι T.V)) : w689164 (w226221 T) :=
  x.v011456 fun a => G.w816080.S T.dep s (G.w984794 (fun v => ((v, b) : w127686 T)) a)

structure w175935 (s : w816080) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ) : Type 1 where
  carrier : Type
  [w713404 : w694147 carrier]
  value : w226221 T → carrier
  slope : Option T.V → carrier → ℝ
  w351697 : carrier → carrier → ℝ
  w117465 : w439130.v922959 T.ι T.V → w439130.w793557 T.ι T.V → carrier → carrier → ℝ
  w268067 : ∀ x x' : w689164 (w226221 T), 0 ≤ w351697 (x.eval value) (x'.eval value)
  w775172 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ S S',
    w117465 r f S S' ≤ dp r.z f.ϖ * (f.g * s.N) * w919496.rel S S'
  w410276 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ S S' S'',
    w117465 r f S S'' ≤ w117465 r f S S' + w117465 r f S' S''
  w771415 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ (x x' : w689164 (w226221 T)) S,
    w117465 r f (x.eval value ⊔ x'.eval value) S ≤
      w117465 r f (x.eval value) S + w117465 r f (x'.eval value) S +
        w351697 (x.eval value) (x'.eval value)
  w380848 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ (x x' : w689164 (w226221 T)) S,
    w117465 r f S (x.eval value ⊓ x'.eval value) ≤
      w117465 r f S (x.eval value) + w117465 r f S (x'.eval value) +
        w351697 (x.eval value) (x'.eval value)
  w161788 : ∀ v (x : w689164 (w226221 T)), x.v783589 (w226221.v732368 T m) → w756867 x ≤ w →
    slope v (x.eval value) ≤ ε
  w573106 : ∀ v (x x' : w689164 (w226221 T)),
    slope v (x.eval value) + slope v (x'.eval value) + w351697 (x.eval value) (x'.eval value) ≤
      slope v (x.eval value ⊔ x'.eval value) + slope v (x.eval value ⊓ x'.eval value) + ε
  w526573 : ∀ v a, w226221.v732368 T m a → w226221.w229208 T v a → -ε ≤ slope v (value a)
  w582169 : ∀ r ∈ T.rules, ∀ f ∈ r.pl,
    w117465 r f (value (G.w816080.w305471 T.dep s ((r.z, true) : w127686 T) {f.ϖ}
        r.θ))
      (value (G.w816080.w305471 T.dep s (0 : w127686 T) {f.ϖ} (f.g + r.θ))) ≤ ε
  liouville : ∀ r ∈ T.rules, ∀ x x' : w689164 (w226221 T), x.v783589 (w226221.v732368 T m) →
    x'.v783589 (w226221.v732368 T m) → x.v783589 (w226221.w229208 T (some r.z)) →
    x'.v783589 (w226221.w229208 T none) → w756867 x + w756867 x' ≤ w →
    (∀ β, x.eval value ≤ value ⟨0, 0, Pi.single β 1, 0⟩) →
    (x.eval value ⊔ x'.eval value) ⊓ value (G.w816080.v036057 T.dep s r.ω r.γ) ≤ x'.eval value
        →
    ((r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum - r.γ * s.N) *
        w919496.rel (x.eval value) (x'.eval value) ≤
      (r.pl.map fun f => w117465 r f (x.eval value) (x'.eval value)).sum -
        slope (some r.z) (x.eval value) - slope none (x'.eval value) + ε

attribute [instance] w175935.w713404

def w175935.w798036 {s : w816080} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}
    (L : w175935 T s m dp w ε) (𝒲 : List (w689164 (w226221 T))) {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : w080701.w630197 p} (ζ : w075803.w745122 W T.n) (σ : ℝ)
    (E : G.w536022 T.dep → w080701.w131897 → ZMod (p ^ T.n)) (w917920 : T.V → T.ι → ZMod (p ^
        T.n)) : Prop :=
  ∀ x ∈ 𝒲, |w919496.val (x.eval L.value) -
    w919496.val ((x.map (G.v995607.map fun v : w127686 T => w917920 v.1)).eval (G.w616971 ζ E σ))| ≤ w756867 x * ε

def w380405 (s : w816080) : List (w689164 (w226221 T)) := T.rules.flatMap fun r =>
  w124215 T s true r.S :: (w124215 T s true r.S ⊓ w124215 T s false (r.K
      T.o)) ::
    r.pl.flatMap fun f =>
      [w124215 T s true r.S ⊓ w124215 T s false f.P,
        w124215 T s true r.S ⊓ w124215 T s true (.atom (.t r.z {f.ϖ}
            r.θ))]

def w561528 (s : w816080) (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : ℤ, M ≠ 0 → v023688 M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, w439130.E.w077423 T Q J q y e →
    ∃ L : w175935 T s m (fun v l => v023688 (y v l) / J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
      ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : w080701.w630197 p)
        (ζ : w075803.w745122 W T.n) (σ : ℝ) (E : G.w536022 T.dep → w080701.w131897 → ZMod (p ^
            T.n)),
        ¬ (p : ℤ) ∣ q * M ∧ w560388.v307400 ζ (σ ^ 2) ∧ w080701.w369767 (fun ω α => E α ω) ∧
          (m : ℝ) ≤ σ ∧ σ ^ 3 ≤ p ∧
          ∀ y' : T.V → T.ι → ℤ, (∀ v, w439130.E.w093809 q ((p : ℤ) ^ T.n) (y v) (e v) (y'
              v)) →
            L.w798036 T (w380405 T s) ζ σ E fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))

structure w038599 (T : w439130.w673368) (s : w816080) (m : ℕ) : Prop where
  w049450 : T.v855993
  w992493 : ∀ l, T.τ l ≤ 1
  w470813 : T.k ≤ m
  w349825 : s.A ≤ m
  w421817 : s.ε ≤ 1
  w880545 : s.N ≤ 1
  w394586 : 1 ≤ m * s.N

def w175935.w914613 {s : w816080} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}
    (L : w175935 T s m dp w ε) (b : Bool) (x : w689164 (w439130.w667447 T.ι T.V)) : L.carrier :=
  (w124215 T s b x).eval L.value

def w271186 (F : ℕ → ℕ) : Prop := ∀ (T : w439130.w673368) (s : w816080) (m : ℕ), T.v855993 →
  (∀ l, T.τ l ≤ 1) → T.k ≤ m → s.A ≤ m → s.ε ≤ 1 → s.N ≤ 1 → 1 ≤ m * s.N →
  ∀ J : ℝ, F m ≤ J → w561528 T s m (F m) J

def w750403 : Prop := ∀ (T : w439130.w673368), T.v855993 → ∀ k' : ℕ, T.k ≤ k' →
  ∀ r ∈ T.rules,
  r.S.v783589 (w667447.v364617 k') ∧ (r.K T.o).v783589 (w667447.v364617 k') ∧ w756867 (r.K
      T.o) ≤ T.k ∧
  0 ≤ r.γ ∧ r.γ ≤ T.k ∧ r.pl.length ≤ T.k ∧
  ∀ f ∈ r.pl, 0 ≤ f.g ∧ f.g ≤ T.k ∧ f.P.v783589 (w667447.v364617 k') ∧ w756867 f.P ≤
      T.k ∧
    (w689164.atom (w667447.t r.z {f.ϖ} r.θ) : w689164 (w439130.w667447 T.ι T.V)).v783589
        (w667447.v364617 k')

def w759394 : Prop := ∀ (T : w439130.w673368) (s : w816080) (m : ℕ), w038599 T s m →
  ∀ (b : Bool) (x : w689164 (w439130.w667447 T.ι T.V)), w756867 (w124215 T s b x) ≤ 7 * m ^ 2 * w756867 x

def w278221 : Prop := ∀ (T : w439130.w673368), T.v855993 → ∀ r ∈ T.rules,
  w756867 (r.K T.o) = 1 + (r.pl.map fun f => w756867 f.P + 1).sum ∧
  ∀ f ∈ r.pl, f.P.v783589 (fun a => a.v364617 T.k ∧ a.w231743 T.small) ∧
    (w667447.t T.o {f.ϖ} (f.g + r.θ) : w439130.w667447 T.ι
        T.V).v364617 T.k

def w164589 : Prop := ∀ (T : w439130.w673368) (s : w816080) (m : ℕ), w038599 T s m →
  ∀ x : w689164 (w439130.w667447 T.ι T.V), x.v783589
      (fun a => a.v364617 T.k ∧ a.w231743 T.small) →
    (w124215 T s false x).v783589 (fun a => w226221.v732368 T m a ∧ w226221.w229208 T none a)

def w495491 : Prop := ∀ (T : w439130.w673368) (s : w816080) (m : ℕ), w038599 T s m →
  ∀ (z : T.V) (U : Finset T.ι) (θ : ℝ), (w667447.t z U θ : w439130.w667447 T.ι
      T.V).v364617 T.k →
    (w124215 T s true (.atom (.t z U θ))).v783589
      (fun a => w226221.v732368 T m a ∧ w226221.w229208 T (some z) a)

def w283530 : Prop := ∀ (T : w439130.w673368) (s : w816080) (m : ℕ), w038599 T s m →
  (∀ x ∈ w380405 T s, x.v783589 (w226221.v732368 T m) ∧ w756867 x ≤ 35 * m ^ 3) ∧
  ((w380405 T s).map w756867).sum ≤ 35 * m ^ 3 ∧
  ∀ r ∈ T.rules, w124215 T s true r.S ∈ w380405 T s ∧
    (w124215 T s true r.S ⊓ w124215 T s false (r.K T.o)) ∈ w380405 T s ∧
    ∀ f ∈ r.pl, (w124215 T s true r.S ⊓ w124215 T s false f.P) ∈ w380405 T s ∧
      (w124215 T s true r.S ⊓ w124215 T s true (.atom (.t r.z {f.ϖ}
          r.θ))) ∈ w380405 T s

def w495051 : Prop := w759394 → w164589 → w495491 →
  w278221 → w750403 → w283530

end w403962.w300987
