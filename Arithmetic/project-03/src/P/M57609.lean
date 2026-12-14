import P.M31216

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w873140
open w357961 w357961.w322504 w357961.v747052
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w646443 v080436 w733344 w420888 v501792 w207321 w478944 w704127 w592318 w957165 v834982 w756867)
open w357961.w560388.w846893 (v174850 v973332 v129527 w722469 w664217 w935783 v411299 w271546 w240864 w084218 w502878 ev)

def w098100 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w080701.w630197 p) (n : ℕ)
  (ζ : w075803.w745122 W n) (κ : ℝ) (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (E : B × Bool → w080701.w131897 → ZMod (p ^ n)) (d : w704127 ζ κ j E), ∃ X : v868193 p W.M j κ, X.tow207321 = d.w281695
def w986717 : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ) (c : ℕ)
  (η : ℝ), 0 < η → ∃ s : ℕ, ∀ (M : w322504.{0} (w646443 p)) (w : v501792 M j c), Nonempty (w569137 w s η)
def w012185 : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (Ω : w322504.{0} (w646443 p)) (κ : ℝ) (X : w207321 p Ω j κ) (P : w478944) (D : ℕ) (G : w420888 (X.w427199 P) (B → ℕ)),
  (∀ H : Set (B → ℕ), G.v121055 H = X.v159054 P (X.C.cell {ω | ∃ h ∈ H, ∀ β, w207321.v616128 (p := p) P D ω β = h β})) →
  ∀ S, X.C.w911999 S → G.v897839 (X.v159054 P S)
def w221881 : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (Ω : w322504.{0} (w646443 p)) (κ : ℝ) (X : w207321 p Ω j κ) (P : w478944) (c : ℕ) (η : ℝ), 0 < η →
  ∀ᶠ D in atTop, w592318 X D c → Nonempty (v737608 X P D η)
def w714895 : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ),
  ∃ π e, v411299 p dep (w646443 p) π e ∧ ∀ (Ω : w322504.{0} (w646443 p)) (κ : ℝ) (X : w207321 p Ω (w957165 dep) κ) (P : w478944) (D : ℕ) (η : ℝ),
    0 ≤ P.R + P.Δ → Fintype.card (v973332 dep) * (P.R + P.Δ + 2) < p → v737608 X P D η → Nonempty (w128386 X P η e)
def w556306 : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (Z : w404550 p dep), (∀ (a : v174850 dep) t u, Z.G.π u * Z.ϱ (MvPolynomial.monomial a 1) * Z.G.π t ≠ 0 →
    ∀ ω : ι → ℝ, w404436 p ω u = w404436 p ω t + w935783 p ω a) ∧
  ∀ φ, MvPolynomial.constantCoeff φ = 1 → IsUnit (Z.ϱ φ)
def w239211 : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (Z : w404550 p dep) (h : ℕ), Nonempty (Z.w507421 h)
def w093435 : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (Ω N : w322504.{0} (w646443 p)) (κ η r : ℝ) (X : w207321 p Ω j κ) (P : w478944) (G : w420888 N (B → ℕ)) (τ : (B → ℕ) → B → ℝ)
  (L : v272186 X P η G τ r) (S S' : Ω.Sub Unit), S ≤ X.M P →
  (X.v436134 P ≤ S → X.v436134 P ≤ S' → S' ≤ X.M P → |w919496.rel S S' - w919496.rel (L.lift S) (L.lift S')| ≤ η ∧
    w919496.rel (L.lift (S ⊔ S')) (L.lift S ⊔ L.lift S') ≤ 2 * η) ∧
  (S' ≤ S → w553964 (L.lift S) - w553964 (L.lift S') ≤ w553964 S - w553964 S' + η)
def w344962 : Prop := ∀ (b n : ℕ) (a e σ : ℝ) (P : w478944), w991617 b n a e σ → P = v394629 b n a e σ →
  80 * b ≤ P.Δ ∧ 8 * P.Δ ≤ P.N ∧ 2 * b * P.Δ = e * P.N ∧ 24 * P.N ≤ σ ∧ 3 * σ ≤ P.A ∧ 8 * b * (P.A * P.N) ≤ σ ^ 2 ∧
    1000 * b * n ≤ σ ∧ b * (P.R + P.Δ + 2) < σ ^ 3
def w735663 : Prop := ∀ (B : Type) [Fintype B] (j : B → ℕ) (σ c w : ℝ) (T : Finset B), 0 < σ → 0 ≤ w → T.Nonempty →
  (w733344 j (σ ^ 2)).real {ω | c ≤ ∑ β ∈ T, (ω β).1 ∧ ∑ β ∈ T, (ω β).1 ≤ c + w} ≤ 2 / 5 * w / σ
def w756988 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ) (a e σ : ℝ) (P : w478944),
  (∀ l, dep l ≤ n) → w991617 (Fintype.card (v973332 dep)) n a e σ → P = v394629 (Fintype.card (v973332 dep)) n a e σ →
  ∃ v : ℝ, 2 * w132213 dep n a e ≤ v ∧
    v ≤ (w733344 (w957165 dep) (σ ^ 2)).real (P.w682062 ∩ {ω | ∀ β, P.Δ + 6 ≤ P.y ω β ∧ P.y ω β < 2 * P.Δ}) ∧
    (∀ I : Finset (v973332 dep), (w733344 (w957165 dep) (σ ^ 2)).real (P.w682062 ∩ {ω | ∀ β,
      P.y ω β - (if β ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Icc P.Δ (2 * P.Δ + 6)}) ≤ 3 * v) ∧
    (w733344 (w957165 dep) (σ ^ 2)).real {ω | ∃ β, P.R ≤ (ω β).2} ≤ 1 / σ
def w199478 : Prop := w594417 fun p _ ι _ _ _ _ _ e _ S _ P => S.X.v436134 P ≤ S.X.v129527 P ∧ S.X.v129527 P ≤ S.X.M P ∧
  S.Z.G.v121055 {t | (1 + e) * P.N ≤ w404436 p 1 t} ≤ S.Z.L.lift (S.X.v129527 P) ∧
  S.Z.L.lift (S.X.v129527 P) ≤ S.Z.G.v121055 {t | (1 - e) * P.N ≤ w404436 p 1 t} ∧
  ∀ (ω : ι → ℝ≥0) (γ : ℝ), (∀ l, ω l ≤ 1) → S.Z.L.lift (w185648 S.X.tow207321 P (.c ω γ)) ≤
    S.Z.G.v121055 {t | (γ - e) * P.N ≤ w404436 p (fun l => ω l) t ∨ (1 - e) * P.N ≤ w404436 p 1 t}
def w595466 : Prop := w594417 fun _ _ _ _ _ _ _ _ _ σ S b P => ∀ z T (θ : ℝ), T.Nonempty →
  S.Z.v452872 (.t z T θ) ≤ S.Z.L.lift (w185648 S.X.tow207321 P (.t z T θ)) ∧
    w919496.rel (S.Z.L.lift (w185648 S.X.tow207321 P (.t z T θ))) (S.Z.v452872 (.t z T θ)) ≤ (18 / 5 * b + 3 / 4) / σ
def w981187 : Prop := w594417 fun _ _ ι _ _ _ _ _ _ σ S b P => ∀ K : w689164 (w667447 ι (ι → ℤ)), K.v783589 v732368 →
  (S.X.v129527 P ≤ K.eval (w185648 S.X.tow207321 P) ∧ K.eval (w185648 S.X.tow207321 P) ≤ S.X.M P) ∧
  K.eval S.Z.v452872 ≤ S.Z.L.lift (K.eval (w185648 S.X.tow207321 P)) ∧
    w919496.rel (S.Z.L.lift (K.eval (w185648 S.X.tow207321 P))) (K.eval S.Z.v452872) ≤ w756867 K * (5 * b / σ)
def w767035 : Prop := w594417 fun p _ _ _ _ dep _ a _ σ S _ P => ∀ (I : Finset (v973332 dep)), ∀ β ∉ I,
  w553964 (S.Z.G.v121055 {t | ∀ β', w614340 p t β' - (if β' ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Ico (P.Δ + 3) (2 * P.Δ + 3)} ⊓
           Sub.w884235 (S.Z.ν β ^ (p ^ β.1.2 * ⌈P.N⌉₊)) ⊥) ≤
    Real.exp (-(a - 1) ^ 2 / 4) * (w733344 (w957165 dep) (σ ^ 2)).real (P.w682062 ∩ {ω | ∀ β',
      P.y ω β' - (if β' ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Icc P.Δ (2 * P.Δ + 6)}) +
    (w733344 (w957165 dep) (σ ^ 2)).real {ω | ∃ β', P.R ≤ (ω β').2} + 1 / (2 * σ)
def w598519 : Prop := w594417 fun _ _ _ _ _ dep n a e σ S b P => w132213 dep n a e - 3 / 2 * b / σ ≤
  w553964 (S.Z.box (P.Δ + 3) (2 * P.Δ + 3)) - w553964 (S.Z.box (P.Δ + 3) (2 * P.Δ + 3) ⊓ S.Z.kernel ⌈P.N⌉₊)
def w745747 : Prop := w594417 fun p _ ι _ _ dep _ _ e _ S _ P => ∀ (ρ : S.Z.w507421 ⌈P.N⌉₊) z
  (K : w689164 (w667447 ι (ι → ℤ))) (U : S.Z.N.Sub Unit), K.v783589 v732368 → w240864 p dep (w646443 p) 1 ((1 - e) * P.N) ≤
    w451021 p dep P.N ((1 - e) * P.N) (K.map (w124723 e) ⊓ .atom (.t z Finset.univ (2 * e))) →
  U ≤ S.Z.G.v121055 {t | w404436 p 1 t ≤ 2 * e * P.N} → U.v945542 (S.Z.ϱ (S.E z)) ≤ K.eval S.Z.v452872 →
  ∀ a : v174850 dep, w935783 p 1 a < (1 - e) * P.N → U.v945542 (ρ.π a) = ⊥
def w823176 : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) π E,
  v411299 p dep (w646443 p) π E → ∀ (N x : ℝ) (z : ι → ℤ) (ws : List (ι → ℤ)) (T : Finset ι), 0 < N → N ≤ p →
  (∀ F ∈ w240864 p dep (w646443 p) 1 N, (∀ w ∈ ws, F ∈ w084218 dep (w646443 p) (w664217 p (w646443 p) w) (w502878 T) x) →
    ev (w646443 p) dep (w664217 p (w646443 p) z) F = 0) →
  E z ∈ (⨆ w ∈ ws, (w560388.w846893.w582451 p dep (w646443 p) (w502878 T) x).map (LinearMap.mulLeft (w646443 p) (E w))) ⊔
    w560388.w846893.w807993 p dep (w646443 p) 1 N
def v549297 : Prop := w594417 fun p _ _ _ _ dep _ _ e σ S b P => ∀ z w ws T T' (x x' : ℝ), T.Nonempty → T ⊆ T' →
  (∀ F ∈ w240864 p dep (w646443 p) 1 ((1 + e) * P.N), (∀ v ∈ w :: ws, F ∈ w084218 dep (w646443 p) (w664217 p (w646443 p) v) (w502878 T) (x * P.N)) →
    ev (w646443 p) dep (w664217 p (w646443 p) z) F = 0) →
  w919496.rel (w185648 S.X.tow207321 P (.t z T' x')) ((w213154 w ws T (x + x' + e)).eval (w185648 S.X.tow207321 P)) ≤ 5 * b / σ
def v741303 : Prop := w594417 fun p _ ι _ _ dep n a e σ S b P => ∀ z T (x : ℝ) (K : w689164 (w667447 ι (ι → ℤ))),
  T.Nonempty → e ≤ x → K.v783589 v732368 → w240864 p dep (w646443 p) 1 ((1 - e) * P.N) ≤
    w451021 p dep P.N ((1 - e) * P.N) (K.map (w124723 e) ⊓ .atom (.t z Finset.univ (2 * e))) →
  w132213 dep n a e - (w756867 K + 1) * (5 * b / σ) ≤
    w919496.rel (w185648 S.X.tow207321 P (.t z T x)) (K.eval (w185648 S.X.tow207321 P))
def w895858 : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (z : ι → ℤ)
  (F G : v129527 (w646443 p) dep) (x : ℝ), ev (w646443 p) dep (w664217 p (w646443 p) z) F ≠ 0 →
  ∃ H ∈ w271546 p dep (w646443 p) 1 x, G - F * H ∈ w084218 dep (w646443 p) (w664217 p (w646443 p) z) (w502878 Finset.univ) x
def w553517 : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι V : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (N e : ℝ)
  (y y' : V → ι → ℤ) (K : w689164 (w667447 ι V)), (∀ v l, y v l ≡ y' v l [ZMOD (p : ℤ) ^ dep l]) →
  ∀ F ∈ w949381.w465421 p dep ((1 - e) * N) y K,
    F.1 ∈ w451021 p dep N ((1 - e) * N) (((K.map (w300223 e)).map (G.w984794 y')).map (w124723 e))
def w147890 : Prop := ∀ (ι : Type) [Fintype ι] (dep : ι → ℕ) (n c E : ℕ) (a b F : ℝ), Nonempty ι →
  (∀ l, 0 < dep l ∧ dep l ≤ n) → Fintype.card ι ≤ c → 4 ≤ E → a = w879222 (c * n) → b = Fintype.card (v973332 dep) →
  F = w885786 c n E → 3 ≤ a ∧ 6 * b ≤ Real.exp ((a - 1) ^ 2 / 4) ∧ 2 ≤ F * w132213 dep n a (1 / E) ∧
    320 * b ^ 3 * n * a * E ^ 2 ≤ F

def w467843 : Prop := w986717 → w012185 → w221881
def w693193 : Prop := w344962 → w756988
def w682442 : Prop := w344962 → w199478
def w976117 : Prop := w344962 → w556306 → w093435 → w735663 → w199478 → w595466
def w805284 : Prop := w344962 → w093435 → w199478 → w595466 → w981187
def w026672 : Prop := w344962 → w093435 → w767035
def w939290 : Prop := w344962 → w756988 → w767035 → w598519
def w371672 : Prop := w344962 → w199478 → w745747
def w609971 : Prop :=
  w344962 → w556306 → w093435 → w199478 → w595466 → w981187 → w823176 → v549297
def w437526 : Prop := w344962 → w556306 → w093435 → w199478 → w239211 → w595466 → w981187 →
  w598519 → w745747 → v741303
def w337679 : Prop := w344962 → w098100 → w221881 → w714895 → v549297 →
  v741303 → w895858 → w553517 → w147890 → w779380 w885786

theorem w810608 (w281695 : w098100) (w247121 : w986717) (trace : w012185) (w582376 : w467843)
    (cells : w714895) (shift : w556306) (res : w239211) (len : w093435) (scale : w344962)
    (w721853 : w735663) (box : w693193) (w278090 : w682442) (w305471 : w976117) (word : w805284)
    (block : w026672) (kernel : w939290) (w061424 : w371672) (point : w823176)
    (upper : w609971) (lower : w437526) (unit : w895858) (w300223 : w553517) (bound : w147890)
    (glue : w337679) : w779380 w885786 :=
  have hf := w278090 scale
  have hn := w305471 scale shift len w721853 hf
  have hw := word scale len hf hn
  glue scale w281695 (w582376 w247121 trace) cells (upper scale shift len hf hn hw point)
    (lower scale shift len hf res hn hw (kernel scale (box scale) (block scale len)) (w061424 scale hf)) unit w300223 bound

end w439130.w873140
