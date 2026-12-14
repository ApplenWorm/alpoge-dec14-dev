import P.M45369

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E (v936915 w931289 w932892 w060389 w395727)
open w439130.E.w816080 (v987712 w628006 v405171)

structure w160427 {A : v166225} {n : ℕ} (S : v501792 A n) : Prop where
  mono : ∀ {m m' q q'}, S.w953472 m q → m ≤ m' → (∀ P ∈ S.W, q P → q' P) → S.w953472 m' q'
  and : ∀ {m m' q q'}, S.w953472 m q → S.w953472 m' q' → S.w953472 (m + m') fun P => q P ∧ q' P
  all : ∀ {ι : Type} (s : Finset ι) (m : ℝ) (r : ι → A.w682678 → Prop), (∀ i ∈ s, S.w953472 m (r i)) →
    S.w953472 (s.card * m) fun P => ∀ i ∈ s, r i P
  w701285 : ∀ {m q}, S.w953472 m q → m < S.card → ∃ P ∈ S.W, q P
  of_forall : ∀ {q}, (∀ P ∈ S.W, q P) → S.w953472 0 q
  w298296 : ∀ {f g} {X ε : ℝ}, A.w098372 f g → w212787 g X → 0 < ε →
      S.w953472 (2 * X / ε) fun P => f P ≤ ε
  of_prime : ∀ {g} {X ε : ℝ}, w212787 g X → 0 < ε → S.w953472 (2 * X / ε) fun P => g P.1 ≤ ε
  unit : ∀ (u : A.v129527) (X : ℝ), u ≠ 0 → w370835 u ≤ X → S.w953472 (2 * X) fun P => IsUnit (P.2 u)
  ne : ∀ q : Nat.Primes, S.w953472 1 fun P => P.1 ≠ q
  depth : ∀ (M : A.v129527) (X : ℝ), M ≠ 0 → w370835 M ≤ X → S.w953472 (2 * X) fun P =>
    ∀ (u : A.v129527) (G : ℕ), u ∣ M → w370835 (u ^ G) = G * w370835 u ∧ G * (w370835 u - S.w794754) ≤
        w691912 P.1 (u ^ G)
def w669826 : Prop := ∀ {A : v166225} {n : ℕ} (S : v501792 A n), w160427 S
def w246908 : Prop := ∀ {F : Type} [Field F] [NumberField F] (x y : 𝓞 F), 0 ≤ w370835 x ∧
    w370835 x ≤ w168457 x ∧
  w168457 (x * y) ≤ w168457 x + w168457 y ∧ w168457 (x + y) ≤ w168457 x + w168457 y + 1 ∧ w168457 (-x) = w168457 x ∧
           (y ≠ 0 → x ∣ y → w370835 x ≤ w370835 y) ∧
  (∀ (N : ℤ) (X : ℝ), 0 ≤ X → |(N : ℝ)| ≤ Real.exp X → w168457 (N : 𝓞 F) ≤ X) ∧ 0 ≤ w848556 F ∧
  ∀ {ι : Type} [Fintype ι] (f : ι → 𝓞 F) (X : ℝ), 0 ≤ X → (∀ i, w168457 (f i) ≤ X) →
    w168457 (∑ i, f i) ≤ X + Real.log (Fintype.card ι + 1) ∧ w168457 (∏ i, f i) ≤ Fintype.card ι * X
def v518328 : Prop := ∀ {A : v166225} {n : ℕ} (S : v501792 A n) (y y' : A.M.F), S.w135607 y → S.w135607 y' →
  A.D (y ⊞₂ y') ≤ A.D y + A.D y' + S.w894435 ∧ 0 ≤ S.w456622 ∧ S.w953472 S.w456622 fun P =>
      A.B.v345744 P.1 y y' ≤ S.η ∧
    dist (A.w420401 P (y ⊞₂ y')) (A.w420401 P y ⊞₂ A.w420401 P y') ≤ S.v159054 ∧
    dist y y' ≤ dist (A.w420401 P y) (A.w420401 P y') + S.v159054 ∧ w530770 (A.w420401 P y) (A.w420401 P y') ≤
        w530770 y y' + S.v159054 ^ 2 / 2
def w377374 : Prop := ∀ {A : v166225} {n : ℕ} (S : v501792 A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] (a b : σ × Fin n → ℝ≥0),
  w113447 S a b ^ 2 ≤ n * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 ∧ w113447 S a 0 ≤
      √(n * S.κ) * ∑ x, (a x : ℝ) ∧ w113447 S a a = 0
structure w953830 {A : v166225} {n : ℕ} (S : v501792 A n) (P : A.w682678) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ]
    [DecidableEq σ] (w : σ → 𝒜 → A.v129527) (E : w648824 A n P 𝒜) : Prop where
  metric : ∀ a b, dist (S.v749107 w a P E) (S.v749107 w b P E) = w113447 S a b ∧ w225675 (S.v749107 w a P E) = w113447 S a 0 ∧
      (S.v749107 w a P E).v463997 = 0 ∧
    w530770 (S.v749107 w a P E) (S.v749107 w b P E) = w915440 S (fun x => (a x : ℝ)) fun x => (b x : ℝ)
  fix : ∀ a (h : w354531), (∀ α, w205776 h (E α) = E α) → h • S.v749107 w a P E = S.v749107 w a P E
  sub : ∀ {τ : Type} [Fintype τ] (f : τ → σ) (a : σ × Fin n → ℝ≥0) b, Function.Injective f →
      (∀ β j, a (f β, j) = b (β, j)) →
    (∀ x, x.1 ∉ Set.range f → a x = 0) → w999350 P (w ∘ f) ∧ S.v749107 w a P E = S.v749107 (w ∘ f) b P E
  w381272 : ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → A.v129527), v405171 top bot →
      w999350 P (w025540 top bot c w) ∧
    ∀ a : σ × Fin n → ℝ≥0, (∀ β, c β = 0 ∨ ∀ l, w499190 (fun j => a (top β, j)) l ≤
        w499190 (fun j => a (bot β, j)) l) →
      S.v749107 (w025540 top bot c w) a P E = S.v749107 w a P E
  clip : ∀ a (x : ℝ≥0), 0 < x → dist ((S.v749107 w a P E).v311397 x) (S.v749107 w a P E) ≤ 2 * w113447 S a 0 ^ 2 / x
def w289083 : Prop := ∀ {A : v166225} {n : ℕ} (S : v501792 A n) (P : A.w682678) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (w : σ → 𝒜 → A.v129527) (E : w648824 A n P 𝒜), P ∈ S.W → w999350 P w → w369767 (fun ω α => E α ω) →
      w953830 S P w E
structure w118321 {A : v166225} {n : ℕ} (S : v501792 A n) (P : A.w682678) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ]
    [DecidableEq σ] (Z : 𝒜 → v936915) (w : σ → 𝒜 → A.v129527) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) :
        Prop where
  w305471 : ∀ y' e' p', dist y' y + e ≤ e' → p' ≤ p → S.w557519 P Z w a y' e' p'
  smul : ∀ x : ℝ≥0, S.w557519 P Z w (x • a) (x • y) (x * e) p
  box : ∀ b y' e' t, S.w557519 P Z w b y' e' p →
      dist (A.w420401 P (y ⊞₂ y')) (A.w420401 P y ⊞₂ A.w420401 P y') ≤ t →
    S.w557519 P Z w (a + b) (y ⊞₂ y') (e + e' + t) p
  carry : ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (Z' : 𝒜' → v936915) (φ : (𝒜' → ℤ) → 𝒜 → ℤ)
      (w' : σ → 𝒜' → A.v129527) (g : w354531)
    (p' : ℝ), (∀ α, Loc (Z α)) → w932892 (w060389 g Z) (v987712 φ Z') p' → w673423 φ w w' →
        S.w557519 P Z' w' a (g • y) e (p - p')
  reset : ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (Z' : 𝒜' → v936915) (φ : (𝒜 → ℤ) → 𝒜' → ℤ)
      (w' : σ → 𝒜' → A.v129527) (g : w354531)
    (p' p'' : ℝ), (∀ α, Loc (Z α)) → (∃ E : w648824 A n P 𝒜, w395727 ((P.1 : ℕ) ^ n) Z E p) →
        w932892 (w060389 g (v987712 φ Z)) Z' p' →
    w673423 φ w' w → p + p' + p'' ≤ 1 / 2 →
    S.w557519 P Z' w' a (g • y) (e + (∑ x, (a x : ℝ)) * Fintype.card 𝒜' * S.w176568 (p + p' + p'')) p''
def w792634 : Prop := ∀ {A : v166225} {n : ℕ} (S : v501792 A n) (P : A.w682678) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (Z : 𝒜 → v936915) (w : σ → 𝒜 → A.v129527) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ), P ∈ S.W →
      S.w557519 P Z w a y e p →
  w118321 S P Z w a y e p
def w932280 : Prop := ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 → v936915) (z : 𝒜 → ℝ) (x : ℝ),
    w931289 Z z 0 →
  (∀ {A : v166225} {n : ℕ} (S : v501792 A n), (∀ α, x ≤ z α) →
      S.w889322 Z (2 * Fintype.card 𝒜 * Real.exp (n * S.w794754 - x))) ∧
  ∀ (s : Set 𝒜) (f : (𝒜 → ℤ) → 𝒜 → ℤ), (∀ α, DependsOn (fun v => f v α) sᶜ) →
      (∀ v, ∀ α ∉ s, f v α = 0) →
    (∀ v : 𝒜 → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) → ∀ α, |(f v α : ℝ)| ≤ Real.exp (z α - x)) →
    ∃ g : w354531, w932892 (w060389 g Z) (v987712 (fun v => v + f v) Z) (2 * Fintype.card 𝒜 * Real.exp (-x))
def w148753 : Prop := ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 ⊕ 𝒜 → v936915) (z z₁ : 𝒜 → ℝ)
    (u : ℕ) (x : ℝ), 0 < u →
  0 ≤ x → w931289 Z (Sum.elim z₁ fun α => z α - Real.log u) 0 →
      (∀ α, Real.log u + x ≤ z₁ α ∧ z₁ α + x ≤ z α) →
  w931289 (v987712 (fun v α => v (.inl α) + u * v (.inr α)) Z) z (20 * Fintype.card 𝒜 * Real.exp (-x))
def w274531 : Prop := ∀ {A : v166225} {n : ℕ} (S : v501792 A n) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (Z : 𝒜 → v936915) (w : σ → 𝒜 → A.v129527) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' : ℝ),
      S.w889322 Z p → S.w135607 y → S.w135607 y' →
  S.w710721 Z w a y e p m → S.w710721 Z w b y' e' p m' → m + m' + S.w456622 < S.card →
  |dist y y' - w113447 S a b| ≤ e + e' + S.v159054 ∧ |w530770 y.w219048 y'.w219048 - w915440 S (fun x => (a x : ℝ)) fun x =>
      (b x : ℝ)| ≤
    e * w113447 S b 0 + e' * (w113447 S a 0 + 2 * e) + S.v159054 ^ 2 / 2 ∧ |w225675 y.w219048 - w113447 S a 0| ≤
        e ∧ |w225675 y - w113447 S a 0| ≤ e ∧ |y.v463997| ≤ e
def w639872 : Prop := ∀ {A : v166225} {n : ℕ} (S : v501792 A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] [DecidableEq σ] {ι : Type} [Fintype ι]
  (Z : 𝒜 → v936915) (w : σ → 𝒜 → A.v129527) (a : ι → σ × Fin n → ℝ≥0) (y : ι → A.M.F) (R : ℕ) (D e : ι → ℝ)
  (p m : ℝ),
  (∀ i, A.v011500 R (D i) (y i)) → Fintype.card ι * R ≤ S.w392597 → ∑ i, (D i + S.w894435) ≤ S.w806956 →
  S.w953472 m (fun P => w999350 P w ∧ ∀ i, S.w557519 P Z w (a i) (y i) (e i) p) →
  ∃ x, A.v011500 (Fintype.card ι * R) (∑ i, (D i + S.w894435)) x ∧
    S.w710721 Z w (∑ i, a i) x (∑ i, (e i + S.v159054)) p (m + Fintype.card ι * S.w456622)
def w238157 : Prop := ∀ {A : v166225} {n : ℕ} (S : v501792 A n) {k R H : ℕ} {N : Fin k → ℤ}
    {z : Fin k → A.M.F} (C : A.w569116 k R H N z)
  (s : A.v129527) (X T : ℝ), (∀ v, s ≠ N v) → 2 * H < S.pmin → ∑ v, A.D (z v) + w993491 S.c₀ k R H ≤
      X → w168457 s + H + 1 ≤ T →
  S.w953472 (4 * (k * R) * X / S.η + 2 * k * T) fun P =>
      Function.Injective (fun v => (N v : ZMod P.1)) ∧
    (∀ v, IsUnit (P.2 s - (N v : v608917 P.1))) ∧ dist (A.w420401 P (C.v892529 s))
      (v568159 P.1 (fun v => w910115 (N v : ZMod P.1)) (fun v => A.w420401 P (z v)) (w356867 (P.2 s))) ≤
               √(4 * (k * R) * S.η)
def w530675 : Prop := ∀ {A : v166225} {n : ℕ} (S : v501792 A n) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B]
  (Z : 𝒜 → v936915) (w : σ → 𝒜 → A.v129527) (a : σ × Fin n → ℝ≥0) (top bot : B → σ) {k R H : ℕ}
  {N : Fin k → ℤ} {z : Fin k → A.M.F}
  (C : A.w569116 k R H N z) (s : A.v129527) (e p m X T μ : ℝ), Function.Injective (Sum.elim top bot) →
  (∀ β, w004246 (fun j => a (top β, j)) fun j => a (bot β, j)) →
  ∑ β, (v296260 n S.κ (fun j => a (top β, j)) - v296260 n S.κ fun j => a (bot β, j)) ≤ μ →
      (∀ v, s ≠ N v) → 2 * H < S.pmin →
  ∑ v, A.D (z v) + w993491 S.c₀ k R H ≤ X → w168457 s + H + 1 ≤ T →
  S.w953472 m (fun P => w999350 P w ∧ ∀ v, S.w557519 P Z (w025540 top bot (fun _ => N v) w) a (z v) e p) →
  S.w710721 Z (w025540 top bot (fun _ => s) w) ((k : ℝ≥0) • a) (C.v892529 s)
      (k * e + √(4 * (k * R) * S.η) + √(2 * k * μ)) p
    (m + (4 * (k * R) * X / S.η + 2 * k * T))

structure w773632 {A : v166225} {n : ℕ} (S : v501792 A n) {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    (F : 𝒜 → v936915) : Prop where
  rep : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (w : σ → 𝒜 → A.v129527) a y e p m,
      S.w710721 F w a y e p m → S.w836350 F y e p m
  mono : ∀ y e p m e' p' m', S.w836350 F y e p m → e ≤ e' → p' ≤ p → m ≤ m' → S.w836350 F y e' p' m'
  box : ∀ y y' e e' p m m', S.w836350 F y e p m → S.w836350 F y' e' p m' → S.w135607 y → S.w135607 y' →
    S.w836350 F (y ⊞₂ y') (e + e' + S.v159054) p (m + m' + S.w456622)
  comp : ∀ y e p m (φ : ℝ → ℝ) (hφ : w560912.w143928 φ), LipschitzWith 1 φ → S.w836350 F y e p m →
      S.w836350 F (w560912.comp φ hφ y) e p m
  move : ∀ (φ ψ : (𝒜 → ℤ) → 𝒜 → ℤ) (g : w354531) y e p p' m, (∀ α, Loc (F α)) →
      w932892 (w060389 g F) (v987712 φ F) p' → w446596 ψ →
    (∀ v, ψ (φ v) = v) → S.w836350 F y e (p + p') m → S.w836350 F (g⁻¹ • y) e p m
  sym : ∀ I (g : w354531) y e p m m', S.w836350 F y e p m → S.v810589 I F g p m' →
      S.v735472 I (g • y) (2 * (w225675 y.w219048 + e)) e (m + m')
def w595590 : Prop := ∀ {A : v166225} {n : ℕ} (S : v501792 A n) {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    (F : 𝒜 → v936915), w773632 S F
def w279169 : Prop := ∀ {K : Type} [Field K] (W : w058570 K) {Γ : Type} (E : w131897 → Γ)
    (x : W.M.F) (δ : ℝ), Loc E →
  (∀ h : w354531, w205776 h E = E → h • x = x) → (∀ g : w354531, Indep (w205776 g E) E → dist x (g • x) ≤ δ) →
  (∀ h : w354531, dist x (h • x) ≤ 2 * δ) ∧ ∀ g g' : w354531, Indep (w205776 g E) E →
    Indep (w205776 g' (w080701.v908891 (w205776 g E) E)) (w080701.v908891 (w205776 g E) E) →
        dist (x ⊞₂ g • x) (g' • (x ⊞₂ g • x)) ≤ √2 * δ
def w143386 : Prop := ∀ {A : v166225} {n : ℕ} (S : v501792 A n) (I : Finset v642603) (y : A.M.F)
    (δ e m : ℝ), S.w135607 y → S.v735472 I y δ e m →
  (∃ g : w354531, E.v234420.w846758 I g ∧ S.v735472 I (y ⊞₂ g • y) (√2 * δ) (2 * e + S.v159054) (m + S.w456622)) ∧
  (m + S.w456622 < S.card → ∀ h : w354531, dist y (h • y) ≤ 2 * δ + 2 * e + S.v159054)
def w901559 : Prop := ∀ {A : v166225} {n : ℕ} (S : v501792 A n) (I : Finset v642603) (Φ : A.M.F → ℝ)
    {j₀ : ℕ} (h : Fin j₀ → w354531) (a₀ a₁ a' μ : ℝ),
  S.v494048 I Φ h a₀ a₁ a' μ → 0 ≤ a₀ → 0 ≤ a₁ → 0 ≤ a' → 0 ≤ μ →
      ∀ (j : ℕ) (y : A.M.F) (ρ : ℕ) (D δ e m : ℝ), A.v011500 ρ D y →
  2 ^ j * ρ ≤ S.w392597 → 2 ^ j * (D + S.w894435) ≤ S.w806956 → S.v735472 I y δ e m → 0 ≤ δ → 0 ≤ e →
      m + (j + 1) * S.w456622 < S.card →
  Φ y ≤ (a₀ + j * a') * w225675 y.w219048 + a₁ * (2 * δ / √2 ^ j + 2 * (e + S.v159054)) + μ
def v646900 : Prop := ∀ {𝔏 : Type} [w694147 𝔏] (v : w877358 𝔏) (x x' T : w560912 𝔏) (c : ℝ),
  v.b x' (v.v885041 x) - w530770 x.w219048 x'.w219048 ≤ c → v.b x (v.v885041 x') - w530770 x'.w219048 x.w219048 ≤ c →
  (v.b T (v.v885041 x) + v.b T (v.v885041 x')) / 2 - w225675 T.w219048 * √(2 * c + w225675 x.w219048 * √c) ≤
      v.b T (v.v885041 ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x')))

end w439130.w906888.w682013
