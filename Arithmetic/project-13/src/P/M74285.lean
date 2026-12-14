import P.M19725

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w357961.w080701.w849039 w903466

def w544833 : Prop := ∀ {Γ Δ Θ : Type} {T : w131897 → Γ} {Z : w131897 → Δ} {E : w131897 → Θ},
    Indep T Z → Loc E →
  ∃ g : w328301, w205776 g T = T ∧ Indep (v908891 (w205776 g E) T) Z

def w682060 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {w103826 : w630197 p} {n : ℕ}
    {lam η e : ℝ} {Γ Δ : Type}
  (S : w379801 w103826 n lam η) {Z : w131897 → Γ} {T : w131897 → Δ} {y : S.W.M.F} {r : w103826.M.F}, Loc Z → Loc T →
      v050344 T y →
  (∀ g : w328301, w205776 g Z = Z → dist r (S.v133105 (g • y)) ≤ e) → dist r (S.v133105 (w831599 Z y)) ≤ e

def w742529 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense]
    {Γ Δ : Type} [Fintype Γ]
  [AddCommGroup Γ] {x y : (w131897 → Γ) → W.M.F} {Z : w131897 → Δ} {f : Δ → Γ} {z : W.M.F} {a b : ℝ}, Eqv x →
      w762319 y → v050344 Z z →
  w838105 a x y → w074979 b y Z f z → w074979 (2 * a + 2 * b) x Z f z

def w224931 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense]
    {n j : ℕ} {l ρ : ℝ≥0}
  {t J η : ℝ} {D : v873289 W} (L : w057328 D η l), w626514 p n l (w938979 η l) (w999028 η l) t J →
      w080701.w478944 p η l → j < n →
  1 ≤ ρ → w914024 l (w938979 η l) (w999028 η l) t (w419586 (L.G j)) (L.G j) (L.q j) ∧
    w762319 (v551651 W l fun E => ρ • L.q j E) ∧ Le (v551651 W l fun E => ρ • L.q j E) fun E =>
            l • L.G (j + 1) E

def w040190 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense]
    {n j : ℕ} {l ρ : ℝ≥0}
  {t J η η' : ℝ} {D : v873289 W} (L : w057328 D η' l), w626514 p n l (w938979 η l) (w999028 η l) t J →
      w080701.w478944 p η l →
  w080701.w478944 p η' l → 1 ≤ ρ → η = η' + 2 / ρ → j < n →
  ∃ q, w914024 l (w938979 η l) (w999028 η l) t (L.G (j + 1)) (L.G j) q ∧
      Le (fun E => l • L.G (j + 1) E) fun E => ρ • q E

def w227708 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {j : ℕ}
    (θ : ℝ≥0)
  {y : w583508 W (j + 1)} {y' : w583508 W j}, 7 ≤ p → Eqv y → Eqv y' → ∃ y₄, w122050 θ y y' y₄

def w579417 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {j : ℕ}
    {l θ R : ℝ≥0} {t d π : ℝ}
  {x y q y₄ : w583508 W (j + 1)} {x' y' : w583508 W j}, 7 ≤ p → w914024 l θ R t x x' q → Eqv y → Eqv y' →
      w122050 θ y y' y₄ →
  0 ≤ t → (∀ E E₂, w369767 (v908891 E E₂) → w225675 (w962033 (w480704 θ y y' E E₂)) ≤ π) →
  (w838105 d (fun E => l • x E) y → w838105 d (fun E => l • x' E) y' →
      w838105 (6 * d + 2 * √(20 * l * t * π)) q y₄) ∧
  (w838105 d y (fun E => l • x E) → w838105 d y' (fun E => l • x' E) →
      w838105 (6 * d + 2 * √(20 * l * t * π)) y₄ q)

def w827872 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {j : ℕ}
    {l : ℝ≥0} {d η η' ν : ℝ}
  {D : v873289 W} (L : w057328 D η l) (L' : w057328 D η' l) {y : w583508 W j}, w080701.w478944 p η l →
      w080701.w478944 p η' l →
  j * v489123 η ≤ 1 → j * v489123 η' ≤ 1 → Eqv y → w838105 d (fun E => l • L'.G j E) y →
      (w838105 d y fun E => l • L.G j E) →
  (∀ E, w369767 E → w225675 (w962033 (y E)) ≤ ν) → ∀ E, w369767 E →
  dist (y E) (l • L'.G j E) ^ 2 ≤ l ^ 2 * (j * (v489123 η - v489123 η')) + (d + ν) * (4 * l + (d + ν))

def w566130 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {j : ℕ}
    {c : ℝ≥0} {x x' : w583508 W j},
  w762319 x → (Le x fun E => c • w851296 W E) → w762319 x' → ∀ A₁ A₂, w369767 (v908891 A₁ A₂) → ∀ s : ℤ,
  pre c x (v642264 A₁ A₂ s) ⊞₂ pre c x' A₂ =
    c • w851296 W (v908891 (w117678 p 0 ∘ A₁) (w117678 p 0 ∘ A₂)) ⊞₂
        (x (v642264 (w467582 p j ∘ A₁) (w467582 p j ∘ A₂) s) ⊞₂ x' (w467582 p j ∘ A₂))

def w561869 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {j : ℕ}
    {c : ℝ≥0} {x : w583508 W j},
  w762319 x → (Le x fun E => c • w851296 W E) →
  w762319 (pre c x) ∧ Le (pre c x) (fun E => c • w851296 W E) ∧ ∀ x', w762319 x' → Le x x' →
          Le (pre c x) (pre c x')

def w514330 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {j : ℕ}
    {l θ R : ℝ≥0} {t : ℝ}
  {x q : w583508 W (j + 1)} {x' : w583508 W j}, 7 ≤ p → θ + R = 3 * l → w914024 l θ R t x x' q →
  w914024 l θ R t (w419586 x) (w419586 x') (pre R q)

def w364306 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {j : ℕ}
    {l R ρ : ℝ≥0} {q : w583508 W j},
  l ≤ ρ * R → w762319 q → ∀ E, w369767 E → v551651 W l (fun E => ρ • pre R q E) E =
      pre l (v551651 W l fun E => ρ • q E) E

def w322018 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {j : ℕ}
    {l : ℝ≥0} {η : ℝ}
  {D : v873289 W} (L : w057328 D η l) (E : w131897 → ZMod (p ^ j)), w369767 E → v645221 L j j E = w851296 W E

def w578497 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense]
    {n i j : ℕ} {l ρ : ℝ≥0}
  {t J η : ℝ} {D : v873289 W} (L : w057328 D η l), w626514 p n l (w938979 η l) (w999028 η l) t J →
      w080701.w478944 p η l → 1 ≤ ρ →
  i ≤ j → j < n → ∃ q, w914024 l (w938979 η l) (w999028 η l) t (v645221 L (i + 1) (j + 1)) (v645221 L i j) q ∧
    w762319 (v551651 W l fun E => ρ • q E) ∧ Le (v551651 W l fun E => ρ • q E) fun E =>
            l • v645221 L i (j + 1) E

def w340348 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense]
    {j Q : ℕ} [NeZero Q] {Δ : Type}
  (l : ℝ≥0) {J m : ℝ} {Z : w131897 → Δ} {x : Δ → ZMod Q} {a : W.M.F}, v214822 Z x a j m J → ∃ Y : w583508 W j,
      w462865 Z x a l Y

def w135819 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {n j Q : ℕ}
    [NeZero Q] {Δ : Type}
  {l θ R : ℝ≥0} {t J m d : ℝ} {Z : w131897 → Δ} {x : Δ → ZMod Q} {a : W.M.F} {Y : w583508 W j},
      w626514 p n l θ R t J → j ≤ n →
  v214822 Z x a j m J → w462865 Z x a l Y → w949109 Z x a j m J d → ∀ V : w131897 → ℤ, Indep V Z →
      (∀ ω, 2 * |(V ω : ℝ)| ≤ m) →
  ∀ E, w369767 E → v780494 (fun ω => E ω ≠ w398963 _ V ω) ≤ J⁻¹ ^ 4 → dist (w936722 Z x a l V) (Y E) ≤ d + 1

def w069902 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {n j Q : ℕ}
    [NeZero Q] {Δ : Type}
  {l θ R : ℝ≥0} {t J m d : ℝ} {Z : w131897 → Δ} {x : Δ → ZMod Q} {a : W.M.F} {Y : w583508 W j},
      w626514 p n l θ R t J → j ≤ n →
  v214822 Z x a j m J → w462865 Z x a l Y → w949109 Z x a j m J d → w838105 (d + 1) Y fun E => l • w851296 W E

def w542658 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {n j Q : ℕ}
    [NeZero Q] {Δ : Type}
  {l θ R : ℝ≥0} {t J m d : ℝ} {Z : w131897 → Δ} {x : Δ → ZMod Q} {a : W.M.F} {Y r : w583508 W j},
      w626514 p n l θ R t J → j ≤ n →
  v214822 Z x a j m J → w462865 Z x a l Y → w762319 r → (Le r fun E => l • w851296 W E) → w856118 Z x a r d →
      w838105 (d + 1) r Y

def w863848 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {n j Q : ℕ}
    [NeZero Q] {Δ : Type}
  {l θ R ρ : ℝ≥0} {t J m d ν : ℝ} {Z : w131897 → Δ} {x : Δ → ZMod Q} {a : W.M.F} {Y q : w583508 W j},
      w626514 p n l θ R t J →
  j ≤ n → v214822 Z x a j m J → w462865 Z x a l Y → w762319 q → 1 ≤ ρ →
      (∀ E, w369767 E → w225675 (q E) ≤ 2 * ρ * l * t) →
  w762319 (v551651 W l q) → w573637 Z x a q m J d → (∀ E, w369767 E → w225675 (w962033 (Y E)) ≤ ν) →
  w838105 (d + 1 + 2 * √(6 * ρ * l * t * ν)) Y (v551651 W l q)

def w570073 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense]
    {n j Q : ℕ} [NeZero Q]
  {l θ R : ℝ≥0} (ρ : ℝ≥0) {t J m e : ℝ} {X : w131897 → ZMod Q} {a : W.M.F} {y : w583508 W j},
      w626514 p n l θ R t J → j ≤ n →
  v214822 X id a j m J → Eqv y → (p : ℝ) ^ n ≤ m →
  (∀ E : w131897 → ZMod (p ^ n), w369767 E → v780494 (fun ω => E ω ≠ w398963 _ (w136914 X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) →
  w949109 X id (ρ • a) j m J (2 * ρ * e) ∧
  (∀ (r : w583508 W j) (c : ℝ), Eqv r → Le r (fun E => l • w851296 W E) → w838105 c r (fun E => ρ • y E) →
    w856118 X id (ρ • a) r (c + 2 * ρ * e + 1)) ∧
  ∀ (q : w583508 W j) (b : ℝ), w838105 b y q → w573637 X id (ρ • a) (fun E => ρ • q E) m J (ρ * (b + 2 * e))

def w204106 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {n : ℕ}
    {l θ R : ℝ≥0} {t J η : ℝ}
  {D : v873289 W} (L : w057328 D η l) {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : v887503 n q)
  {I : Finset v642603},
  w626514 p n l θ R t J → w080701.w478944 p η l → (∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) →
      (∀ i, 2 ≤ q i) →
  (∀ i < n, c.name i ∈ I) →
  w652623 L c I 0 (w170394 η l • w851296 W fun ω (i : Fin n) => c.X i ω)

def w922211 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {σ Γ : Type}
    [Fintype σ] [DecidableEq σ]
  {Z : σ → w131897 → Γ} {x : σ → W.M.F} {s : Finset σ} {i : σ}, w380137 Z →
      (∀ α, w521195 (x α) ∧ v050344 (Z α) (x α)) → i ∈ s →
  w381257 s x = x i ⊞₂ w381257 (s.erase i) x

def w092033 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {n j k : ℕ}
    {l : ℝ≥0} {η : ℝ} {Δ : Type}
  {D : v873289 W} (L : w057328 D η l) {c : Fin k → ℤ} {E : w131897 → ZMod (p ^ n)} {Z : w131897 → Δ}
  {y : Fin k → W.M.F},
  w080701.w478944 p η l → j ≤ n → (Function.Injective fun i => (c i : ZMod p)) → w369767 E → Indep E Z →
      (∀ v, v050344 Z (y v)) →
  ∀ (α : ℝ≥0) (s : ℤ), w512847 p c (fun v => α • (L.G j).up n E ⊞₂ y v) s =
      ((k : ℝ≥0) * α) • (L.G j).up n E ⊞₂ w512847 p c y s

def w127799 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {n j k : ℕ}
    {l : ℝ≥0} {η : ℝ} {Δ : Type}
  {D : v873289 W} (L : w057328 D η l) {c : Fin k → ℤ} {E₁ E₂ : w131897 → ZMod (p ^ n)} {Z : w131897 → Δ}
  {y : Fin k → W.M.F}
  {x : ℤ → W.M.F}, w080701.w478944 p η l → j < n → 3 ≤ k →
      (Function.Injective fun i => (c i : ZMod p)) →
  w369767 (v908891 E₁ E₂) → Indep (v908891 E₁ E₂) Z → (∀ v, v050344 Z (y v)) →
  (∀ s, x s = w170394 η l • (L.G (j + 1)).up n (v642264 E₁ E₂ s) ⊞₂ w170394 η l • (L.G j).up n E₂) → ∀ s : ℤ,
  w512847 p c (fun v => x (c v) ⊞₂ y v) s = w512847 p c (fun v => x (c v)) s ⊞₂ w512847 p c y s ∧
    dist (w512847 p c (fun v => x (c v)) s) ((k : ℝ≥0) • x s) ^ 2 = v579514 η l ^ 2 - lo η l ^ 2

def w927146 {N n : ℕ} (E : w131897 → Fin (n + 1) → ZMod N) (i : Fin n) (v : ℤ) : w131897 → Fin n → ZMod N :=
  fun ω a => if a = i then E ω a.castSucc + v * E ω i.succ else E ω a.castSucc

def w967288 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {n k : ℕ}
    {l : ℝ≥0} {t η : ℝ}
  {Δ : Type} {D : v873289 W} (L : w057328 D η l) {c : Fin k → ℤ} {E : w131897 → Fin (n + 1) → ZMod (p ^ n)}
  {Z : w131897 → Δ}
  {y : Fin k → W.M.F} (i : Fin n), w080701.w478944 p η l → 0 < t → η ≤ t⁻¹ ^ 2 → 3 ≤ k → (l : ℝ) ≤ k →
  (Function.Injective fun a => (c a : ZMod p)) → w369767 E → Indep E Z → (∀ v, v050344 Z (y v)) →
  dist ((k : ℝ≥0)⁻¹ • w512847 p c (fun v => w078492 L n (w927146 E i (c v)) ⊞₂ y v) 0)
    (w078492 L n (w927146 E i 0) ⊞₂ (k : ℝ≥0)⁻¹ • w512847 p c y 0) ≤ 2 / t

def w697349 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {n : ℕ}
    {l θ R : ℝ≥0}
  {t J η δ : ℝ} {D : v873289 W} (L : w057328 D η l) {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : v887503 n q)
  {I : Finset v642603}
  {u : W.M.F} (i : Fin n) (v : ℕ) {E : w131897 → Fin (n + 1) → ZMod (p ^ n)}, w626514 p n l θ R t J →
      w080701.w478944 p η l →
  (∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) → (∀ i, 2 ≤ q i) → (∀ i ≤ n, c.name i ∈ I) →
      v050344 (w886509 I) u →
  w652623 L c I δ u → (v : ℝ) ≤ J ^ 40 → w369767 E → Indep E (w886509 I) →
  dist (w078492 L n (w927146 (fun ω a => E ω a + w398963 _ (w136914 (c.X a)) ω) i v) ⊞₂ (c.box i).g v • u)
    (w078492 L n (w927146 E i v) ⊞₂ (c.box i).g v • u) ≤ δ + 1 / 2

def w548929 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {n k : ℕ}
    {l θ R : ℝ≥0}
  {t J η δ : ℝ} {D : v873289 W} (L : w057328 D η l) {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : v887503 n q)
  {I : Finset v642603}
  {u : W.M.F} (i : Fin n) (v : Fin k → ℕ), w626514 p n l θ R t J → w080701.w478944 p η l →
  (∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) → (∀ i, 2 ≤ q i) → η ≤ t⁻¹ ^ 2 →
      (∀ i ≤ n, c.name i ∈ I) → v050344 (w886509 I) u →
  w652623 L c I δ u → 3 ≤ k → (l : ℝ) ≤ k → (∀ a, (v a : ℝ) ≤ J ^ 40) →
      (Function.Injective fun a => (v a : ZMod p)) →
  v050344 (w886509 I) ((k : ℝ≥0)⁻¹ • w512847 p (fun a => (v a : ℤ)) (fun a => (c.box i).g (v a) • u) 0) ∧
    w652623 L c I (δ + 2) ((k : ℝ≥0)⁻¹ • w512847 p (fun a => (v a : ℤ)) (fun a => (c.box i).g (v a) • u) 0)

def w644144 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {n : ℕ}
    {l θ R : ℝ≥0}
  {t J m η δ e : ℝ} {D : v873289 W} (L : w057328 D η l) {q : ℕ → ℕ} [∀ i, NeZero (q i)]
  (c : v887503 n q) {I : Finset v642603}
  {u : W.M.F}, w626514 p n l θ R t J → w080701.w478944 p η l →
      (∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) →
  (∀ i, 2 ≤ q i) → (∀ i < n, c.name i ∈ I) → c.name n ∉ I → v050344 (w886509 I) u → w652623 L c I δ u →
  (∀ k : Fin n, dist ((c.box k).g p • u) u ≤ e) → m * J ^ 5 ≤ q n → (n : ℝ) ≤ J →
      ∀ (i : Fin n) (x : _ → ZMod (q i)),
  x ∘ w886509 (insert (c.name n) I) = c.X i →
  w949109 (w886509 (insert (c.name n) I)) x ((l / w170394 η l) • u) (n - i) m J (4 * n * e) ∧
    w856118 (w886509 (insert (c.name n) I)) x ((l / w170394 η l) • u) (fun E => l • L.G (n - i) E) (2 * δ)

end w439130.E.w999802
