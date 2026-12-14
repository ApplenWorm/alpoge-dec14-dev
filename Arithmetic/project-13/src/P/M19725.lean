import P.M08893
import P.M88393
import P.M71507

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w357961.w080701.w849039 w903466

structure w626514 (p n : ℕ) (l θ R : ℝ≥0) (t J : ℝ) : Prop where
  w023496 : 7 ≤ p
  sum : θ + R = 3 * l
  le : θ ≤ 2 * l ∧ l ≤ R ∧ R ≤ 2 * l
  w536605 : n * Real.log p ≤ t ^ 2 ∧ 4 ≤ t ∧ t ^ 2 ≤ J
  w176568 : 16 * l * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) ≤ 1

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {j : ℕ}

def pre (c : ℝ≥0) (x : w583508 W j) : w583508 W (j + 1) := fun L => c • w851296 W (w117678 p 0 ∘ L) ⊞₂ x (w467582 p j ∘ L)
def v645221 {D : v873289 W} {η l : ℝ} (L : w057328 D η l) : ℕ → ∀ j, w583508 W j
  | i + 1, j + 1 => w419586 (v645221 L i j)
  | _, j => L.G j
structure w914024 (l θ R : ℝ≥0) (t : ℝ) (x : w583508 W (j + 1)) (x' : w583508 W j) (q : w583508 W (j + 1)) :
    Prop where
  w228972 : w762319 x ∧ w762319 x' ∧ w762319 q
  le : Le x (w851296 W) ∧ Le x' (w851296 W) ∧ Le q fun E => R • w851296 W E
  split : ∀ {Δ : Type} A₁ A₂ (Z : w131897 → Δ) (c : Fin 3 → W.M.F), w369767 (v908891 A₁ A₂) →
      Indep (v908891 A₁ A₂) Z → (∀ v, v050344 Z (c v)) →
    dist (w136360 θ fun v => (l • x (v642264 A₁ A₂ (w074350 v)) ⊞₂ l • x'.up (j + 1) A₂) ⊞₂ c v)
      ((q (v642264 A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂ w136360 θ c) ^ 2 ≤
          20 * l * t * w225675 (w962033 (w136360 θ c))
def w480704 (θ : ℝ≥0) (y : w583508 W (j + 1)) (y' : w583508 W j) (E E₂ : w131897 → ZMod (p ^ (j + 1))) : W.M.F :=
  w136360 θ fun v => y (v642264 E E₂ ((w074350 v : ℤ) - 6)) ⊞₂ y'.up (j + 1) E₂
def w122050 (θ : ℝ≥0) (y : w583508 W (j + 1)) (y' : w583508 W j) (y₄ : w583508 W (j + 1)) : Prop :=
  Eqv y₄ ∧ ∀ E E₂, w369767 (v908891 E E₂) → y₄ E = w831599 E (w480704 θ y y' E E₂)

section Source
variable {Δ : Type} {Q : ℕ} [NeZero Q] (Z : w131897 → Δ) (x : Δ → ZMod Q) (a : W.M.F)
structure v214822 (j : ℕ) (m J : ℝ) : Prop where
  loc : Loc Z
  w405995 : w369767 (x ∘ Z)
  fix : v050344 Z a
  size : 2 * (p : ℝ) ^ j ≤ m ∧ m * J ^ 5 ≤ Q ∧ Real.log Q ≤ J
def w936722 (l : ℝ≥0) (V : w131897 → ℤ) : W.M.F := w831599 V (a ⊞₂ l • w851296 W (v156606 (x ∘ Z) V))
def w462865 (l : ℝ≥0) (Y : w583508 W j) : Prop :=
  Eqv Y ∧ ∀ E, w369767 E → Indep E Z → Y E = w936722 Z x a l (w136914 E)
def w633124 {Γ : Type} (J : ℝ) (T : w131897 → Γ) (S : Γ → ℤ) (g : w328301) : Prop :=
  w205776 g T = T ∧ v780494 (fun ω => w205776 g (x ∘ Z) ω ≠ v156606 (x ∘ Z) (S ∘ T) ω) ≤ J⁻¹ ^ 3
def w949109 (j : ℕ) (m J d : ℝ) : Prop := ∀ {Γ : Type} (T : w131897 → Γ) (S : Γ → ℤ), Indep T Z →
  (∀ ω, |(S (T ω) : ℝ)| ≤ m ∧ (p : ℤ) ^ j ∣ S (T ω)) → ∃ g, w633124 Z x J T S g ∧ dist (g • a) a ≤ d
def w573637 (q : w583508 W j) (m J d : ℝ) : Prop :=
  ∀ {Γ : Type} (T : w131897 → Γ) (S : Γ → ℤ), Indep T Z → (∀ ω, |(S (T ω) : ℝ)| ≤ m) →
  w369767 (w398963 (p ^ j) (S ∘ T)) → ∃ g, w633124 Z x J T S g ∧
      dist (g • a ⊞₂ q (w398963 _ (S ∘ T))) (a ⊞₂ q (w398963 _ (S ∘ T))) ≤ d
def w856118 (r : w583508 W j) (d : ℝ) : Prop := w074979 d r Z (fun z => ((x z).val : ZMod (p ^ j))) a
end Source

def w078492 {D : v873289 W} {η l : ℝ} (L : w057328 D η l) (n : ℕ) (E : w131897 → Fin n → ZMod (p ^ n)) :
    W.M.F :=
  w381257 Finset.univ fun i : Fin n => w170394 η l • (L.G (n - i)).up n fun ω => E ω i
structure v887503 (n : ℕ) (q : ℕ → ℕ) where
  idx : ℕ → ℕ
  box : ∀ i : Fin n, Box (q i) (q (i + 1))
  w076362 : ∀ i : Fin n, (box i).w688841 = idx i ∧ (box i).w369714 = idx (i + 1)
abbrev v887503.X {n q} (c : v887503 n q) (i : ℕ) : w131897 → ZMod (q i) := v724479 (q i) (c.idx i)
abbrev v887503.name {n q} (c : v887503 n q) (i : ℕ) : v642603 := v558972 (q i) (c.idx i)
def w652623 {D : v873289 W} {η l : ℝ} (L : w057328 D η l) {n q} (c : v887503 n q) (I : Finset v642603)
    (δ : ℝ) (u : W.M.F) : Prop :=
  ∀ E : w131897 → Fin n → ZMod (p ^ n), w369767 E → Indep E (w886509 I) →
    dist (w078492 L n (fun ω i => E ω i + w398963 _ (w136914 (c.X i)) ω) ⊞₂ u) (w078492 L n E ⊞₂ u) ≤ δ

end w439130.E.w999802
