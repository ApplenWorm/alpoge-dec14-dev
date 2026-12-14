module

public import P.M23576
public import P.M26407
public import P.M84161

namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w523772 v036057 v551651 w831599)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w080701
open _root_.w357961 _root_.w357961.w080701
open w903466

section w643685
variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [PerfectRing K p]
open Classical in
def w512847 {k : ℕ} (c : Fin k → ℤ) (z : Fin k → M.F) (s : ℤ) : M.F :=
  w926984 p (Finset.univ.image fun i => ((c i : K) : OnePoint K))
    (fun v => if h : ∃ i, ((c i : K) : OnePoint K) = v then z h.choose else 0)
    ((s : K) : OnePoint K)
end w643685

def w074350 : Fin 3 → ℕ := ![0, 2, 3]
def w938979 (η l : ℝ) : ℝ≥0 := (l * (2 - η / 2)).toNNReal
def w999028 (η l : ℝ) : ℝ≥0 := (v579514 η l).toNNReal
def w170394 (η l : ℝ) : ℝ≥0 := (lo η l).toNNReal
def v642264 {m : ℕ} (E₁ E₂ : w131897 → ZMod m) (s : ℤ) : w131897 → ZMod m := fun ω => E₁ ω + (s : ZMod m) * E₂ ω
def w213991 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] (α : ℝ) (x y : X) : X :=
  (1 - α).toNNReal • x ⊞₂ α.toNNReal • y

variable {p : ℕ} [Fact p.Prime] [NeZero p]
structure v298554 (W : w630197 p) (n : ℕ) (lam η : ℝ) where
  G : ℕ → (w131897 → ZMod (p ^ n)) → W.M.F
  q : ℕ → (w131897 → ZMod (p ^ n)) → W.M.F
  f : ℕ → (w131897 → ZMod (p ^ n)) → W.M.F
  w006941 : ∀ E, w369767 E → G 0 E = 0
  w907751 : ∀ j ≤ n, w762319 (G j)
  w375785 : ∀ j ≤ n, Le (G j) (G j)
  w279611 : ∀ j ≤ n, ∀ E, w369767 E → G j (fun ω => -E ω) = G j E
  w145197 : ∀ j ≤ n, ∀ E E', w369767 E → w369767 E' → (∀ ω, (p : ZMod (p ^ n)) ^ j ∣ E ω - E' ω) →
    G j E = G j E'
  w515524 : ∀ j ≤ n, Le (G j) (w851296 W)
  w804817 : ∀ j ≤ n, ∀ E, w369767 E → w225675 (G j E) ^ 2 = j * v489123 η ∧ w523772 (G j E)
  w214300 : ∀ j < n, ∀ α ∈ Set.Icc (0 : ℝ) 1, w762319 fun E => w213991 α (G j E) (G (j + 1) E)
  w090835 : ∀ j < n, ∀ α ∈ Set.Icc (0 : ℝ) 1, Le (fun E => w213991 α (G j E) (G (j + 1) E)) (w851296 W)
  w793428 : ∀ j < n, ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ E, w369767 E → w523772 (w213991 α (G j E) (G (j + 1) E)) ∧
    w225675 (w213991 α (G j E) (G (j + 1) E)) ^ 2 ≤ (j + 1) * v489123 η ∧
    dist (w213991 α (G j E) (G (j + 1) E)) (G (j + 1) E) ^ 2 = (1 - α) ^ 2 * v489123 η
  w146884 : ∀ j < n, w762319 (q j)
  w213170 : ∀ j < n, Le (q j) fun E => w999028 η lam • w851296 W E
  w215372 : ∀ j < n, ∀ E, w369767 E → w225675 (q j E) ≤ 2 * lam * √(n + 1)
  w628497 : ∀ j < n, w762319 (f j)
  w079639 : ∀ j < n, Le (f j) (w851296 W)
  w647571 : ∀ j < n, ∀ E, w369767 E → w225675 (f j E) ^ 2 = Real.log p + j * v489123 η
  w371964 : ∀ j < n, ∀ E₁ E₂, w369767 (v908891 E₁ E₂) → w523772 (q j E₁ ⊞₂ w999028 η lam • G j E₂)
  w135095 : ∀ j < n, ∀ E₁ E₂ (s s' : ℤ), w369767 (v908891 E₁ E₂) → (p : ℤ) ∣ s - s' →
    q j (v642264 E₁ E₂ s) ⊞₂ w999028 η lam • G j E₂ = q j (v642264 E₁ E₂ s') ⊞₂ w999028 η lam • G j E₂
  w968432 : ∀ j < n, ∀ (r : (w131897 → ZMod (p ^ n)) → W.M.F), r = f j ∨ r = G (j + 1) →
    ∀ E₁ E₂, w369767 (v908891 E₁ E₂) →
    let x := fun v : Fin 3 => lam.toNNReal • r (v642264 E₁ E₂ (w074350 v)) ⊞₂ lam.toNNReal • G j E₂
    let u := w512847 p (fun v => (w074350 v : ℤ)) x 6
    w521195 u ∧ v036057 W (w938979 η lam) u = q j (v642264 E₁ E₂ 6) ⊞₂ w999028 η lam • G j E₂ ∧
    ∀ {Δ : Type} (Z : w131897 → Δ) (y : Fin 3 → W.M.F), Indep (v908891 E₁ E₂) Z → (∀ v, v050344 Z (y v)) →
      w512847 p (fun v => (w074350 v : ℤ)) (fun v => x v ⊞₂ y v) 6 = u ⊞₂ w512847 p (fun v => (w074350 v : ℤ)) y 6
  w196907 : ∀ j < n, ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ E, w369767 E →
    w521195 (v551651 W lam.toNNReal (fun E' => ρ • q j E') E) ∧
    dist (v551651 W lam.toNNReal (fun E' => ρ • q j E') E) (lam.toNNReal • G (j + 1) E) ^ 2 ≤
      lam ^ 2 / ρ
  w557169 : ∀ j < n, ∀ ϱ : ℝ≥0, lam ≤ ϱ → ∀ E E', w369767 (v908891 E E') →
    w831599 E (lam.toNNReal • w851296 W (v642264 E E' p) ⊞₂ ϱ • G j E') = lam.toNNReal • f j E
  w903478 : ∀ j < n, ∀ (k : ℕ) (c : Fin k → ℤ) (s : ℤ) (α : ℝ) E₁ E₂, 3 ≤ k →
    Function.Injective (fun i => (c i : ZMod p)) → 2 * Real.exp (v489123 η) / k ≤ α → α ≤ 1 →
    w369767 (v908891 E₁ E₂) →
    let x := fun v : Fin k =>
      w170394 η lam • (w213991 α (G j (v642264 E₁ E₂ (c v))) (G (j + 1) (v642264 E₁ E₂ (c v))) ⊞₂ G j E₂)
    (∀ v, (k * w225675 (x v)) ^ 2 - w225675 (w512847 p c x s) ^ 2 ≤ 2 * k * lo η lam * (v579514 η lam - lo η lam)) ∧
    dist (((k : ℝ≥0) * w170394 η lam)⁻¹ • w512847 p c x s)
      (w213991 (α - 1 / k) (G j (v642264 E₁ E₂ s)) (G (j + 1) (v642264 E₁ E₂ s)) ⊞₂
        w213991 (1 / k) (G j E₂) (G (j + 1) E₂)) ≤
        η * √(2 * v489123 η) / k
  w924127 : ∀ j < n, ∀ (k : ℕ) (c : Fin k → ℤ) (s : ℤ) E₁ E₂, 3 ≤ k →
    Function.Injective (fun i => (c i : ZMod p)) → w369767 (v908891 E₁ E₂) →
    dist (w512847 p c (fun v => q j (v642264 E₁ E₂ (c v)) ⊞₂ w999028 η lam • G j E₂) s)
      ((k : ℝ≥0) • (q j (v642264 E₁ E₂ s) ⊞₂ w999028 η lam • G j E₂)) ≤ 7 * lam * √(v489123 η)

def v298554.w950745 {W : w630197 p} {n : ℕ} {lam η : ℝ} (T : v298554 W n lam η) (j : ℕ) (α : ℝ)
    (E : w131897 → ZMod (p ^ n)) : W.M.F := w213991 α (T.G j E) (T.G (j + 1) E)

structure w379801 (w103826 : w630197 p) (n : ℕ) (lam η : ℝ) where
  W : w630197 p
  [dense : W.IsDense]
  φ : W.M.tov747052.Hom w103826.M.tov747052
  w553964 : ∀ S : W.M.Sub Unit, w322504.w553964 (M := w103826.M) (φ.app Unit S) = w322504.w553964 S
  w436187 : ∀ (g : w328301) (y : W.M.F), w322504.w842033 φ w553964 (g • y) = g • w322504.w842033 φ w553964 y
  w064779 : ∀ x : w142571 v642603, x.v818032 → w322504.w842033 φ w553964 (W.F x) = w103826.F x
  T : v298554 W n lam η
attribute [instance] w379801.dense
def w379801.v133105 {w103826 : w630197 p} {n : ℕ} {lam η : ℝ} (S : w379801 w103826 n lam η) (y : S.W.M.F) : w103826.M.F :=
  w322504.w842033 S.φ S.w553964 y

end w357961.w534253.w357961.w080701
