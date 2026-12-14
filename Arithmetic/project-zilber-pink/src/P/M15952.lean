module

public import P.M93973

import P.M08120

import P.M24327

namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w325495)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w534253.w357961.w080701
open _root_.w357961 _root_.w357961.w080701

open w903466 v767560

variable {p : ℕ} [Fact p.Prime] {W : w630197 p}

def w392675 {n : ℕ} (x y : w583508 W n) (α : ℝ≥0) : w583508 W n := fun E => (1 - α) • x E ⊞₂ α • y E

abbrev w583508.mul {n : ℕ} (c : ℝ≥0) (x : w583508 W n) : w583508 W n := fun E => c • x E

structure v501792 (D : v873289 W) (n : ℕ) (η l : ℝ) where
  G : ℕ → w583508 W n
  f : ℕ → w583508 W n
  q : ℕ → w583508 W n
  w006941 : ∀ E, G 0 E = 0
  w907751 : ∀ j ≤ n, w762319 (G j)
  w145197 : ∀ j ≤ n, ∀ E E', (∀ ω, (p : ZMod (p ^ n)) ^ j ∣ E ω - E' ω) → G j E = G j E'
  w200134 : ∀ j ≤ n, ∀ (β : (ZMod (p ^ n))ˣ) E, w369767 E → G j (fun ω => β * E ω) = G j E
  w515524 : ∀ j j', j ≤ j' → j' ≤ n → Le (G j) (G j')
  w862361 : ∀ j ≤ n, Le (G j) (w851296 W)
  w308441 : ∀ j ≤ n, ∀ E, w369767 E → w530770 (w851296 W E) (G j E) = j * v489123 η ∧ w225675 (G j E) ^ 2 = j * v489123 η
  w723925 : ∀ j ≤ n, ∀ E, w369767 E →
    w623087 (w532075 W n E) (G j E) (w901719 D n (fun i => if i < j then w609296 η l else 0) E)
  w284158 : ∀ j < n, ∀ L L', w369767 (v908891 L L') →
    G (j + 1) (fun ω => L ω + p * L' ω) ⊞₂ G j L' = G (j + 1) L ⊞₂ G j L'
  w628497 : ∀ j < n, w762319 (f j)
  w310133 : ∀ j < n, Le (f j) (w851296 W)
  w647571 : ∀ j < n, ∀ E, w369767 E → w225675 (f j E) ^ 2 = Real.log p + j * v489123 η
  w088314 : ∀ j < n, ∀ E E', (∀ ω, (p : ZMod (p ^ n)) ^ (j + 1) ∣ E ω - E' ω) → f j E = f j E'
  w792557 : ∀ j < n, Le (f j) (f j)
  w167717 : ∀ j < n, ∀ L L', w369767 (v908891 L L') → f j (fun ω => L ω + p * L' ω) ⊞₂ G j L' = f j L ⊞₂ G j L'
  w799704 : ∀ j < n, Le (G (j + 1)) (f j)
  w146884 : ∀ j < n, w762319 (q j)
  w958858 : ∀ j < n, ∀ E E', (∀ ω, (p : ZMod (p ^ n)) ^ (j + 1) ∣ E ω - E' ω) → q j E = q j E'
  w936885 : ∀ j < n, ∀ (β : (ZMod (p ^ n))ˣ) E, w369767 E → q j (fun ω => β * E ω) = q j E
  w450654 : ∀ j < n, Le (q j) (q j)
  w213170 : ∀ j < n, Le (q j) fun E => w452652 η l • w851296 W E
  w215372 : ∀ j < n, ∀ E, w369767 E → w225675 (q j E) ≤ 2 * l * √(n + 1)
  w865438 : ∀ j < n, ∀ L L', w369767 (v908891 L L') →
    q j (fun ω => L ω + p * L' ω) ⊞₂ w452652 η l • G j L' = q j L ⊞₂ w452652 η l • G j L'
  w214300 : ∀ j < n, ∀ α ≤ 1, w762319 (w392675 (G j) (G (j + 1)) α) ∧ Le (w392675 (G j) (G (j + 1)) α) (w851296 W) ∧
    Le (G j) (w392675 (G j) (G (j + 1)) α)
  w798648 : ∀ j < n, ∀ α ≤ 1, ∀ α' ≤ 1, ∀ E, w369767 E →
    w530770 (w392675 (G j) (G (j + 1)) α E) (w392675 (G j) (G (j + 1)) α' E) = (j + α * α') * v489123 η
  w776977 : ∀ j < n, ∀ α ≤ 1, ∀ L L', w369767 (v908891 L L') →
    w392675 (G j) (G (j + 1)) α (fun ω => L ω + p * L' ω) ⊞₂ G j L' = w392675 (G j) (G (j + 1)) α L ⊞₂ G j L'
  w997410 : ∀ j < n, ∀ α ≤ 1, ∀ E E', w369767 (v908891 E E') → w523772 (w392675 (G j) (G (j + 1)) α E) ∧ w523772 (q j E) ∧
    w523772 (w392675 (G j) (G (j + 1)) α E ⊞₂ G j E') ∧ w523772 (q j E ⊞₂ w452652 η l • G j E')
  w816474 : ∀ j < n, ∀ x, x = f j ∨ x = G (j + 1) → ∀ E₁ E₂, w369767 (v908891 E₁ E₂) →
    let X := w501155 (w583508.mul l.toNNReal x) (w583508.mul l.toNNReal (G j)) E₁ E₂
    (∀ {Δ : Type} (Z : w131897 → Δ) (y : OnePoint (ZMod p) → W.M.F) (C : Finset (OnePoint (ZMod p))) s,
      Indep (v908891 E₁ E₂) Z → (∀ v ∈ C, v050344 Z (y v)) →
      v812354 p C (fun v => X v ⊞₂ y v) s = v812354 p C X s ⊞₂ v812354 p C y s) ∧
    w521195 (v812354 p (w070878 p) X (6 : ZMod p)) ∧
    v036057 W (v384309 η l) (v812354 p (w070878 p) X (6 : ZMod p)) = w501155 (q j) (w583508.mul (w452652 η l) (G j)) E₁ E₂ (6 : ZMod p)
  w838158 : ∀ j < n, ∀ ρ : ℝ≥0, 1 ≤ ρ → w762319 (v551651 W l.toNNReal (w583508.mul ρ (q j))) ∧ ∀ E, w369767 E →
    dist (v551651 W l.toNNReal (w583508.mul ρ (q j)) E) (l.toNNReal • G (j + 1) E) ^ 2 ≤ l ^ 2 / ρ
  w250142 : ∀ j < n, ∀ c ϱ : ℝ≥0, c ≤ ϱ → ∀ E E' : w131897 → ZMod (p ^ n), w369767 (v908891 E E') →
    w831599 E (c • w851296 W (fun ω => E ω + p * E' ω) ⊞₂ ϱ • G j E') = c • f j E
  w387517 : ∀ j < n, ∀ α : ℝ≥0, α ≤ 1 → ∀ (C : Finset (OnePoint (ZMod p))) E₁ E₂ s, w369767 (v908891 E₁ E₂) →
    2 * Real.exp (v489123 η) ≤ C.card * (α : ℝ) →
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fun v => c • w501155 (w392675 (G j) (G (j + 1)) α) (G j) E₁ E₂ v
    w225675 (v812354 p C x s) ^ 2 = C.card ^ 2 * w225675 (x s) ^ 2 - 2 * C.card * α * lo η l * (v579514 η l - lo η l) +
      (v579514 η l ^ 2 - lo η l ^ 2) ∧
    dist (v812354 p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = v579514 η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • v812354 p C x s)
      (w501155 (w392675 (G j) (G (j + 1)) (α - (C.card : ℝ≥0)⁻¹)) (w392675 (G j) (G (j + 1)) (C.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      η * √(2 * v489123 η) / C.card
  w184381 : ∀ j < n, ∀ (C : Finset (OnePoint (ZMod p))) E₁ E₂ s, w369767 (v908891 E₁ E₂) → 3 ≤ C.card →
    let Φ := w501155 (q j) (w583508.mul (w452652 η l) (G j)) E₁ E₂
    dist (v812354 p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(v489123 η)

open w551233 in
private theorem w057328.w968797 [W.IsDense] {D : v873289 W} {η l : ℝ} (h : w478944 p η l) (T : w057328 D η l) {n j j' : ℕ}
    (hj : j ≤ j') (hn : j' ≤ n) : Le ((T.G j).up n) ((T.G j').up n) := by
  induction j', hj using Nat.le_induction with
  | base => exact w551233.w968797 hn (T.good j).flat
  | succ i hji ih =>
    have w660186 : i ≤ n := i.le_succ.trans hn
    obtain ⟨O, hG', -⟩ := T.step i
    have hle := w551233.w968797 hn
      ((O.w823148 h (T.good i)).mono h (T.good i) hG' le_rfl fun _ _ => zero_le)
    rw [w204390 i.le_succ hn] at hle
    exact Le.trans (w990687 (hji.trans w660186) (T.good j).w228972).eqv (w990687 w660186 (T.good i).w228972)
      (w990687 hn (T.good (i + 1)).w228972).eqv (ih w660186) hle

namespace w551233

variable {j n : ℕ}

private theorem w506577 (x y : w583508 W j) (α : ℝ≥0) : w392675 (x.up n) (y.up n) α = (w392675 x y α).up n := rfl

private theorem w884026 (c : ℝ≥0) (x : w583508 W j) : w583508.mul c (x.up n) = (w583508.mul c x).up n := rfl

variable [W.IsDense] {D : v873289 W} {η l : ℝ} {G : w583508 W j} {O : w787681 D η l G} (h : w478944 p η l) (hG : w767388 D η l j G)
  (hj : j + 1 ≤ n) {G' q x : w583508 W (j + 1)} {E₁ E₂ : w131897 → ZMod (p ^ n)}

include h hG hj

private theorem w227277 {ϱ : ℝ≥0} {γ} (hx : O.Lift ϱ γ x) (hE : w369767 (v908891 E₁ E₂)) :
    x.up n (fun ω => E₁ ω + p * E₂ ω) ⊞₂ ϱ • G.up n E₂ = x.up n E₁ ⊞₂ ϱ • G.up n E₂ := by
  rw [← w204390 j.le_succ hj G]
  exact w365471 (y := w583508.mul ϱ (G.up (j + 1))) hj (fun _ _ => hx.shift h hG le_rfl) hE

private theorem w413414 {ϱ : ℝ≥0} {γ} (hx : O.Lift ϱ γ x) (hE : w369767 (v908891 E₁ E₂)) :
    w523772 (x.up n E₁) ∧ w523772 (x.up n E₁ ⊞₂ ϱ • G.up n E₂) := by
  rw [← w204390 j.le_succ hj G]
  exact hx.w997410 h hG (O.w099306 h hG ϱ) (w289219 hj hj hE)

private theorem w079458 (hG' : O.Lift 1 (w609296 η l) G') {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ x, O.Lift 1 (α • w609296 η l) x ∧ w392675 (G.up n) (G'.up n) α = x.up n := by
  refine ⟨_, w211393 h hG hG' hα, ?_⟩
  rw [← w204390 j.le_succ hj G, w506577]
  rfl

variable (hG' : O.Lift 1 (w609296 η l) G') (hq : O.Lift (w452652 η l) (v034202 η l) q)

section w552853

variable {α α' : ℝ≥0} (hα : α ≤ 1)

private theorem w565393 : w392675 (G.up n) (G'.up n) α =
    w583508.up n (fun E : w131897 → ZMod (p ^ (j + 1)) => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E) := by
  rw [← w204390 (Nat.le_succ j) hj G]
  rfl

include hG' hα

private theorem w214300 : w762319 (w392675 (G.up n) (G'.up n) α) ∧ Le (w392675 (G.up n) (G'.up n) α) (w851296 W) ∧
    Le (G.up n) (w392675 (G.up n) (G'.up n) α) := by
  have L := w211393 h hG hG' hα
  have w763331 := w787681.w099306 h hG O 1
  rw [w565393 h hG hj]
  refine ⟨w990687 hj L.w228972, w009439 hj L.w228972.eqv (by simpa only [one_smul] using L.le), ?_⟩
  rw [← w204390 (Nat.le_succ j) hj G]
  refine w968797 hj ?_
  have := w763331.mono h hG L le_rfl (fun μ _ => by simp)
  simpa only [one_smul] using this

private theorem w798648 (hα' : α' ≤ 1) (hE : w369767 E₁) :
    w530770 (w392675 (G.up n) (G'.up n) α E₁) (w392675 (G.up n) (G'.up n) α' E₁) = (j + α * α') * v489123 η := by
  rw [w565393 h hG hj, w565393 h hG hj]
  exact w366109 h hG hG' hα hα' (w185481 hj hE)

private theorem w776977 (hE : w369767 (v908891 E₁ E₂)) :
    w392675 (G.up n) (G'.up n) α (fun ω => E₁ ω + p * E₂ ω) ⊞₂ G.up n E₂ = w392675 (G.up n) (G'.up n) α E₁ ⊞₂ G.up n E₂ := by
  have L := w211393 h hG hG' hα
  have hx : ∀ L₁ L₂, w369767 (v908891 L₁ L₂) →
      (fun E : w131897 → ZMod (p ^ (j + 1)) => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E) (fun ω => L₁ ω + p * L₂ ω) ⊞₂
        G.up (j + 1) L₂ = (1 - α) • G.up (j + 1) L₁ ⊞₂ α • G' L₁ ⊞₂ G.up (j + 1) L₂ := fun L₁ L₂ hL => by
    simpa only [one_smul] using L.shift h hG (le_refl 1) hL
  rw [w565393 h hG hj, ← w204390 (Nat.le_succ j) hj G]
  exact w365471 hj hx hE

include hq in
private theorem w997410 (hE : w369767 (v908891 E₁ E₂)) : w523772 (w392675 (G.up n) (G'.up n) α E₁) ∧ w523772 (q.up n E₁) ∧
    w523772 (w392675 (G.up n) (G'.up n) α E₁ ⊞₂ G.up n E₂) ∧ w523772 (q.up n E₁ ⊞₂ w452652 η l • G.up n E₂) := by
  have w745764 := w289219 hj hj hE
  have A := (w211393 h hG hG' hα).w997410 h hG (w787681.w099306 h hG O 1) w745764
  have B := hq.w997410 h hG (w787681.w099306 h hG O (w452652 η l)) w745764
  simp only [one_smul] at A
  rw [w565393 h hG hj, ← w204390 (Nat.le_succ j) hj G]
  exact ⟨A.1, B.1, A.2, B.2⟩

private theorem w387517 (C : Finset (OnePoint (ZMod p))) (s) (hE : w369767 (v908891 E₁ E₂))
    (hC : 2 * Real.exp (v489123 η) ≤ C.card * (α : ℝ)) :
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fun v => c • w501155 (w392675 (G.up n) (G'.up n) α) (G.up n) E₁ E₂ v
    w225675 (v812354 p C x s) ^ 2 = C.card ^ 2 * w225675 (x s) ^ 2 - 2 * C.card * α * lo η l * (v579514 η l - lo η l) +
      (v579514 η l ^ 2 - lo η l ^ 2) ∧
    dist (v812354 p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = v579514 η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • v812354 p C x s) (w501155 (w392675 (G.up n) (G'.up n) (α - (C.card : ℝ≥0)⁻¹))
      (w392675 (G.up n) (G'.up n) (C.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤ η * √(2 * v489123 η) / C.card := by
  have w745764 := w289219 hj hj hE
  have key := hG'.w639286 h hG w745764 C hα hC s
  let w950745 : ℝ≥0 → w583508 W (j + 1) := fun β E => (1 - β) • G.up (j + 1) E ⊞₂ β • G' E
  have e1 : ∀ β, w501155 (w392675 (G.up n) (G'.up n) β) (G.up n) E₁ E₂ =
      w501155 (w950745 β) (G.up (j + 1)) (v040221 p (j + 1) ∘ E₁) (v040221 p (j + 1) ∘ E₂) := fun β => by
    rw [w565393 h hG hj, ← w204390 (Nat.le_succ j) hj G]
    exact w628150 hj (w950745 β) (G.up (j + 1)) E₁ E₂
  have e2 : ∀ β γ, w501155 (w392675 (G.up n) (G'.up n) β) (w392675 (G.up n) (G'.up n) γ) E₁ E₂ =
      w501155 (w950745 β) (w950745 γ) (v040221 p (j + 1) ∘ E₁) (v040221 p (j + 1) ∘ E₂) := fun β γ => by
    rw [w565393 h hG hj, w565393 h hG hj]
    exact w628150 hj (w950745 β) (w950745 γ) E₁ E₂
  simp only [e1, e2]
  simpa only using key

end w552853

include hq

include hG' in
private theorem w816474 {x : w583508 W n} (hx : x = (w419586 G).up n ∨ x = G'.up n) (hE : w369767 (v908891 E₁ E₂)) :
    let X := w501155 (w583508.mul l.toNNReal x) (w583508.mul l.toNNReal (G.up n)) E₁ E₂
    (∀ {Δ : Type} (Z : w131897 → Δ) (y : OnePoint (ZMod p) → W.M.F) (C : Finset (OnePoint (ZMod p))) s,
      Indep (v908891 E₁ E₂) Z → (∀ v ∈ C, v050344 Z (y v)) →
      v812354 p C (fun v => X v ⊞₂ y v) s = v812354 p C X s ⊞₂ v812354 p C y s) ∧
    w521195 (v812354 p (w070878 p) X (6 : ZMod p)) ∧ v036057 W (v384309 η l) (v812354 p (w070878 p) X (6 : ZMod p)) =
      w501155 (q.up n) (w583508.mul (w452652 η l) (G.up n)) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨x', hx', rfl⟩ : ∃ x', (x' = w419586 G ∨ x' = G') ∧ x = x'.up n := by
    rcases hx with rfl | rfl
    exacts [⟨_, Or.inl rfl, rfl⟩, ⟨_, Or.inr rfl, rfl⟩]
  obtain ⟨S, hS, hA, hL⟩ := w676691 h hG hG' hx'
  have w745764 := w289219 hj hj hE
  have e : w501155 (w583508.mul l.toNNReal (x'.up n)) (w583508.mul l.toNNReal (G.up n)) E₁ E₂ =
      w501155 (fun E => l.toNNReal • x' E) (fun E => l.toNNReal • G.up (j + 1) E) (v040221 p (j + 1) ∘ E₁)
        (v040221 p (j + 1) ∘ E₂) := by
    rw [← w204390 (Nat.le_succ j) hj G]
    exact w628150 hj (w583508.mul l.toNNReal x') (w583508.mul l.toNNReal (G.up (j + 1))) E₁ E₂
  have e2 : w501155 (q.up n) (w583508.mul (w452652 η l) (G.up n)) E₁ E₂ =
      w501155 q (fun E => w452652 η l • G.up (j + 1) E) (v040221 p (j + 1) ∘ E₁) (v040221 p (j + 1) ∘ E₂) := by
    rw [← w204390 (Nat.le_succ j) hj G]
    exact w628150 hj q (w583508.mul (w452652 η l) (G.up (j + 1))) E₁ E₂
  have w042391 := w726644 h hG hq hS hA hL w745764
  dsimp only
  rw [e, e2]
  refine ⟨fun Z y C s w512847 hy => hL.w487303 h hG w745764 C (w512847.mono ?_ fun _ _ e => e) y hy s, w042391.1, w042391.2⟩
  intro ω ω' e
  simp only [v908891, Prod.mk.injEq, Function.comp] at e ⊢
  exact ⟨by rw [e.1], by rw [e.2]⟩

private theorem w838158 {ρ : ℝ≥0} (hρ : 1 ≤ ρ) (w305471 : ∀ L, w369767 L →
      dist (v551651 W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ) :
    w762319 (v551651 W l.toNNReal (w583508.mul ρ (q.up n))) ∧ ∀ E, w369767 E →
      dist (v551651 W l.toNNReal (w583508.mul ρ (q.up n)) E) (l.toNNReal • G'.up n E) ^ 2 ≤ l ^ 2 / ρ := by
  have M := O.w439396 h hG hq hρ
  have hy : Eqv (w583508.mul ρ (q.up n)) := (w990687 hj (hq.smul h hG ρ).w228972).eqv
  have e : ∀ E, w369767 E → v551651 W l.toNNReal (w583508.mul ρ (q.up n)) E =
      v551651 W l.toNNReal (fun E => ρ • q E) (v040221 p (j + 1) ∘ E) := fun E hE =>
    w126271 hj (hq.smul h hG ρ).w228972.eqv _ hE
  refine ⟨⟨w325495 hy _, fun E hE => ?_⟩, fun E hE => ?_⟩
  · rw [e E hE]
    exact M.w228972.w252960 _ (w185481 hj hE)
  · rw [e E hE]
    exact w305471 _ (w185481 hj hE)

private theorem w184381 (C : Finset (OnePoint (ZMod p))) (s) (hE : w369767 (v908891 E₁ E₂)) (hC : 3 ≤ C.card) :
    let Φ := w501155 (q.up n) (w583508.mul (w452652 η l) (G.up n)) E₁ E₂
    dist (v812354 p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(v489123 η) := by
  have w745764 := w289219 hj hj hE
  have e2 : w501155 (q.up n) (w583508.mul (w452652 η l) (G.up n)) E₁ E₂ =
      w501155 q (fun E => w452652 η l • G.up (j + 1) E) (v040221 p (j + 1) ∘ E₁) (v040221 p (j + 1) ∘ E₂) := by
    rw [← w204390 (Nat.le_succ j) hj G]
    exact w628150 hj q (w583508.mul (w452652 η l) (G.up (j + 1))) E₁ E₂
  have key := hq.w907966 h hG w745764 C hC s
  intro Φ
  rw [show Φ = _ from e2]
  exact key

end w551233

end w357961.w534253.w357961.w080701
