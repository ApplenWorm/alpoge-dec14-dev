module

public import P.M71507
import P.M80197
import P.M49388

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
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
  | succ i hi ih =>
    obtain ⟨O, hG', -⟩ := T.step i
    have hi' := i.le_succ.trans hn
    have step := w551233.w968797 hn ((O.w823148 h (T.good i)).mono h (T.good i) hG' le_rfl fun _ _ => zero_le)
    rw [w204390 i.le_succ hn] at step
    exact Le.trans (w990687 (hi.trans hi') (T.good j).w228972).eqv (w990687 hi' (T.good i).w228972)
      (w990687 hn (T.good (i + 1)).w228972).eqv (ih hi') step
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
    ∃ x, O.Lift 1 (α • w609296 η l) x ∧ w392675 (G.up n) (G'.up n) α = x.up n :=
  ⟨_, w211393 h hG hG' hα, by rw [← w204390 j.le_succ hj G, w506577]; rfl⟩

variable (hG' : O.Lift 1 (w609296 η l) G') (hq : O.Lift (w452652 η l) (v034202 η l) q)
section w552853
variable {α α' : ℝ≥0} (hα : α ≤ 1)
include hG' hα
private theorem w214300 : w762319 (w392675 (G.up n) (G'.up n) α) ∧ Le (w392675 (G.up n) (G'.up n) α) (w851296 W) ∧
    Le (G.up n) (w392675 (G.up n) (G'.up n) α) := by
  obtain ⟨x, hx, e⟩ := w079458 h hG hj hG' hα
  rw [e, ← w204390 j.le_succ hj G]
  exact ⟨w990687 hj hx.w228972, w009439 hj hx.w228972.eqv (by simpa only [one_smul] using hx.le),
    w968797 hj ((O.w823148 h hG).mono h hG hx le_rfl fun _ _ => zero_le)⟩
private theorem w798648 (hα' : α' ≤ 1) (hE : w369767 E₁) :
    w530770 (w392675 (G.up n) (G'.up n) α E₁) (w392675 (G.up n) (G'.up n) α' E₁) = (j + α * α') * v489123 η := by
  rw [← w204390 j.le_succ hj G]
  exact w366109 h hG hG' hα hα' (w185481 hj hE)
private theorem w776977 (hE : w369767 (v908891 E₁ E₂)) :
    w392675 (G.up n) (G'.up n) α (fun ω => E₁ ω + p * E₂ ω) ⊞₂ G.up n E₂ = w392675 (G.up n) (G'.up n) α E₁ ⊞₂ G.up n E₂ := by
  obtain ⟨x, hx, e⟩ := w079458 h hG hj hG' hα
  simpa only [one_smul, e] using w227277 h hG hj hx hE
include hq in
private theorem w997410 (hE : w369767 (v908891 E₁ E₂)) : w523772 (w392675 (G.up n) (G'.up n) α E₁) ∧ w523772 (q.up n E₁) ∧
    w523772 (w392675 (G.up n) (G'.up n) α E₁ ⊞₂ G.up n E₂) ∧ w523772 (q.up n E₁ ⊞₂ w452652 η l • G.up n E₂) := by
  obtain ⟨x, hx, e⟩ := w079458 h hG hj hG' hα
  have sub := w413414 h hG hj hx hE
  rw [one_smul, ← e] at sub
  exact ⟨sub.1, (w413414 h hG hj hq hE).1, sub.2, (w413414 h hG hj hq hE).2⟩
private theorem w387517 (C : Finset (OnePoint (ZMod p))) (s) (hE : w369767 (v908891 E₁ E₂))
    (hC : 2 * Real.exp (v489123 η) ≤ C.card * (α : ℝ)) :
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fun v => c • w501155 (w392675 (G.up n) (G'.up n) α) (G.up n) E₁ E₂ v
    w225675 (v812354 p C x s) ^ 2 = C.card ^ 2 * w225675 (x s) ^ 2 - 2 * C.card * α * lo η l * (v579514 η l - lo η l) +
      (v579514 η l ^ 2 - lo η l ^ 2) ∧
    dist (v812354 p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = v579514 η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • v812354 p C x s) (w501155 (w392675 (G.up n) (G'.up n) (α - (C.card : ℝ≥0)⁻¹))
      (w392675 (G.up n) (G'.up n) (C.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤ η * √(2 * v489123 η) / C.card := by
  rw [← w204390 j.le_succ hj G, w506577, w506577, w506577, w628150 hj, w628150 hj]
  exact hG'.w639286 h hG (w289219 hj hj hE) C hα hC s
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
  obtain ⟨x', rfl, hx'⟩ : ∃ x' : w583508 W (j + 1), x = x'.up n ∧ (x' = w419586 G ∨ x' = G') :=
    hx.elim (⟨_, ·, .inl rfl⟩) (⟨_, ·, .inr rfl⟩)
  obtain ⟨S, hS, hA, lift⟩ := w676691 h hG hG' hx'
  have u := w289219 hj hj hE
  have low : w704569 (v908891 (v040221 p (j + 1) ∘ E₁) (v040221 p (j + 1) ∘ E₂)) (v908891 E₁ E₂) := fun _ _ e =>
    congrArg (fun a : ZMod (p ^ n) × ZMod (p ^ n) => (v040221 p (j + 1) a.1, v040221 p (j + 1) a.2)) e
  rw [← w204390 j.le_succ hj G, w884026 _ x', w884026 l.toNNReal (G.up _), w884026 (w452652 η l), w628150 hj, w628150 hj]
  exact ⟨fun Z y C s w512847 hy => lift.w487303 h hG u C (w512847.mono low fun _ _ e => e) y hy s, w726644 h hG hq hS hA lift u⟩
private theorem w838158 {ρ : ℝ≥0} (hρ : 1 ≤ ρ) (w305471 : ∀ L, w369767 L →
      dist (v551651 W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ) :
    w762319 (v551651 W l.toNNReal (w583508.mul ρ (q.up n))) ∧ ∀ E, w369767 E →
      dist (v551651 W l.toNNReal (w583508.mul ρ (q.up n)) E) (l.toNNReal • G'.up n E) ^ 2 ≤ l ^ 2 / ρ := by
  have eqv : Eqv (w583508.mul ρ q) := hq.w228972.eqv.smul ρ
  rw [w884026]
  refine ⟨⟨w325495 (eqv.comp (w884073 hj)) _, fun E hE => ?_⟩, fun E hE => ?_⟩ <;> rw [w126271 hj eqv _ hE]
  exacts [(O.w439396 h hG hq hρ).w228972.w252960 _ (w185481 hj hE), w305471 _ (w185481 hj hE)]
private theorem w184381 (C : Finset (OnePoint (ZMod p))) (s) (hE : w369767 (v908891 E₁ E₂)) (hC : 3 ≤ C.card) :
    let Φ := w501155 (q.up n) (w583508.mul (w452652 η l) (G.up n)) E₁ E₂
    dist (v812354 p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(v489123 η) := by
  rw [← w204390 j.le_succ hj G, w884026, w628150 hj]
  exact hq.w907966 h hG (w289219 hj hj hE) C hC s
end w551233

end w357961.w080701
