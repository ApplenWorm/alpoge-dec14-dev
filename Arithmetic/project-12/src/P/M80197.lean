module

public import P.M47297

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w551233
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {i j n : ℕ}

def w837005 (h : j ≤ n) : ZMod (p ^ n) →+ ZMod (p ^ j) := AddMonoidHom.mk' (v040221 p j) (w315292 h)
theorem w781650 (h : j ≤ n) : Function.Surjective (w837005 (p := p) h) := fun y =>
  (ZMod.castHom_surjective (pow_dvd_pow p h) y).imp fun x hx => (w659106 h x).trans hx
theorem w113467 (h : j ≤ n) (x : ZMod (p ^ n)) : w837005 h x = 0 ↔ (p : ZMod (p ^ n)) ^ j ∣ x := by
  rw [← map_zero (w837005 h), ← sub_zero x, ← w511416 h, sub_zero]
  rfl
theorem w084293 (h : j ≤ n) (m : ℕ) : v040221 p j (m : ZMod (p ^ n)) = m := by rw [w659106 h, map_natCast]

variable {E E' : w131897 → ZMod (p ^ n)}
theorem w185481 (h : j ≤ n) (hE : w369767 E) : w369767 (v040221 p j ∘ E) := hE.comp (w884073 h)
theorem w289219 (h : i ≤ n) (h' : j ≤ n) (hE : w369767 (v908891 E E')) : w369767 (v908891 (v040221 p i ∘ E) (v040221 p j ∘ E')) :=
  w250976.2 ⟨w185481 h hE.v206528, w185481 h' hE.snd,
    hE.v255836.mono (fun _ _ => congrArg _) fun _ _ => congrArg _⟩
theorem w002336 (h : j ≤ n) (E E' : w131897 → ZMod (p ^ n)) :
    (v040221 p j ∘ fun ω => E ω + E' ω) = fun ω => (v040221 p j ∘ E) ω + (v040221 p j ∘ E') ω := funext fun _ => w315292 h _ _
theorem w880146 (h : j ≤ n) (E E' : w131897 → ZMod (p ^ n)) :
    (v040221 p j ∘ fun ω => E ω + (p : ZMod (p ^ n)) * E' ω) =
      fun ω => (v040221 p j ∘ E) ω + (p : ZMod (p ^ j)) * (v040221 p j ∘ E') ω :=
  funext fun _ => by simp only [Function.comp_apply, w315292 h, w574632 h, w084293 h]

variable {x y : w583508 W j}
theorem w204390 (h : i ≤ j) (h' : j ≤ n) (x : w583508 W i) : (x.up j).up n = x.up n :=
  funext fun _ => congrArg x (funext fun _ => w619936 h h' _)
theorem w879770 (h : j ≤ n) (x : w583508 W j) (e : ∀ ω, (p : ZMod (p ^ n)) ^ j ∣ E ω - E' ω) : x.up n E = x.up n E' :=
  congrArg x (funext fun ω => (w511416 h _ _).2 (e ω))
theorem w990687 (h : j ≤ n) (hx : w762319 x) : w762319 (x.up n) :=
  ⟨hx.eqv.comp (w884073 h), fun _ hE => hx.w252960 _ (w185481 h hE)⟩
theorem w968797 (h : j ≤ n) (le : Le x y) : Le (x.up n) (y.up n) := fun E E' hE => by
  rw [w583508.up, w002336 h]
  exact le _ _ (w289219 h h hE)
theorem w258177 (h : j ≤ n) (hx : ∀ (β : (ZMod (p ^ j))ˣ) E, w369767 E → x (fun ω => β * E ω) = x E)
    (β : (ZMod (p ^ n))ˣ) (hE : w369767 E) : x.up n (fun ω => β * E ω) = x.up n E := by
  obtain ⟨β', hβ⟩ := w385424 h β.isUnit
  simpa only [w583508.up, Function.comp_def, w574632 h, hβ] using hx β' _ (w185481 h hE)
theorem w365471 (h : j ≤ n)
    (hx : ∀ L L', w369767 (v908891 L L') → x (fun ω => L ω + p * L' ω) ⊞₂ y L' = x L ⊞₂ y L') (hE : w369767 (v908891 E E')) :
    x.up n (fun ω => E ω + p * E' ω) ⊞₂ y.up n E' = x.up n E ⊞₂ y.up n E' := by
  rw [w583508.up, w880146 h]
  exact hx _ _ (w289219 h h hE)
theorem w628150 (h : j ≤ n) (x y : w583508 W j) (E₁ E₂ : w131897 → ZMod (p ^ n)) :
    w501155 (x.up n) (y.up n) E₁ E₂ = w501155 x y (v040221 p j ∘ E₁) (v040221 p j ∘ E₂) := funext fun s => by
  induction s using OnePoint.rec with
  | infty => rfl
  | coe s =>
    refine congrArg (x · ⊞₂ _) (funext fun ω => ?_)
    simp only [w339665, Function.comp_apply, w315292 h, w574632 h, w084293 h]

variable [W.IsDense]
theorem w113541 (h : j ≤ n) (hx : Eqv x) {ϱ : ℝ≥0} (le : Le x fun E => ϱ • w851296 W E) :
    Le (x.up n) fun E => ϱ • w851296 W E := fun E E' hE => by
  rw [w583508.up, w002336 h]
  exact w548543 hx le (w185481 h hE.v206528) (hE.v255836.mono (fun _ _ => congrArg _) fun _ _ e => e) (v040221 p j)
theorem w009439 (h : j ≤ n) (hx : Eqv x) (le : Le x (w851296 W)) : Le (x.up n) (w851296 W) := by
  simpa only [one_smul] using w113541 h hx (ϱ := 1) (by simpa only [one_smul] using le)
theorem w126271 (h : j ≤ n) (hy : Eqv y) (c : ℝ≥0) (hE : w369767 E) :
    v551651 W c (y.up n) E = v551651 W c y (v040221 p j ∘ E) :=
  w950940 (w781650 h) hy c hE
theorem w601359 {D : v873289 W} {η l : ℝ} (h : w478944 p η l) {G : w583508 W j} (hG : w767388 D η l j G) (hn : j + 1 ≤ n)
    {c ϱ : ℝ≥0} (w041845 : c ≤ ϱ) (hE : w369767 (v908891 E E')) :
    w831599 E (c • w851296 W (fun ω => E ω + p * E' ω) ⊞₂ ϱ • G.up n E') = c • (w419586 G).up n E := by
  have hj := j.le_succ.trans hn
  have u := w289219 hn hj hE
  have maps : ∀ x, w837005 hj x = 0 → w837005 hn (AddMonoidHom.mulLeft (p : ZMod (p ^ n)) x) = 0 := fun x hx => by
    rw [w113467] at hx ⊢
    rw [pow_succ']
    exact mul_dvd_mul_left _ hx
  have w069986 : ∀ y, w837005 hn y = 0 → ∃ x, w837005 hj x = 0 ∧ AddMonoidHom.mulLeft (p : ZMod (p ^ n)) x = y :=
    fun y hy => by
      obtain ⟨t, rfl⟩ := (w113467 hn y).1 hy
      exact ⟨p ^ j * t, (w113467 hj _).2 (dvd_mul_right _ _), by rw [pow_succ', mul_assoc]; rfl⟩
  have fix : v050344 (w837005 hj ∘ E') (ϱ • G.up n E') := (w140289 _).1.smul ϱ _ (hG.w228972.eqv.v062926 u.snd)
  have low : (fun ω => w837005 hn (E ω + AddMonoidHom.mulLeft (p : ZMod (p ^ n)) (E' ω))) =
      fun ω => (v040221 p (j + 1) ∘ E) ω + up p j ((v040221 p j ∘ E') ω) := funext fun ω => by
    rw [Function.comp_apply, Function.comp_apply, ← w619936 j.le_succ hn, w364590]
    exact congrFun (w880146 hn E E') ω
  have drop := w650586 (w781650 hn) (w781650 hj) maps w069986 hE c fix
  rw [low] at drop
  exact drop.trans (hG.w092074 h w041845 u)

end w357961.w080701.w551233
