module

public import P.M35312

namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w659106 w511416 w548543)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w534253.w357961.w080701.w551233
open _root_.w357961 _root_.w357961.w080701

open w903466 v767560

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {i j n : ℕ}

def w837005 (h : j ≤ n) : ZMod (p ^ n) →+ ZMod (p ^ j) := AddMonoidHom.mk' (v040221 p j) (w315292 h)

theorem w781650 (h : j ≤ n) : Function.Surjective (w837005 (p := p) h) := fun y =>
  (ZMod.ringHom_surjective (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j))) y).imp
    fun x hx => (w659106 h x).trans hx

theorem w113467 (h : j ≤ n) (x : ZMod (p ^ n)) :
    w837005 h x = 0 ↔ (p : ZMod (p ^ n)) ^ j ∣ x := by
  rw [← map_zero (w837005 (p := p) h)]; exact (w511416 h x 0).trans (by rw [sub_zero])

theorem w084293 (h : j ≤ n) (m : ℕ) : v040221 p j (m : ZMod (p ^ n)) = m := by
  rw [w659106 h, map_natCast]

variable {E E' : w131897 → ZMod (p ^ n)}

theorem w185481 (h : j ≤ n) (hE : w369767 E) : w369767 (v040221 p j ∘ E) := hE.comp (w884073 h)

theorem w289219 (h : i ≤ n) (h' : j ≤ n) (hE : w369767 (v908891 E E')) :
    w369767 (v908891 (v040221 p i ∘ E) (v040221 p j ∘ E')) := by
  obtain ⟨h1, h2, h3⟩ := w250976.1 hE
  exact w250976.2 ⟨h1.comp (w884073 h), h2.comp (w884073 h'),
    h3.mono (fun _ _ e => congrArg (v040221 p i) e) fun _ _ e => congrArg (v040221 p j) e⟩

theorem w002336 (h : j ≤ n) (E E' : w131897 → ZMod (p ^ n)) :
    (v040221 p j ∘ fun ω => E ω + E' ω) = fun ω => (v040221 p j ∘ E) ω + (v040221 p j ∘ E') ω :=
  funext fun _ => w315292 h _ _

theorem w880146 (h : j ≤ n) (E E' : w131897 → ZMod (p ^ n)) :
    (v040221 p j ∘ fun ω => E ω + (p : ZMod (p ^ n)) * E' ω) =
      fun ω => (v040221 p j ∘ E) ω + (p : ZMod (p ^ j)) * (v040221 p j ∘ E') ω := by
  funext ω; simp [w315292 h, w574632 h, w084293 h]

variable {x y : w583508 W j}

theorem w204390 (h : i ≤ j) (h' : j ≤ n) (x : w583508 W i) : (x.up j).up n = x.up n :=
  funext fun _ => congrArg x (funext fun _ => w619936 h h' _)

theorem w879770 (h : j ≤ n) (x : w583508 W j) (e : ∀ ω, (p : ZMod (p ^ n)) ^ j ∣ E ω - E' ω) :
    x.up n E = x.up n E' :=
  congrArg x (funext fun ω => (w511416 h _ _).2 (e ω))

theorem w990687 (h : j ≤ n) (hx : w762319 x) : w762319 (x.up n) :=
  ⟨hx.eqv.comp (w884073 h), fun _ hE => hx.w252960 _ (w185481 h hE)⟩

theorem w968797 (h : j ≤ n) (le : Le x y) : Le (x.up n) (y.up n) := fun E E' hE => by
  simp only [w583508.up]; rw [w002336 h]; exact le _ _ (w289219 h h hE)

theorem w258177 (h : j ≤ n) (hx : ∀ (β : (ZMod (p ^ j))ˣ) E, w369767 E → x (fun ω => β * E ω) = x E)
    (β : (ZMod (p ^ n))ˣ) (hE : w369767 E) : x.up n (fun ω => β * E ω) = x.up n E := by
  obtain ⟨u, hu⟩ := w385424 h β.isUnit
  simp only [w583508.up]; rw [← hx u _ (w185481 h hE)]
  exact congrArg x (funext fun _ => by simp [w574632 h, hu])

theorem w365471 (h : j ≤ n)
    (hx : ∀ L L', w369767 (v908891 L L') → x (fun ω => L ω + p * L' ω) ⊞₂ y L' = x L ⊞₂ y L')
    (hE : w369767 (v908891 E E')) :
    x.up n (fun ω => E ω + p * E' ω) ⊞₂ y.up n E' = x.up n E ⊞₂ y.up n E' := by
  simp only [w583508.up]; rw [w880146 h]; exact hx _ _ (w289219 h h hE)

theorem w628150 (h : j ≤ n) (x y : w583508 W j) (E₁ E₂ : w131897 → ZMod (p ^ n)) :
    w501155 (x.up n) (y.up n) E₁ E₂ = w501155 x y (v040221 p j ∘ E₁) (v040221 p j ∘ E₂) := by
  funext s
  cases s <;> simp only [w501155, w339665, w734374, w583508.up]
  congr 2; funext ω; simp only [Function.comp_apply, w315292 h, w574632 h, w084293 h]

variable [W.IsDense]

theorem w113541 (h : j ≤ n) (hx : Eqv x) {ϱ : ℝ≥0} (le : Le x fun E => ϱ • w851296 W E) :
    Le (x.up n) fun E => ϱ • w851296 W E := fun E E' hE => by
  obtain ⟨h1, -, h3⟩ := w250976.1 hE
  simp only [w583508.up]; rw [w002336 h]
  exact w548543 hx le (h1.comp (w884073 h))
    (h3.mono (fun _ _ e => congrArg (v040221 p j) e) fun _ _ e => e) (v040221 p j)

theorem w009439 (h : j ≤ n) (hx : Eqv x) (le : Le x (w851296 W)) : Le (x.up n) (w851296 W) := by
  simpa using w113541 h hx (ϱ := 1) (by simpa using le)

theorem w126271 (h : j ≤ n) (hy : Eqv y) (c : ℝ≥0) (hE : w369767 E) :
    v551651 W c (y.up n) E = v551651 W c y (v040221 p j ∘ E) :=
  w950940 (φ := w837005 h) (w781650 h) hy c hE

theorem w601359 {D : v873289 W} {η l : ℝ} (h : w478944 p η l) {G : w583508 W j}
    (hG : w767388 D η l j G) (hn : j + 1 ≤ n) {c ϱ : ℝ≥0} (w041845 : c ≤ ϱ) (hE : w369767 (v908891 E E')) :
    w831599 E (c • w851296 W (fun ω => E ω + p * E' ω) ⊞₂ ϱ • G.up n E') = c • (w419586 G).up n E := by
  have hj := Nat.le_of_succ_le hn
  refine (w650586 (φ := w837005 hn) (w781650 hn) (χ := w837005 hj)
    (w781650 hj) (μ := AddMonoidHom.mulLeft (p : ZMod (p ^ n)))
    (fun x hx => (w113467 hn _).2 ?_) (fun y hy => ?_) hE c
    ((hG.w228972.eqv.smul ϱ).v062926 (w185481 hj hE.snd))).trans ?_
  · rw [pow_succ']; exact mul_dvd_mul_left _ ((w113467 hj x).1 hx)
  · obtain ⟨k, hk⟩ := (w113467 hn y).1 hy
    exact ⟨_ * k, (w113467 hj _).2 (dvd_mul_right _ _), by simp [hk, pow_succ', mul_assoc]⟩
  · convert hG.w092074 h w041845 (w289219 hn hj hE) using 5
    · rfl
    · funext ω
      show v040221 p (j + 1) (E ω + (p : ZMod (p ^ n)) * E' ω) = _
      rw [Function.comp_apply, Function.comp_apply, ← w619936 (Nat.le_succ j) hn (E' ω), w364590,
        w315292 hn, w574632 hn, w084293 hn]
    · rfl

end w357961.w534253.w357961.w080701.w551233
