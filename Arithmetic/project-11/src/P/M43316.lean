import P.M74285

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w357961.w080701.w849039 w903466

namespace w227708

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {j : ℕ}

omit [W.IsDense] in
theorem w724594 {y : w583508 W (j + 1)} {y' : w583508 W j} (hy : Eqv y) (hy' : Eqv y')
    {E E₂ : w131897 → ZMod (p ^ (j + 1))} (hE : w369767 (v908891 E E₂)) (v : Fin 3) :
    v050344 (v908891 E E₂) (y (v642264 E E₂ ((w074350 v : ℤ) - 6)) ⊞₂ y'.up (j + 1) E₂) :=
  w005887 ((hy.v062926 (w250976.1 (w926828 hE _)).1).mono (w373903 (w063112.w918754 _ _) (w063112.w240671 _ _) _))
    (((hy'.comp (w884073 (Nat.le_succ j))).v062926 (w250976.1 hE).2.1).mono
      (w063112.w240671 _ _))

theorem w071579 (hp : 7 ≤ p) (θ : ℝ≥0) {y : w583508 W (j + 1)} {y' : w583508 W j} (hy : Eqv y) (hy' : Eqv y')
    {E E₂ : w131897 → ZMod (p ^ (j + 1))} (hE : w369767 (v908891 E E₂)) (g : w328301) :
    g • w480704 θ y y' E E₂ = w480704 θ y y' (w205776 g E) (w205776 g E₂) := by
  unfold w480704
  rw [w619275 hp hE.1 (w724594 hy hy' hE) θ g]
  congr 1
  funext v
  rw [w497732, hy g _ (w250976.1 (w926828 hE _)).1, w705439,
    (hy'.comp (w884073 (Nat.le_succ j))) g _ (w250976.1 hE).2.1]

end w227708

open w227708 in
theorem w277482 : w227708 := by
  intro p _ _ W _ j θ y y' hp hy hy'
  obtain ⟨A, hA, -⟩ := w264918 (ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1)))
    (Z := fun _ : w131897 => (0 : ZMod 1)) ⟨∅, fun _ _ _ => rfl⟩
  set A₁ : w131897 → ZMod (p ^ (j + 1)) := fun ω => (A ω).1
  set A₂ : w131897 → ZMod (p ^ (j + 1)) := fun ω => (A ω).2
  replace hA : w369767 (v908891 A₁ A₂) := hA
  have u₁ := (w250976.1 hA).1
  obtain ⟨eqv, -⟩ := w621449 u₁ (w348128 A₁ (w480704 θ y y' A₁ A₂))
  refine ⟨_, eqv, fun E E₂ hE => ?_⟩
  obtain ⟨g, hg⟩ := conj' hA.1 hE.1 fun c => (hA.2 c).trans (hE.2 c).symm
  have g₁ : w205776 g A₁ = E := congrArg (fun Z ω => (Z ω).1) hg
  have g₂ : w205776 g A₂ = E₂ := congrArg (fun Z ω => (Z ω).2) hg
  rw [← g₁, w470654 (w348128 _ _), w622988, w071579 hp θ hy hy' hA, g₂]

end w439130.E.w999802
