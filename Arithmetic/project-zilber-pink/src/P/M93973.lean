module

public import P.M70822
public import P.M94315

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal
noncomputable section
namespace w357961.w534253.w357961.w080701
open _root_.w357961 _root_.w357961.w080701
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W} {η l : ℝ}

def w425501 (D : v873289 W) (η l : ℝ) {j : ℕ} (G : w583508 W j) (G' q : w583508 W (j + 1)) : Prop :=
  ∃ O : w787681 D η l G, O.Lift 1 (w609296 η l) G' ∧ O.Lift (w452652 η l) (v034202 η l) q ∧
    ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ L, w369767 L →
    dist (v551651 W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ

variable [W.IsDense]
theorem w056366 (h : w478944 p η l) {j : ℕ} {G : w583508 W j} (hG : w767388 D η l j G) :
    ∃ G' q, w767388 D η l (j + 1) G' ∧ w425501 D η l G G' q := by
  obtain ⟨O⟩ := w783147 h hG
  have hx : O.Lift l.toNNReal (Set.univ.indicator fun _ => l.toNNReal)
      (fun E => l.toNNReal • w419586 G E) := by
    simpa [Set.indicator_univ, Pi.smul_def] using (O.v752160 h hG).smul h hG l.toNNReal
  obtain ⟨q, hq, -⟩ := O.w282144 h hG MeasurableSet.univ (Set.subset_univ _) hx
  have ⟨G', hG', hd⟩ := O.w125113 h hG hq
  exact ⟨_, q, hG'.v392561 h hG, O, hG', hq, hd⟩
structure w057328 (D : v873289 W) (η l : ℝ) where
  G : ∀ j, w583508 W j
  q : ∀ j, w583508 W (j + 1)
  zero : G 0 = fun _ => 0
  good : ∀ j, w767388 D η l j (G j)
  step : ∀ j, w425501 D η l (G j) (G (j + 1)) (q j)

theorem w481693 (h : w478944 p η l) : Nonempty (w057328 D η l) := by
  choose w733626 q hg hs using fun j G (hG : w767388 D η l j G) => w056366 h hG
  let T : ∀ j, {G : w583508 W j // w767388 D η l j G} := fun j =>
    Nat.rec ⟨_, w081718 h⟩ (fun j G => ⟨_, hg j _ G.2⟩) j
  exact ⟨⟨fun j => (T j).1, fun j => q j _ (T j).2, rfl, fun j => (T j).2, fun j => hs j _ (T j).2⟩⟩
end w357961.w534253.w357961.w080701
