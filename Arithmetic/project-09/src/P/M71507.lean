module

public import P.M76836
public import P.M52542

@[expose] public section

open scoped NNReal
noncomputable section
namespace w357961.w080701
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W} {η l : ℝ}

def w425501 (D : v873289 W) (η l : ℝ) {j : ℕ} (G : w583508 W j) (G' q : w583508 W (j + 1)) : Prop :=
  ∃ O : w787681 D η l G, O.Lift 1 (w609296 η l) G' ∧ O.Lift (w452652 η l) (v034202 η l) q ∧ ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ L, w369767 L →
    dist (v551651 W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ

variable [W.IsDense]
theorem w056366 (h : w478944 p η l) {j : ℕ} {G : w583508 W j} (hG : w767388 D η l j G) :
    ∃ G' q, w767388 D η l (j + 1) G' ∧ w425501 D η l G G' q := by
  obtain ⟨O⟩ := w783147 h hG
  have hf : O.Lift l.toNNReal (Set.univ.indicator fun _ => l.toNNReal) fun E => l.toNNReal • w419586 G E := by
    have := (O.v752160 h hG).smul h hG l.toNNReal
    convert this using 1
    · simp
    · funext μ; simp
  obtain ⟨q, hq, -⟩ := O.w282144 h hG MeasurableSet.univ (Set.subset_univ _) hf
  obtain ⟨G', hG', hρ⟩ := O.w125113 h hG hq
  exact ⟨G', q, hG'.v392561 h hG, O, hG', hq, hρ⟩

structure w057328 (D : v873289 W) (η l : ℝ) where
  G : ∀ j, w583508 W j
  q : ∀ j, w583508 W (j + 1)
  zero : G 0 = fun _ => 0
  good : ∀ j, w767388 D η l j (G j)
  step : ∀ j, w425501 D η l (G j) (G (j + 1)) (q j)

theorem w481693 (h : w478944 p η l) : Nonempty (w057328 D η l) := by
  choose w733626 q hg hs using fun (j : ℕ) (G : {G : w583508 W j // w767388 D η l j G}) => w056366 h G.2
  let S : ∀ j, {G : w583508 W j // w767388 D η l j G} := fun j =>
    Nat.rec ⟨fun _ => 0, w081718 h⟩ (fun j G => ⟨w733626 j G, hg j G⟩) j
  exact ⟨⟨fun j => (S j).1, fun j => q j (S j), rfl, fun j => (S j).2, fun j => hs j (S j)⟩⟩

end w357961.w080701
