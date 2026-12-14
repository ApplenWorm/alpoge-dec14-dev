module

public import P.M45358
import P.M47456

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ} {D : v873289 W} {η l : ℝ} {G : w583508 W j}

namespace w787681
variable [W.IsDense] {O : w787681 D η l G} (h : w478944 p η l) (hG : w767388 D η l j G)
variable {ϱ w457498 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : w583508 W (j + 1)}
include h hG
theorem Lift.w246715 (hq : O.Lift ϱ γ q) (g : w234091 p j) (s) :
    w160238 G g (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (ϱ : ℝ))
      (w501155 q (fun E => ϱ • G.up (j + 1) E) (w864189 (v099498 g 0)) (w864189 (v099498 g 1)) s) ∧
    O.w779923 (w501155 q (fun E => ϱ • G.up (j + 1) E) (w864189 (v099498 g 0)) (w864189 (v099498 g 1)) s) =
      O.Z.F γ (w990774 p (w135277 (v099498 g 0)) (w135277 (v099498 g 1)) s) ⊞₂ ϱ • (O.G' (v099498 g 0) ⊞₂ O.G' (v099498 g 1)) := by
  obtain ⟨mem, w779923⟩ := w159237.w838495 h hG hq g s
  exact ⟨mem, w779923⟩
theorem Lift.w687943 (hq : O.Lift ϱ γ q) (g : w234091 p j) (C : Finset (OnePoint (ZMod p))) (s) :
    O.w779923 (v812354 p C (w501155 q (fun E => ϱ • G.up (j + 1) E) (w864189 (v099498 g 0)) (w864189 (v099498 g 1))) s) =
      ((C.card : ℝ≥0) * ϱ) • (O.G' (v099498 g 0) ⊞₂ O.G' (v099498 g 1)) ⊞₂
        v812354 p C (fun v => O.Z.F γ (w990774 p (w135277 (v099498 g 0)) (w135277 (v099498 g 1)) v)) s :=
  (w159237.w957228 h hG hq g C s).2.trans (w661912 _ _)
variable {E₁ E₂ : w131897 → ZMod (p ^ (j + 1))} (hE : w369767 (v908891 E₁ E₂)) (C : Finset (OnePoint (ZMod p)))
include hE
theorem Lift.w487303 (hq : O.Lift ϱ γ q) {Δ : Type} {Z : w131897 → Δ} (w512847 : Indep (v908891 E₁ E₂) Z)
    (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ C, v050344 Z (y v)) (s) :
    v812354 p C (fun v => w501155 q (fun E => ϱ • G.up (j + 1) E) E₁ E₂ v ⊞₂ y v) s =
      v812354 p C (w501155 q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s ⊞₂ v812354 p C y s := by
  obtain ⟨σ, e₁, e₂, I, hI, off⟩ := w159237.w447907 hE w512847
  have move := w159237.w719615 hq.w228972.eqv (w159237.w099306 O h hG ϱ).w228972.eqv hE σ
  refine MulAction.injective σ ?_
  simp only [w497732, w862898, move, e₁, e₂]
  exact w159237.split h hG hq C (fun v w573381 => ⟨I, ((hy v w573381).smul σ).w658189 hI, off⟩) s
theorem Lift.w617778 (hq : O.Lift ϱ γ q) (h3 : 3 ≤ C.card) {s} (hs : s ∉ C) :
    w623087 (w075987 W (j + 1) ![E₁, E₂]) (v812354 p C (w501155 q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s)
      (((C.card : ℝ≥0) * ϱ) • w685730 D η l j E₁ E₂ ⊞₂ w551518 D η l j γ C E₁ E₂ s) ∧
    ∀ t : ℝ≥0, w521195 (v812354 p C (w501155 q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s ⊞₂ t • w075987 W (j + 1) ![E₁, E₂]) := by
  obtain ⟨σ, e₁, e₂⟩ := w159237.w855205 hE
  have hy := w159237.w099306 O h hG ϱ
  refine (w497352 h hq.w740982 hq.w228972.eqv hy.w228972.eqv hq.w305471 hy.w305471 hE C s).2 (le_of_eq ?_) h3 hs
  rw [← w159237.w575867 σ, w862898]
  simp only [w159237.w719615 hq.w228972.eqv hy.w228972.eqv hE σ, e₁, e₂]
  rw [w159237.w496714 h hG hq, (w047797 C).choose_spec.2.2 _ O.Z _ _ (w159237.w618105 1) γ hq.w740982, O.v008408 h hG]
theorem Lift.w639286 {G' : w583508 W (j + 1)} (hG' : O.Lift 1 (w609296 η l) G') {α : ℝ≥0} (hα : α ≤ 1)
    (hk : 2 * Real.exp (v489123 η) ≤ C.card * α) (s) :
    let w950745 : ℝ≥0 → w583508 W (j + 1) := fun α E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fun v => c • w501155 (w950745 α) (G.up (j + 1)) E₁ E₂ v
    w225675 (v812354 p C x s) ^ 2 = C.card ^ 2 * w225675 (x s) ^ 2 - 2 * C.card * α * lo η l * (v579514 η l - lo η l) +
      (v579514 η l ^ 2 - lo η l ^ 2) ∧
    dist (v812354 p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = v579514 η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • v812354 p C x s) (w501155 (w950745 (α - (C.card : ℝ≥0)⁻¹)) (w950745 (C.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      η * √(2 * v489123 η) / C.card := by
  intro w950745 c x
  obtain ⟨σ, e₁, e₂⟩ := w159237.w855205 hE
  have eqv : ∀ α, Eqv (w950745 α) := fun α g E u => by
    simp only [w950745, w497732, smul_comm g, w159237.w012529 h hG g E u, hG'.w228972.eqv g E u]
  have move : w159237.w181664 (fun E => c • w950745 α E) (fun E => c • G.up (j + 1) E) 1 = fun v => σ • x v := funext fun v => by
    rw [smul_comm σ, w159237.w719615 (eqv α) (w159237.w012529 h hG) hE σ, e₁, e₂]
    exact (w658576 _ _ _).symm
  have last : ∀ a b, w159237.w181664 (w950745 a) (w950745 b) 1 s = σ • w501155 (w950745 a) (w950745 b) E₁ E₂ s := fun a b => by
    rw [w159237.w719615 (eqv a) (eqv b) hE σ, e₁, e₂]
  have w042391 := w159237.w541533 h hG hG' hα 1 C hk s
  dsimp only at w042391
  rwa [move, last, ← w862898, w159237.w575867, w159237.w575867, ← smul_comm σ, ← smul_comm σ, _root_.dist_smul,
    _root_.dist_smul] at w042391
set_option linter.unusedVariables false in
theorem Lift.w907966 (hq : O.Lift (w452652 η l) (v034202 η l) q) (h3 : 3 ≤ C.card) (s) :
    let Φ := w501155 q (fun E => w452652 η l • G.up (j + 1) E) E₁ E₂
    dist (v812354 p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(v489123 η) := by
  intro Φ
  obtain ⟨σ, e₁, e₂⟩ := w159237.w855205 hE
  rw [← dist_smul σ, smul_comm σ, w862898]
  simp only [Φ, w159237.w719615 hq.w228972.eqv (w159237.w099306 O h hG _).w228972.eqv hE σ, e₁, e₂]
  exact w159237.w041063 h hG hq 1 C s
end w787681

end w357961.w080701
