module

public import P.M79179
import P.M26432
import P.M12953

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
variable {K : Type} [Field K] {W : w058570 K} {Γ Δ : Type}

theorem Loc.w086469 {Z : w131897 → Γ} (h : Loc Z) : ∃ I, v973332.w662836 (Setoid.ker Z) I :=
  h.imp fun _ => w736670.1
theorem w032979 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : w704569 Z' Z) : Setoid.ker Z ≤ Setoid.ker Z' :=
  fun _ _ e => h _ _ e
theorem w981021 (Z : w131897 → Γ) (Z' : w131897 → Δ) : Setoid.ker (v908891 Z Z') = Setoid.ker Z ⊓ Setoid.ker Z' :=
  Setoid.ext fun _ _ => Prod.ext_iff
theorem w765736 {Z : w131897 → Γ} {I : Finset v642603} (h : v973332.w662836 (Setoid.ker Z) I) : w536605 I (Setoid.ker Z) = H Z :=
  (w648867 (w736670.2 h)).symm
theorem w515599 (g : w328301) {x : w142571 v642603} (h : x.v818032) : g • W.F x = W.F (x.move g.1) := W.w692932 g h

theorem w437213 {Z : w131897 → Γ} (h : Loc Z) : (w142571.F (Setoid.ker Z)).v818032 := h.w086469.imp fun _ => w142571.w861120
theorem w700113 (g : w328301) {Z : w131897 → Γ} (h : Loc Z) : g • w851296 W Z = w851296 W (w205776 g Z) := by
  rw [w851296, w851296, w515599 g (w437213 h), w142571.w838187, w651897]
theorem w715882 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : w704569 Z Z') (h' : w704569 Z' Z) : w851296 W Z = w851296 W Z' := by
  rw [w851296, w851296, le_antisymm (w032979 h') (w032979 h)]
theorem w866599 {Z : w131897 → Γ} (h : Loc Z) : v050344 Z (w851296 W Z) := fun g hg => by rw [w700113 g h, hg]
theorem w401404 [Fintype Γ] : Eqv (w851296 W : (w131897 → Γ) → W.M.F) := fun g _ hE => w700113 g hE.1
theorem w246748 (c : Γ) : w851296 W (fun _ => c) = 0 := by
  rw [w851296, show Setoid.ker (fun _ : w131897 => c) = ⊤ from top_le_iff.1 fun _ _ _ => rfl]
  exact W.w646749
private theorem w672735 {Z : w131897 → Γ} (h : Loc Z) : (w142571.F (Setoid.ker Z)).norm ^ 2 = H Z := by
  obtain ⟨I, hI⟩ := h.w086469
  rw [(w142571.w861120 hI).v118927, (w142571.w617725 hI le_rfl).2, w765736 hI]
theorem w720462 {Z : w131897 → Γ} (h : Loc Z) : (w851296 W Z).v008408 = ProbabilityTheory.gaussianReal 0 (H Z).toNNReal := by
  refine w560912.w556583 _ fun a => ?_
  have map := ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := 1) (w142571.F (Setoid.ker Z)).norm
  rw [mul_zero, mul_one] at map
  rw [w851296, w322504.w230914, W.w818045 (w437213 h), w228818, ← w672735 h, Real.toNNReal_of_nonneg (sq_nonneg _),
    ← map, map_measureReal_apply (by fun_prop) measurableSet_Ici]
  rfl
theorem w761826 {Z : w131897 → Γ} (h : Loc Z) : w225675 (w851296 W Z) ^ 2 = H Z := by
  rw [w851296, (W.w292090 (w437213 h)).2, w672735 h]
theorem w040912 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Loc Z) (h' : w704569 Z' Z) :
    w530770 (w851296 W Z) (w851296 W Z') = H Z' := by
  obtain ⟨I, hI⟩ := h.w086469
  have chain := w142571.w617725 hI (w032979 h')
  rw [w851296, w851296, W.w478081 chain.1, chain.2, w765736 (hI.trans (w032979 h'))]
theorem w705701 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Loc Z) (h' : w704569 Z' Z) :
    dist (w851296 W Z) (w851296 W Z') ^ 2 = H Z - H Z' := by
  rw [v758105, w761826 h, w761826 (h.w966344 h'), w040912 h h']
  ring
theorem w626059 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Loc Z) (h' : Loc Z') :
    dist (w851296 W Z) (w851296 W Z') ≤ √(H (v908891 Z Z') - H Z') + √(H (v908891 Z Z') - H Z) := by
  obtain ⟨I, hI⟩ := (h.v908891 h').w086469
  have h₁ : v973332.w662836 (Setoid.ker Z) I := hI.trans ((w981021 Z Z').le.trans inf_le_left)
  have h₂ : v973332.w662836 (Setoid.ker Z') I := hI.trans ((w981021 Z Z').le.trans inf_le_right)
  rw [← w765736 hI, ← w765736 h₁, ← w765736 h₂, w981021]
  exact W.w153329 h₁ h₂
theorem w878789 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') :
    w851296 W (v908891 Z Z') = w851296 W Z ⊞₂ w851296 W Z' ∧ w530770 (w851296 W Z) (w851296 W Z') = 0 := by
  have loc := h.1.v908891 h.2.1
  obtain ⟨I, hI⟩ := loc.w086469
  have h₁ : v973332.w662836 (Setoid.ker Z) I := hI.trans ((w981021 Z Z').le.trans inf_le_left)
  have h₂ : v973332.w662836 (Setoid.ker Z') I := hI.trans ((w981021 Z Z').le.trans inf_le_right)
  have w775305 : w530770 (w851296 W Z) (w851296 W Z') = 0 := by
    have sq : dist (w851296 W Z) (w851296 W Z') ^ 2 = _ := W.w619944 h₁ h₂
      (.inr (.inr (by rw [← w981021, w765736 hI, w765736 h₁, w765736 h₂, h.H])))
    rw [← w981021, w765736 hI, w765736 h₁, w765736 h₂, h.H, v758105, w761826 h.1, w761826 h.2.1] at sq
    linarith
  have sum : w225675 (w851296 W Z ⊞₂ w851296 W Z') ^ 2 = H Z + H Z' := by
    rw [w909958, w761826 h.1, w761826 h.2.1, w775305, mul_zero, add_zero]
  refine ⟨w966426 ((sq_le_sq₀ (w603083 _) (w603083 _)).1 ?_) ?_, w775305⟩
  · rw [sum, w761826 loc, h.H]
  · rw [sum, w040912 loc fun _ _ e => congrArg Prod.fst e, w040912 loc fun _ _ e => congrArg Prod.snd e]

theorem w099116 (g : w328301) (y : W.M.F) : (g • y).v008408 = y.v008408 ∧ (g • y).v463997 = y.v463997 :=
  ⟨w560912.w311355 _ (W.w610832 g Unit) (W.act.hom g).w922136 y, W.w882102 g y⟩
theorem w278211 (g : w328301) {n n' y : W.M.F} (h : w560912.w746031 n n' y) : w560912.w746031 (g • n) (g • n') (g • y) := fun a => by
  have ind : w560912.v777704 ((g • y).step a) = g • w560912.v777704 (y.step a) :=
    (w560912.w051598 _ (W.w610832 g Unit) (W.act.hom g).w922136 _).symm
  rw [w560912.w911999, ind, w446982, w446982]
  exact h a
theorem w166382 (g : w328301) {n n' : W.M.F} (h : w560912.w880964 n n') : w560912.w880964 (g • n) (g • n') := by
  rw [w560912.w880964, ← w497732, h, w834850]

end w357961.w080701
