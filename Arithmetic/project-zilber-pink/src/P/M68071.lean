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
  h.imp fun _ => w736670.mp

theorem w032979 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : w704569 Z' Z) :
    Setoid.ker Z ≤ Setoid.ker Z' := fun ω ω' => h ω ω'

theorem w981021 (Z : w131897 → Γ) (Z' : w131897 → Δ) :
    Setoid.ker (v908891 Z Z') = Setoid.ker Z ⊓ Setoid.ker Z' :=
  Setoid.ext fun _ _ => by simp [Setoid.inf_iff_and, Prod.ext_iff]

theorem w765736 {Z : w131897 → Γ} {I : Finset v642603} (h : v973332.w662836 (Setoid.ker Z) I) :
    w536605 I (Setoid.ker Z) = H Z := (w648867 (w736670.mpr h)).symm

theorem w515599 (g : w328301) {x : w142571 v642603} (h : x.v818032) : g • W.F x = W.F (x.move g.1) :=
  w058570.w692932 _ g h

theorem w437213 {Z : w131897 → Γ} (h : Loc Z) : (w142571.F (Setoid.ker Z)).v818032 :=
  (Loc.w086469 h).imp fun _ => w142571.w861120

theorem w700113 (g : w328301) {Z : w131897 → Γ} (h : Loc Z) : g • w851296 W Z = w851296 W (w205776 g Z) := by
  rw [w851296, w851296, w515599 g (w437213 h), w142571.w838187, w651897]

theorem w715882 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : w704569 Z Z') (h' : w704569 Z' Z) :
    w851296 W Z = w851296 W Z' := by rw [w851296, w851296, le_antisymm (w032979 h') (w032979 h)]

theorem w866599 {Z : w131897 → Γ} (h : Loc Z) : v050344 Z (w851296 W Z) := fun g hg => by rw [w700113 g h, hg]

theorem w401404 [Fintype Γ] : Eqv (w851296 W : (w131897 → Γ) → W.M.F) := fun g _ hE => w700113 g hE.1

theorem w246748 (c : Γ) : w851296 W (fun _ => c) = 0 := by
  rw [w851296, show Setoid.ker (fun _ : w131897 => c) = ⊤ from eq_top_iff.2 fun _ _ _ => rfl]; exact W.w646749

theorem w040912 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Loc Z) (h' : w704569 Z' Z) :
    w530770 (w851296 W Z) (w851296 W Z') = H Z' := by
  obtain ⟨I, hI⟩ := Loc.w086469 h
  obtain ⟨hc, hi⟩ := w142571.w617725 hI (w032979 h')
  rw [w851296, w851296, W.w478081 hc, hi, w765736 (le_trans hI (w032979 h'))]

theorem w761826 {Z : w131897 → Γ} (h : Loc Z) : w225675 (w851296 W Z) ^ 2 = H Z :=
  (w903466.w206583 _).symm.trans (w040912 h fun _ _ e => e)

private theorem w981716 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Loc Z) (h' : Loc Z') :
    ∃ I, v973332.w662836 (Setoid.ker Z) I ∧ v973332.w662836 (Setoid.ker Z') I ∧
      v973332.w662836 (Setoid.ker (v908891 Z Z')) I :=
  (Loc.w086469 (h.v908891 h')).imp fun _ hI =>
    ⟨le_trans hI (w032979 (w063112.w918754 Z Z')),
      le_trans hI (w032979 (w063112.w240671 Z Z')), hI⟩

theorem w720462 {Z : w131897 → Γ} (h : Loc Z) :
    (w851296 W Z).v008408 = ProbabilityTheory.gaussianReal 0 (H Z).toNNReal := by
  refine w560912.w556583 _ fun a => ?_
  show _ = w322504.w553964 _
  rw [← w761826 (W := W) h, w851296, (W.w292090 (w437213 h)).2, W.w818045 (w437213 h), w228818,
    show {z : ℝ | a ≤ (w142571.F (Setoid.ker Z)).norm * z} =
      ((w142571.F (Setoid.ker Z)).norm * ·) ⁻¹' Set.Ici a from rfl,
    ← map_measureReal_apply (measurable_const_mul _) measurableSet_Ici,
    ProbabilityTheory.gaussianReal_map_const_mul, mul_zero]
  congr 2; ext; simp [sq_nonneg]

theorem w705701 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Loc Z) (h' : w704569 Z' Z) :
    dist (w851296 W Z) (w851296 W Z') ^ 2 = H Z - H Z' := by
  have hip := w040912 (W := W) h h'
  unfold w903466.w530770 at hip; rw [w761826 h, w761826 (h.w966344 h')] at hip; linarith

theorem w626059 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Loc Z) (h' : Loc Z') :
    dist (w851296 W Z) (w851296 W Z') ≤ √(H (v908891 Z Z') - H Z') + √(H (v908891 Z Z') - H Z) := by
  obtain ⟨I, h₁, h₂, h₃⟩ := w981716 h h'
  have e := W.w153329 h₁ h₂
  rwa [← w981021, w765736 h₁, w765736 h₂, w765736 h₃] at e

theorem w878789 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') :
    w851296 W (v908891 Z Z') = w851296 W Z ⊞₂ w851296 W Z' ∧ w530770 (w851296 W Z) (w851296 W Z') = 0 := by
  have hp := h.1.v908891 h.2.1
  obtain ⟨I, h₁, h₂, h₃⟩ := w981716 h.1 h.2.1
  have hs := W.w619944 h₁ h₂
  rw [← w981021, w765736 h₁, w765736 h₂, w765736 h₃, h.H] at hs
  have w118788 : w903466.w530770 (w851296 W Z) (w851296 W Z') = 0 := by
    unfold w903466.w530770; rw [w761826 h.1, w761826 h.2.1, w851296, w851296, hs (Or.inr (Or.inr rfl))]; ring
  have hb := w903466.w909958 (w851296 W Z) (w851296 W Z')
  rw [w118788, w761826 h.1, w761826 h.2.1] at hb
  refine ⟨w903466.w966426 ((sq_le_sq₀ (w903466.w603083 _) (w903466.w603083 _)).1
    (by rw [w761826 hp, h.H, hb]; linarith)) ?_, w118788⟩
  rw [hb, w040912 hp (w063112.w918754 Z Z'),
    w040912 hp (w063112.w240671 Z Z')]
  linarith

theorem w099116 (g : w328301) (y : W.M.F) : (g • y).v008408 = y.v008408 ∧ (g • y).v463997 = y.v463997 :=
  ⟨w322504.w186187 _ (W.w610832 g Unit) y, W.w882102 g y⟩

theorem w278211 (g : w328301) {n n' y : W.M.F} (h : w560912.w746031 n n' y) :
    w560912.w746031 (g • n) (g • n') (g • y) := fun a => by
  have e : g • w560912.v777704 (y.step a) = w560912.v777704 ((g • y).step a) :=
    (w560912.w051598 _ _ _ _ : w322504.w842033 (W.act.hom g) (W.w610832 g Unit) (w560912.v777704 (y.step a)) = _)
  have w530770 : ∀ x z : W.M.F, w903466.w530770 (g • x) (g • z) = w903466.w530770 x z := W.w808764 g
  simpa only [w560912.w911999, ← e, w530770] using h a

theorem w166382 (g : w328301) {n n' : W.M.F} (h : w560912.w880964 n n') : w560912.w880964 (g • n) (g • n') :=
  w322504.w253856 _ (W.w610832 g Unit) h

end w357961.w080701
