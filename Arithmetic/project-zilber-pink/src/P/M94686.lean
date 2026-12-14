import Mathlib
import P.M24072

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace w810138.w468798

section
variable {g : ℕ} {d e : Type}

private def w356363 (γ : w467740 g) (x : w052118 g d e) : w052118 g d e := (x.1, w468274 γ x.2)

private lemma w425976 (w513829 : w490032) (x : w052118 g d e) : w356363 1 x = x := by
  simp only [w356363, w468274, (w513829 g x.2.1).1]

private lemma w888102 (w513829 : w490032) (γ' γ : w467740 g) (x : w052118 g d e)
    (hx : (den γ.1 (sym x.2.1)).det ≠ 0) : w356363 (γ' * γ) x = w356363 γ' (w356363 γ x) := by
  simp only [w356363, w468274, ((w513829 g x.2.1).2 γ hx).2.2.2 γ' |>.2]

variable [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (w052118 g d e)} {Γ : Subgroup (w467740 g)}

private lemma w391781 (w513829 : w490032) (hS : w925139 h S Γ) {γ : w467740 g} (hγ : γ ∈ Γ) :
    ContinuousOn (w356363 γ) S := by
  intro x hx
  have ha : ContinuousAt (w177209 γ) x.2.1 :=
    ((w513829 g x.2.1).2 γ ((hS.mem x hx).2 γ hγ)).1.continuousAt
  have hc : ContinuousAt (fun y : w052118 g d e => (y.1, (w177209 γ y.2.1, y.2.2))) x :=
    continuousAt_fst.prodMk ((ha.comp (f := fun y : w052118 g d e => y.2.1) (by fun_prop)).prodMk
      (by fun_prop))
  exact hc.continuousWithinAt

private lemma w374308 (w513829 : w490032) (hS : w925139 h S Γ) {p : w052118 g d e} {γ : w467740 g}
    (hγ : γ ∈ Γ) {x : w052118 g d e} (hx : x ∈ connectedComponentIn S p)
    (hγx : w356363 γ x ∈ connectedComponentIn S p) {y : w052118 g d e}
    (hy : y ∈ connectedComponentIn S p) : w356363 γ y ∈ connectedComponentIn S p := by
  have hsub : w356363 γ '' connectedComponentIn S p ⊆ S := by
    rintro _ ⟨z, hz, rfl⟩
    exact hS.w050415 γ hγ z (connectedComponentIn_subset S p hz)
  have hpre : IsPreconnected (w356363 γ '' connectedComponentIn S p) :=
    isPreconnected_connectedComponentIn.image _
      ((w391781 w513829 hS hγ).mono (connectedComponentIn_subset S p))
  have := hpre.subset_connectedComponentIn (Set.mem_image_of_mem _ hx) hsub
  rw [← connectedComponentIn_eq hγx] at this
  exact this (Set.mem_image_of_mem _ hy)

private def w006465 (w513829 : w490032) (hS : w925139 h S Γ) (p : w052118 g d e) (hp : p ∈ S) : Subgroup (w467740 g) where
  carrier := {γ | γ ∈ Γ ∧ ∀ y ∈ connectedComponentIn S p, w356363 γ y ∈ connectedComponentIn S p}
  one_mem' := ⟨Γ.one_mem, fun y hy => by rwa [w425976 w513829]⟩
  mul_mem' := by
    intro a b w645884 w598188
    obtain ⟨ha, w775492⟩ := w645884
    obtain ⟨hb, w155199⟩ := w598188
    refine ⟨Γ.mul_mem ha hb, fun y hy => ?_⟩
    rw [w888102 w513829 a b y ((hS.mem y (connectedComponentIn_subset S p hy)).2 b hb)]
    exact w775492 _ (w155199 y hy)
  inv_mem' := by
    intro a w645884
    obtain ⟨ha, w775492⟩ := w645884
    have w357838 := mem_connectedComponentIn hp
    have w266882 : w356363 a⁻¹ (w356363 a p) = p := by
      rw [← w888102 w513829 a⁻¹ a p ((hS.mem p hp).2 a ha), inv_mul_cancel, w425976 w513829]
    refine ⟨Γ.inv_mem ha, fun y hy => ?_⟩
    exact w374308 w513829 hS (Γ.inv_mem ha) (w775492 p w357838) (by rw [w266882]; exact w357838) hy

private lemma w146165 (w513829 : w490032) (hS : w925139 h S Γ) {γ : w467740 g} (hγ : γ ∈ Γ)
    {σ : (d → ℂ) → v996760 g e} {D : Set (d → ℂ)} (hσ : AnalyticOnNhd ℂ σ D)
    (w413779 : ∀ w ∈ D, (w, σ w) ∈ S) : AnalyticOnNhd ℂ (fun w => w468274 γ (σ w)) D := by
  intro w hw
  have hA : AnalyticAt ℂ (w177209 γ) (σ w).1 := ((w513829 g (σ w).1).2 γ ((hS.mem _ (w413779 w hw)).2 γ hγ)).1
  show AnalyticAt ℂ (fun w => (w177209 γ (σ w).1, (σ w).2)) w
  have h1 : AnalyticAt ℂ (fun w => (σ w).1) w :=
    AnalyticAt.comp (g := fun q : v996760 g e => q.1) analyticAt_fst (hσ w hw)
  have h2 : AnalyticAt ℂ (fun w => (σ w).2) w :=
    AnalyticAt.comp (g := fun q : v996760 g e => q.2) analyticAt_snd (hσ w hw)
  exact (AnalyticAt.comp (g := w177209 γ) (f := fun w => (σ w).1) (x := w) hA h1).prod h2

private lemma w570486 (w513829 : w490032) (hS : w925139 h S Γ) {p : w052118 g d e} {γ : w467740 g}
    (hγ : γ ∈ Γ) {σ : (d → ℂ) → v996760 g e} {w579066 : d → ℂ} {r : ℝ}
    (hσ : AnalyticOnNhd ℂ σ (ball w579066 r)) (w413779 : ∀ w ∈ ball w579066 r, (w, σ w) ∈ S)
    {w247127 : d → ℂ} (hw1 : w247127 ∈ ball w579066 r) (h1 : (w247127, w468274 γ (σ w247127)) ∈ connectedComponentIn S p) :
    ∀ w ∈ ball w579066 r, (w, w468274 γ (σ w)) ∈ connectedComponentIn S p := by
  have hcont : ContinuousOn (fun w => w356363 γ (w, σ w)) (ball w579066 r) :=
    (w391781 w513829 hS hγ).comp (continuousOn_id.prodMk hσ.continuousOn) w413779
  have hsub : (fun w => w356363 γ (w, σ w)) '' ball w579066 r ⊆ S := by
    rintro _ ⟨w, hw, rfl⟩
    exact hS.w050415 γ hγ _ (w413779 w hw)
  have := ((convex_ball w579066 r).isPreconnected.image _ hcont).subset_connectedComponentIn
    (Set.mem_image_of_mem _ hw1) hsub
  have w860464 : w356363 γ (w247127, σ w247127) ∈ connectedComponentIn S p := h1
  rw [← connectedComponentIn_eq w860464] at this
  exact fun w hw => this (Set.mem_image_of_mem _ hw)

end

theorem w910787 : w512401 := by
  intro w513829 g d e _ _ h S Γ hS p hp
  classical
  refine ⟨w006465 w513829 hS p hp, fun γ hγ => hγ.1, ?_⟩
  have hCS := connectedComponentIn_subset S p
  refine ⟨hS.ne, fun x hx => ⟨(hS.mem x (hCS hx)).1, fun γ hγ => (hS.mem x (hCS hx)).2 γ hγ.1⟩,
    fun γ hγ x hx => hγ.2 x hx, ?_, fun x hx => ?_⟩
  · intro w579066 hw0
    obtain ⟨r, hr, 𝓑, hfin, w114966, hcov⟩ := hS.loc w579066 hw0
    let good : ((d → ℂ) → v996760 g e) → Prop := fun σ =>
      ∃ γ ∈ Γ, ∃ w ∈ ball w579066 r, (w, w468274 γ (σ w)) ∈ connectedComponentIn S p
    let pick : ((d → ℂ) → v996760 g e) → w467740 g := fun σ => if hg : good σ then hg.choose else 1
    have w816570 : ∀ σ, good σ → pick σ ∈ Γ ∧
        ∃ w ∈ ball w579066 r, (w, w468274 (pick σ) (σ w)) ∈ connectedComponentIn S p := by
      intro σ hg
      have hpe : pick σ = hg.choose := dite_eq_left_of_eq_true (eq_true hg)
      rw [hpe]
      exact hg.choose_spec
    refine ⟨r, hr, (fun σ w => w468274 (pick σ) (σ w)) '' {σ | σ ∈ 𝓑 ∧ good σ},
      (hfin.subset fun σ hσ => hσ.1).image _, ?_, ?_⟩
    · rintro _ ⟨σ, ⟨w314282, hg⟩, rfl⟩
      obtain ⟨hγ, w247127, hw1, h1⟩ := w816570 σ hg
      exact ⟨w146165 w513829 hS hγ (w114966 σ w314282).1 (w114966 σ w314282).2,
        w570486 w513829 hS hγ (w114966 σ w314282).1 (w114966 σ w314282).2 hw1 h1⟩
    · intro q hq w094685
      obtain ⟨γ, hγ, σ, w314282, w567282⟩ := hcov q (hCS hq) w094685
      have hg : good σ := ⟨γ, hγ, q.1, w094685, by rw [← w567282]; exact hq⟩
      obtain ⟨w591162, w247127, hw1, h1⟩ := w816570 σ hg
      have w051258 := w570486 w513829 hS w591162 (w114966 σ w314282).1 (w114966 σ w314282).2 hw1 h1
      have hden : (den (pick σ).1 (sym (σ q.1).1)).det ≠ 0 :=
        (hS.mem _ ((w114966 σ w314282).2 q.1 w094685)).2 _ w591162
      have w399197 : w356363 (γ * (pick σ)⁻¹) (q.1, w468274 (pick σ) (σ q.1)) = q := by
        have := w888102 w513829 (γ * (pick σ)⁻¹) (pick σ) (q.1, σ q.1) hden
        rw [inv_mul_cancel_right] at this
        show w356363 _ (w356363 (pick σ) (q.1, σ q.1)) = q
        rw [← this]
        exact Prod.ext rfl w567282.symm
      have hδ : γ * (pick σ)⁻¹ ∈ Γ := Γ.mul_mem hγ (Γ.inv_mem w591162)
      refine ⟨γ * (pick σ)⁻¹, ⟨hδ, fun y hy => w374308 w513829 hS hδ (w051258 q.1 w094685)
        (by rw [w399197]; exact hq) hy⟩, _, ⟨σ, ⟨w314282, hg⟩, rfl⟩, (congrArg Prod.snd w399197).symm⟩
  · obtain ⟨W, hW, hinj⟩ := hS.inj x (hCS hx)
    exact ⟨W, hW, hinj.mono (Set.inter_subset_inter_left _ hCS)⟩

end w810138.w468798
