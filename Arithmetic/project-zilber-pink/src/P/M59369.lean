module
public import P.M81204

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466 v767560

variable {K : Type} [Field K] {W : w058570 K} [W.IsDense] {I₀ : Finset v642603} {g : w328301}

private theorem w733600 : w248633 {y : W.M.F | v050344 (w886509 I₀) y} :=
  w848504.w014900 (w140289 (X := W.M.F) (w886509 I₀)).1 (w140289 (X := W.M.F) (w886509 I₀)).2

private theorem w690099 (hg : w205776 g (w886509 I₀) = w886509 I₀) (θ : ℝ≥0) :
    θ • (g • w457746 W I₀) ⊞₂ θ • w851296 W (w886509 I₀) = 0 := by
  have h : w851296 W (w886509 I₀) ⊞₂ g • w457746 W I₀ = 0 := w276853 hg
  rw [← w658576, w661912, h, w903466.v171606]

private theorem w754944 (hg : w205776 g (w886509 I₀) = w886509 I₀) {u : W.M.F} (hu : v050344 (w886509 I₀) u) (θ : ℝ≥0) :
    w478944 (θ • (g • w457746 W I₀)) (θ • w851296 W (w886509 I₀)) u := by
  have h : w530770 u (w851296 W (w886509 I₀)) + w530770 u (g • w457746 W I₀) = 0 := w207733 hg hu
  show w530770 u (θ • (g • w457746 W I₀)) + w530770 u (θ • w851296 W (w886509 I₀)) = 0
  rw [w659468, w659468]
  calc (θ : ℝ) * w530770 u (g • w457746 W I₀) + θ * w530770 u (w851296 W (w886509 I₀))
      = θ * (w530770 u (w851296 W (w886509 I₀)) + w530770 u (g • w457746 W I₀)) := by ring
    _ = 0 := by rw [h, mul_zero]

theorem w445844.w586441 {η r : ℝ} {u u' : W.M.F} (hu : w445844 I₀ η u) (h : dist u u' ≤ r) : w445844 I₀ (η + r) u' := by
  unfold w445844 at hu ⊢
  calc dist u' (w831599 (w886509 I₀) u') ≤ dist u' (w831599 (w886509 I₀) u) := w655158 w733600 u' (w441289 w733600 u)
    _ ≤ dist u' u + dist u (w831599 (w886509 I₀) u) := dist_triangle _ _ _
    _ ≤ η + r := by rw [dist_comm] at h; linarith

theorem w445844.v638665 {η : ℝ} {u : W.M.F} (hu : w445844 I₀ η u) (hg : w205776 g (w886509 I₀) = w886509 I₀) :
    dist (g • u) u ≤ 2 * η := by
  have hp : v050344 (w886509 I₀) (w831599 (w886509 I₀) u) := w441289 w733600 u
  have hgp : g • w831599 (w886509 I₀) u = w831599 (w886509 I₀) u := hp g hg
  unfold w445844 at hu
  calc dist (g • u) u ≤ dist (g • u) (g • w831599 (w886509 I₀) u) + dist (g • w831599 (w886509 I₀) u) u := dist_triangle _ _ _
    _ = dist u (w831599 (w886509 I₀) u) + dist (w831599 (w886509 I₀) u) u := by rw [_root_.dist_smul, hgp]
    _ ≤ 2 * η := by rw [dist_comm (w831599 (w886509 I₀) u) u]; linarith

theorem w416009 (hg : w205776 g (w886509 I₀) = w886509 I₀) {u u' : W.M.F} (hu : v050344 (w886509 I₀) u)
    (hu' : v050344 (w886509 I₀) u') (θ : ℝ≥0) :
    dist (u ⊞₂ θ • (g • w457746 W I₀)) (u' ⊞₂ θ • (g • w457746 W I₀)) = dist u u' := by
  exact w478944.w933315 (w690099 hg θ) (w754944 hg hu θ) (w754944 hg hu' θ)

theorem w840603 (hg : w205776 g (w886509 I₀) = w886509 I₀) {u u' : W.M.F} (hu : v050344 (w886509 I₀) u)
    (hu' : v050344 (w886509 I₀) u') (θ : ℝ≥0) :
    mid u u' ⊞₂ θ • (g • w457746 W I₀) = mid (u ⊞₂ θ • (g • w457746 W I₀)) (u' ⊞₂ θ • (g • w457746 W I₀)) := by
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hm : v050344 (w886509 I₀) (w281695 u u' (1 / 2)) := w733600.convex u hu u' hu' _ ht
  unfold v767560.mid
  apply w626702 ht
  · rw [w416009 hg hu hm, w416009 hg hu hu', w525881 u u' ht]
  · rw [w416009 hg hm hu', w416009 hg hu hu', w038080 u u' ht]

theorem w172161 (hg : w205776 g (w886509 I₀) = w886509 I₀) {η : ℝ} {z y : W.M.F} (hz : w445844 I₀ η z)
    (θ : ℝ≥0) :
    w530770 (z ⊞₂ θ • (g • w457746 W I₀)) y ≤ w530770 z y - θ * w530770 (w851296 W (w886509 I₀)) y + 2 * η * w225675 y := by
  have w333658 : v050344 (w886509 I₀) (w831599 (w886509 I₀) z) := w441289 w733600 z
  have w808970 : dist z (w831599 (w886509 I₀) z) ≤ η := hz
  have h1 := w000746 y (z ⊞₂ θ • (g • w457746 W I₀)) (w831599 (w886509 I₀) z ⊞₂ θ • (g • w457746 W I₀))
  have h2 : dist (z ⊞₂ θ • (g • w457746 W I₀)) (w831599 (w886509 I₀) z ⊞₂ θ • (g • w457746 W I₀)) ≤ η := by
    have := w933315 z (θ • (g • w457746 W I₀)) (w831599 (w886509 I₀) z) (θ • (g • w457746 W I₀))
    rw [dist_self, add_zero] at this
    linarith
  have h3 := w828581 y (w831599 (w886509 I₀) z ⊞₂ θ • (g • w457746 W I₀)) (θ • w851296 W (w886509 I₀))
  rw [w478944.v193183 (w690099 hg θ) (w754944 hg w333658 θ), w659468] at h3
  have h4 := w000746 y (w831599 (w886509 I₀) z) z
  rw [dist_comm] at h4
  have hy0 := w603083 y
  have h5 := mul_le_mul_of_nonneg_left h2 hy0
  have w911673 := mul_le_mul_of_nonneg_left w808970 hy0
  rw [w044525 (z ⊞₂ θ • (g • w457746 W I₀)) y, w044525 z y, w044525 (w851296 W (w886509 I₀)) y]
  linarith

theorem w615625 {Γ : Type} {Z : w131897 → Γ} (w512847 : Loc Z) :
    ∃ (B : w036615) (u : W.M.F), B.w901580 Z ∧ w406324 u ∧ g • w457746 W I₀ = u ⊞₂ B.v480196 W := by
  obtain ⟨I, hI⟩ := w512847.w205776 g⁻¹
  have hd : Disjoint I₀ (I \ I₀) := Finset.disjoint_sdiff
  have hU : I₀ ∪ (I \ I₀) = I₀ ∪ I := Finset.union_sdiff_self_eq_union
  have hF : w704569 (w205776 g⁻¹ Z) (w886509 (I₀ ∪ (I \ I₀))) := fun ω ω' h =>
    hI (fun i hi => congrFun h ⟨i, by rw [hU]; exact Finset.mem_union_right _ hi⟩)
  have hIs : (w036615.v114596 (I₀ ∪ (I \ I₀))).Is (w886509 (I₀ ∪ (I \ I₀))) := w063112.w420725.2 rfl
  have hB : (w036615.v114596 (I₀ ∪ (I \ I₀))).w901580 (w205776 g⁻¹ Z) := by
    show (w036615.v114596 (I₀ ∪ (I \ I₀))).v910903 ≤ Setoid.ker (w205776 g⁻¹ Z)
    rw [← hIs]
    intro a b hab
    exact hF a b hab
  have hB' := w063112.w351608 hB g
  rw [w063112.w099624] at hB'
  obtain ⟨I', hI'⟩ := (w063112.w977788 (I \ I₀)).w205776 g
  refine ⟨(w036615.v114596 (I₀ ∪ (I \ I₀))).move g, g • w851296 W (w886509 (I \ I₀)), hB', ⟨I', ?_⟩, ?_⟩
  · exact ((w866599 (w063112.w977788 (I \ I₀))).smul g).mono
      (fun ω ω' h => hI' (fun i hi => congrFun h ⟨i, hi⟩))
  · rw [w841144 hd, w497732]
    simp only [w036615.v480196, w036615.move, w036615.v114596, mul_one]

end w883580
