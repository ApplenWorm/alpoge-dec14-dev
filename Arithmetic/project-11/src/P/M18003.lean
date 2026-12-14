import P.M65210
import P.M53202
import P.M28573
import P.M73078

noncomputable section
namespace w403962.w895625
open w439130 w439130.w949381
open w357961 w357961.w560388.w846893 MvPolynomial
open w357961.w560388 (w689164)

private theorem w567930 {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ}
    [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ℤ} {q : w722469 p dep (w080701.w702044 p) N} (x₀ : w689164 (w667447 ι V)) (l : List (w689164
        (w667447 ι V))) :
    q ∈ w465421 p dep N y (w689164.v350108 x₀ l) ↔ q ∈ w465421 p dep N y x₀ ∧ ∀ w ∈ l, q ∈ w465421 p dep N y w := by
  induction l with
  | nil => exact ⟨fun h => ⟨h, fun _ hw => absurd hw List.not_mem_nil⟩, fun h => h.1⟩
  | cons a l ih =>
    show q ∈ w465421 p dep N y a ⊓ w465421 p dep N y (w689164.v350108 x₀ l) ↔ _
    rw [Submodule.mem_inf, ih, List.forall_mem_cons]
    tauto

variable [v074912]

private theorem w567806 {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]
    {n s k p : ℕ} [Fact p.Prime] {N : ℝ}
    {y : v823908.v819083 ι s (v823908.w300870 ι n s k) → v823908.w988133 ι κ φ s → ℤ}
    (i : Fin s) :
    w465421 p (v823908.w651953 ι κ φ n s) N y (v823908.w140159 κ n i) ≤
        w465421 p (v823908.w651953 ι κ φ n s) N y (w140159 κ n i) := by
  intro q hq
  unfold v823908.w140159 at hq
  unfold w140159
  rw [w567930] at hq ⊢
  refine ⟨hq.1, fun w hw => ?_⟩
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
  exact hq.2 _ (List.mem_map.2 ⟨w978196 g, by simp, rfl⟩)

theorem w983209 : w966416 := by
  intro h ι κ φ _ _ _ n s k c1 c2 w915672 w905775 w383179 w550517 z ρ u p _ N
      y' hρ hy i B A w231127 h₁ h₂ h₃
  obtain ⟨hm, hA⟩ := v823908.w983209 h ι κ φ n s k c1 c2 w915672 w905775 w383179 w550517
      z ρ u p N
      y' hρ hy i B A w231127 h₁ h₂ h₃
  exact ⟨hm, sup_le_sup_right (w567806 i) _ hA⟩

theorem w749011 : w819789 := by
  intro h ι κ φ _ _ _ n s k c1 c2 w915672 w905775 w383179 w550517 z ρ u p _ N
      y' hu hy i f gg E A w231127 h₀ h₁ h₂ h₃
  obtain ⟨hm, hA⟩ := v823908.w749011 h ι κ φ n s k c1 c2 w915672 w905775 w383179 w550517 z ρ u
      p N y'
      hu hy i f gg E A w231127 h₀ h₁ h₂ h₃
  exact ⟨hm, sup_le_sup_right (w567806 i) _ hA⟩

theorem w366803 : w794577 := by
  intro h ι κ φ _ _ _ n s k c1 c2 w915672 w905775 w383179 w550517 z ρ u p _ N
      y' hy i C A w671894 w231127 h₀ h₁ h₂ h₃
  obtain ⟨S, hS, hm, hA⟩ :=
      v823908.w366803 h ι κ φ n s k c1 c2 w915672 w905775 w383179 w550517 z ρ u p N
          y' hy i C A w671894 w231127
      h₀ h₁ h₂ h₃
  exact ⟨S, hS, hm, w567806 i hA⟩

end w403962.w895625
