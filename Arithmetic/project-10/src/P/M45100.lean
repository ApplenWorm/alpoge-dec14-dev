import P.M61888
import P.M70878

noncomputable section
namespace w439130.w949381.w391179
open w357961 w357961.w560388.w846893 MvPolynomial
open w357961.w560388 (w689164)

theorem w523195 {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ℤ} {q : w722469 p dep (w080701.w702044 p) N} (x₀ : w689164 (w667447 ι V)) (l : List (w689164 (w667447 ι V))) :
    q ∈ w465421 p dep N y (w689164.v350108 x₀ l) ↔ q ∈ w465421 p dep N y x₀ ∧ ∀ w ∈ l, q ∈ w465421 p dep N y w := by
  induction l with
  | nil => exact ⟨fun h => ⟨h, fun _ hw => absurd hw List.not_mem_nil⟩, fun h => h.1⟩
  | cons a l ih =>
    show q ∈ w465421 p dep N y a ⊓ w465421 p dep N y (w689164.v350108 x₀ l) ↔ _
    rw [Submodule.mem_inf, ih, List.forall_mem_cons]
    tauto

variable [v074912]

theorem w771760 {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k p : ℕ} [Fact p.Prime] {N : ℝ}
    {y : w996845 ι s (w067630 ι n s k) → w534253 ι κ φ s → ℤ} (i : Fin s) :
    w465421 p (w198376 ι κ φ n s) N y (w949381.w915440 κ n i) ≤ w465421 p (w198376 ι κ φ n s) N y (w915440 κ n i) := by
  intro q hq
  unfold w949381.w915440 at hq
  unfold w915440
  rw [w523195] at hq ⊢
  refine ⟨hq.1, fun w hw => ?_⟩
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
  exact hq.2 _ (List.mem_map.2 ⟨w904038 g, by simp, rfl⟩)

theorem w479726 : w129761 := by
  intro h ι κ φ _ _ _ n s k c1 c2 w915672 w905775 w383179 w550517 z ρ u p _ N y' hρ hy i B A w231127 h₁ h₂ h₃
  obtain ⟨hm, hA⟩ := v686540.w479726 h ι κ φ n s k c1 c2 w915672 w905775 w383179 w550517 z ρ u p N y' hρ hy i B A w231127 h₁ h₂ h₃
  exact ⟨hm, sup_le_sup_right (w771760 i) _ hA⟩

theorem w798603 : w366746 := by
  intro h ι κ φ _ _ _ n s k c1 c2 w915672 w905775 w383179 w550517 z ρ u p _ N y' hu hy i f gg E A w231127 h₀ h₁ h₂ h₃
  obtain ⟨hm, hA⟩ := v686540.w798603 h ι κ φ n s k c1 c2 w915672 w905775 w383179 w550517 z ρ u p N y' hu hy i f gg E A w231127 h₀ h₁ h₂ h₃
  exact ⟨hm, sup_le_sup_right (w771760 i) _ hA⟩

theorem w538717 : w988078 := by
  intro h ι κ φ _ _ _ n s k c1 c2 w915672 w905775 w383179 w550517 z ρ u p _ N y' hy i C A w671894 w231127 h₀ h₁ h₂ h₃
  obtain ⟨S, hS, hm, hA⟩ := v686540.w538717 h ι κ φ n s k c1 c2 w915672 w905775 w383179 w550517 z ρ u p N y' hy i C A w671894 w231127 h₀ h₁ h₂ h₃
  exact ⟨S, hS, hm, w771760 i hA⟩

end w439130.w949381.w391179
