import Mathlib
import P.M08264
import P.M14921
import P.M68137
import P.M59122
import P.M87040

namespace v648205

namespace w052580

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

theorem w139957 (hFE : w230043) (h : w883580.w697485) : w740790 := by
  intro K _ _
  obtain ⟨W, w040182, w608196, w339715⟩ := h K
  have w675658 := w664041 hFE K
  have hA : ∀ w : ℂ, 1 / 2 < w.re → w180528 hFE K w ≠ 0 := by
    intro w hw
    have w214820 : w180528 hFE K w = W w :=
      w296678 (σ := 1 / 2) w675658.differentiableOn w040182
        (fun s hs => by rw [w566314 hFE K hs, w608196 s hs]) hw
    rw [w214820]
    exact w339715 w hw
  have hB : ∀ w : ℂ, 0 < w.re → (w180528 hFE K w = 0 ↔ v481545.w700534 hFE K w = 0) := by
    intro w hw
    have hw0 : w ≠ 0 := by
      intro h0
      rw [h0, Complex.zero_re] at hw
      exact lt_irrefl _ hw
    rw [w130175 hFE K hw0, div_eq_zero_iff, ← w376798 hFE K hw]
    exact ⟨fun h' => h'.resolve_right hw0, fun h' => Or.inl h'⟩
  refine ⟨w180528 hFE K, w675658, fun s hs => w566314 hFE K hs, ?_⟩
  intro s hs hz
  rcases lt_trichotomy s.re (1 / 2) with hlt | heq | hgt
  · exfalso
    have hxi : v481545.w700534 hFE K s = 0 := (hB s hs).1 hz
    have w787637 : v481545.w700534 hFE K (1 - s) = 0 := by
      rw [v481545.w481830]
      exact hxi
    have w795422 : (1 - s).re = 1 - s.re := by simp [Complex.sub_re, Complex.one_re]
    have h1 : 1 / 2 < (1 - s).re := by rw [w795422]; linarith
    have h2 : 0 < (1 - s).re := by linarith
    exact hA (1 - s) h1 ((hB (1 - s) h2).2 w787637)
  · exact heq
  · exact absurd hz (hA s hgt)

end w052580

end v648205
