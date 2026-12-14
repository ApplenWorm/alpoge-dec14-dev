module

public import P.M68732
import P.M26091
import P.M74183
import P.M26108
import P.M94734
import P.M71103

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300

open w883580 w357961 w357961.w080701 w903466

variable {w : w883580.w178017}

namespace w889322

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

open Classical in
def w642889 (y : w889322 w (Γ × Δ)) (X : w131897 → Δ) : w.A.M.F :=
  if h : ∃ C : w131897 → Γ, w369767 (v908891 C X) then w831599 X (y.Y (v908891 h.choose X)) else 0

theorem w576534 (y : w889322 w (Γ × Δ)) (C : w131897 → Γ) (X : w131897 → Δ) (h : w369767 (v908891 C X)) :
    w642889 y X = w831599 X (y.Y (v908891 C X)) := by
  have hex : ∃ C : w131897 → Γ, w369767 (v908891 C X) := ⟨C, h⟩
  rw [w642889, dif_pos hex]
  obtain ⟨g, w822889, w711106⟩ := w369767.w058781 hex.choose_spec h
  have hfix : v050344 X (w831599 X (y.Y (v908891 hex.choose X))) := v155653.w348128 X _
  have hp : w205776 g (v908891 hex.choose X) = v908891 (w205776 g hex.choose) (w205776 g X) := rfl
  calc w831599 X (y.Y (v908891 hex.choose X))
      = g • w831599 X (y.Y (v908891 hex.choose X)) := (hfix g w711106).symm
    _ = w831599 (w205776 g X) (g • y.Y (v908891 hex.choose X)) := w622988 g X _
    _ = w831599 X (y.Y (v908891 C X)) := by rw [y.eqv g _ hex.choose_spec, hp, w822889, w711106]

theorem w486970 (y : w889322 w (Γ × Δ)) : Eqv (w642889 y) := by
  intro g X hX
  by_cases hex : ∃ C : w131897 → Γ, w369767 (v908891 C X)
  · obtain ⟨C, hC⟩ := hex
    have hp : w205776 g (v908891 C X) = v908891 (w205776 g C) (w205776 g X) := rfl
    have hC' : w369767 (v908891 (w205776 g C) (w205776 g X)) := by rw [← hp]; exact hC.w205776 g
    rw [w576534 y C X hC, w576534 y _ _ hC', w622988, y.eqv g _ hC, hp]
  · have hex' : ¬ ∃ C : w131897 → Γ, w369767 (v908891 C (w205776 g X)) := by
      rintro ⟨C', hC'⟩
      apply hex
      refine ⟨w205776 g⁻¹ C', ?_⟩
      have hu := hC'.w205776 g⁻¹
      have hp : w205776 g⁻¹ (v908891 C' (w205776 g X)) = v908891 (w205776 g⁻¹ C') (w205776 g⁻¹ (w205776 g X)) := rfl
      rwa [hp, w046331.w455801] at hu
    rw [w642889, dif_neg hex, w642889, dif_neg hex', w834850]

theorem w488601 (y : w889322 w (Γ × Δ)) (X : w131897 → Δ) (hX : w369767 X) : (w642889 y X).v463997 = 0 := by
  by_cases hex : ∃ C : w131897 → Γ, w369767 (v908891 C X)
  · obtain ⟨C, hC⟩ := hex
    rw [w576534 y C X hC]
    exact v155653.w457976 X (y.mean _ hC)
  · rw [w642889, dif_neg hex]
    exact w560912.w745794

theorem w656204 (y : w889322 w (Γ × Δ)) (X : w131897 → Δ) (hX : w369767 X) : v050344 X (w642889 y X) := by
  by_cases hex : ∃ C : w131897 → Γ, w369767 (v908891 C X)
  · obtain ⟨C, hC⟩ := hex
    rw [w576534 y C X hC]
    exact v155653.w348128 X _
  · rw [w642889, dif_neg hex]
    intro g _
    exact w834850 g

def proj (y : w889322 w (Γ × Δ)) : w889322 w Δ where
  Y := w642889 y
  eqv := w486970 y
  mean := w488601 y
  fix := w656204 y

theorem w636330 (y : w889322 w (Γ × Δ)) (C : w131897 → Γ) (X : w131897 → Δ) (h : w369767 (v908891 C X)) :
    (proj y).Y X = w831599 X (y.Y (v908891 C X)) :=
  w576534 y C X h

end w889322

end w920300
