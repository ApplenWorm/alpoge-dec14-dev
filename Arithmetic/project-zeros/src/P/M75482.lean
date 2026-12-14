module
public import P.M10520
public import P.M26956
public import P.M13752
public import P.M51577
public import P.M26407
public import P.M47483
public import P.M23622
public import P.M88122
public import P.M26091
public import P.M74183
public import P.M26108
public import P.M94734
public import P.M44795
public import P.M52114
public import P.M33476
public import P.M62551
public import P.M68071
public import P.M35644
public import P.M71103
public import P.M65838

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300
open w883580 w357961 w357961.w080701 w903466
variable {w : w883580.w178017}
namespace v477383

section Comap

variable {Γ Γ' : Type} [Fintype Γ] [Fintype Γ']

theorem w723595 {f : Γ' → Γ} (hf : v527728 f) (X : w131897 → Γ') (hX : w369767 X) :
    w369767 fun o => f (X o) :=
  hX.comp hf

def v663963 (f : Γ' → Γ) (hf : v527728 f) (y : w889322 w Γ) : w889322 w Γ' :=
  y.v663963 f (w723595 hf)

end Comap

section Zero

variable {Γ : Type} [Fintype Γ]

theorem w467832 : Eqv fun _ : w131897 → Γ => (0 : w.A.M.F) := by
  intro g _ _
  exact w834850 g

theorem w133885 : (0 : w.A.M.F).v463997 = 0 :=
  w560912.w745794

theorem w549490 (X : w131897 → Γ) : v050344 X (0 : w.A.M.F) := by
  intro g _
  exact w834850 g

def v665726 : w889322 w Γ where
  Y _ := 0
  eqv := w467832
  mean _ _ := w133885
  fix X _ := w549490 X

def add (y y' : w889322 w Γ) : w889322 w Γ := y.w883630 y'

end Zero

section w587386

variable {Γ Θ : Type} [Fintype Γ] [Fintype Θ]

theorem w521421 (Z : w131897 → Θ) (w512847 : Loc Z) : (w851296 w.A.tow058570 Z).v463997 = 0 :=
  (w.A.tow058570.w292090 (w437213 w512847)).1

theorem w025964 (ρ : ℝ≥0) (φ : Γ → Θ) (y : w889322 w Γ) :
    Eqv fun X : w131897 → Γ => y.Y X ⊞₂ ρ • w851296 w.A.tow058570 fun o => φ (X o) := by
  intro g X hX
  have hL : Loc fun o => φ (X o) := hX.1.comp φ
  simp only
  rw [w497732, smul_comm, w700113 g hL, y.eqv g X hX]
  rfl

theorem w639029 (ρ : ℝ≥0) (φ : Γ → Θ) (y : w889322 w Γ) (X : w131897 → Γ) (hX : w369767 X) :
    (y.Y X ⊞₂ ρ • w851296 w.A.tow058570 fun o => φ (X o)).v463997 = 0 := by
  have hL : Loc fun o => φ (X o) := hX.1.comp φ
  rw [w560912.w115079, w560912.w064075, y.mean X hX, w521421 _ hL, mul_zero, add_zero]

theorem w451044 (ρ : ℝ≥0) (φ : Γ → Θ) (y : w889322 w Γ) (X : w131897 → Γ) (hX : w369767 X) :
    v050344 X (y.Y X ⊞₂ ρ • w851296 w.A.tow058570 fun o => φ (X o)) := by
  have h₁ := y.fix X hX
  have hL : Loc fun o => φ (X o) := hX.1.comp φ
  have h₂ : v050344 X (w851296 w.A.tow058570 fun o => φ (X o)) :=
    (w866599 hL).mono fun ω ω' h => congrArg φ h
  intro g hg
  rw [w497732, smul_comm, h₁ g hg, h₂ g hg]

def w062687 (ρ : ℝ≥0) (φ : Γ → Θ) (y : w889322 w Γ) : w889322 w Γ where
  Y X := y.Y X ⊞₂ ρ • w851296 w.A.tow058570 fun o => φ (X o)
  eqv := w025964 ρ φ y
  mean := w639029 ρ φ y
  fix := w451044 ρ φ y

end w587386

section Push

variable {Γ Φ : Type} [Fintype Γ] [Fintype Φ]

open Classical in
def w085893 (y : w889322 w (Γ × Φ)) (X : w131897 → Γ) : w.A.M.F :=
  if h : ∃ U : w131897 → Φ, w369767 (v908891 X U) then w831599 X (y.Y (v908891 X h.choose)) else 0

theorem w513686 (y : w889322 w (Γ × Φ)) (X : w131897 → Γ) (U : w131897 → Φ) (h : w369767 (v908891 X U)) :
    w085893 y X = w831599 X (y.Y (v908891 X U)) := by
  have hex : ∃ U : w131897 → Φ, w369767 (v908891 X U) := ⟨U, h⟩
  rw [w085893, dif_pos hex]
  obtain ⟨g, w711106, hgU⟩ := w369767.w058781 hex.choose_spec h
  have hfix : v050344 X (w831599 X (y.Y (v908891 X hex.choose))) := v155653.w348128 X _
  have hp : w205776 g (v908891 X hex.choose) = v908891 (w205776 g X) (w205776 g hex.choose) := rfl
  calc w831599 X (y.Y (v908891 X hex.choose))
      = g • w831599 X (y.Y (v908891 X hex.choose)) := (hfix g w711106).symm
    _ = w831599 (w205776 g X) (g • y.Y (v908891 X hex.choose)) := w622988 g X _
    _ = w831599 X (y.Y (v908891 X U)) := by rw [y.eqv g _ hex.choose_spec, hp, w711106, hgU]

theorem w827564 (y : w889322 w (Γ × Φ)) : Eqv (w085893 y) := by
  intro g X hX
  by_cases hex : ∃ U : w131897 → Φ, w369767 (v908891 X U)
  · obtain ⟨U, hU⟩ := hex
    have hp : w205776 g (v908891 X U) = v908891 (w205776 g X) (w205776 g U) := rfl
    have hU' : w369767 (v908891 (w205776 g X) (w205776 g U)) := by rw [← hp]; exact hU.w205776 g
    rw [w513686 y X U hU, w513686 y _ _ hU', w622988, y.eqv g _ hU, hp]
  · have hex' : ¬ ∃ U : w131897 → Φ, w369767 (v908891 (w205776 g X) U) := by
      rintro ⟨U', hU'⟩
      apply hex
      refine ⟨w205776 g⁻¹ U', ?_⟩
      have hu := hU'.w205776 g⁻¹
      have hp : w205776 g⁻¹ (v908891 (w205776 g X) U') = v908891 (w205776 g⁻¹ (w205776 g X)) (w205776 g⁻¹ U') := rfl
      rwa [hp, w046331.w455801] at hu
    rw [w085893, dif_neg hex, w085893, dif_neg hex', w834850]

theorem w653971 (y : w889322 w (Γ × Φ)) (X : w131897 → Γ) (hX : w369767 X) : (w085893 y X).v463997 = 0 := by
  by_cases hex : ∃ U : w131897 → Φ, w369767 (v908891 X U)
  · obtain ⟨U, hU⟩ := hex
    rw [w513686 y X U hU]
    exact v155653.w457976 X (y.mean _ hU)
  · rw [w085893, dif_neg hex]
    exact w560912.w745794

theorem w780231 (y : w889322 w (Γ × Φ)) (X : w131897 → Γ) (hX : w369767 X) : v050344 X (w085893 y X) := by
  by_cases hex : ∃ U : w131897 → Φ, w369767 (v908891 X U)
  · obtain ⟨U, hU⟩ := hex
    rw [w513686 y X U hU]
    exact v155653.w348128 X _
  · rw [w085893, dif_neg hex]
    intro g _
    exact w834850 g

def push (y : w889322 w (Γ × Φ)) : w889322 w Γ where
  Y := w085893 y
  eqv := w827564 y
  mean := w653971 y
  fix := w780231 y

end Push

section w981314

variable {Γ : Type} [Fintype Γ]

theorem w330983 (θ : ℝ≥0) (y : w889322 w Γ) : Eqv fun X => v036057 w.A.tow058570 θ (y.Y X) := by
  intro g X hX
  simp only
  rw [w918049 g ((y.fix X hX).w982659 hX.1) θ, y.eqv g X hX]

theorem w585453 (θ : ℝ≥0) (y : w889322 w Γ) (X : w131897 → Γ) (hX : w369767 X) :
    (v036057 w.A.tow058570 θ (y.Y X)).v463997 = 0 := by
  unfold w080701.v036057
  split_ifs with h
  · have hn : (w457746 w.A.tow058570 h.choose).v463997 = 0 :=
      (w.A.tow058570.w292090 (w357961.w080701.w497121 h.choose)).1
    refine v155653.w457976 _ ?_
    rw [w560912.w115079, w560912.w064075, y.mean X hX, hn, mul_zero, add_zero]
  · exact y.mean X hX

theorem w991260 (θ : ℝ≥0) (y : w889322 w Γ) (X : w131897 → Γ) (hX : w369767 X) :
    v050344 X (v036057 w.A.tow058570 θ (y.Y X)) :=
  w250583 hX.1 (y.fix X hX) θ

def w145985 (θ : ℝ≥0) (y : w889322 w Γ) : w889322 w Γ where
  Y X := v036057 w.A.tow058570 θ (y.Y X)
  eqv := w330983 θ y
  mean := w585453 θ y
  fix := w991260 θ y

end w981314

end v477383
end w920300
