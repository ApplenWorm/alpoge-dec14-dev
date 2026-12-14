module
public import P.M61046
public import P.M72757
public import P.M10311

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w644876
open w357961 w357961.w080701 w357961.w560388 w903466 w357961.w904492 Matrix w920300.w296662 w920300.w047857 w920300.w047857.w365845

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : w322504.{0} (w702044 p)} {X : w248723 m Ω (w025060 p (w868153 U) (w868153 U))}
  {φ : Ω.tov747052.Hom W.M.tov747052} (hφ : w322504.w289513 φ) {ξ : w672285 W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem w339652 (hU : IsOpen U) (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam)
    (hξ : w092834 S U lam m ξ)
    (hX : ∀ N, w480725 N → w322504.w842033 φ (hφ Unit) (X.ζ N) = S.w966821 (w868153 U) lam ι N) (hc : w228431 (m + 1) c)
    {η : w250134 p W.M} (hη : w752289 S ι hφ (X := X) (U := U) ξ c η) (hfc : w518834 p (w908345 c U)) :
    ∀ y, w228431 (m + 1) y → w518834 p (w908345 y U) → w118923 p (w868153 U) (w908345 y U) →
      w183652 p (m + 1) (w908345 y U) (w908345 c U) ≤
        w628217.v748064 OnePoint.infty (w541456 S (m + 1) (w908345 y U) (fun ω α => w223371 (m := m) ι r α ω)) η := by
  intro y hy hfy hgy
  obtain ⟨w, hsplit, w368782, w107972⟩ :=
    w439725.w926123 S ι hφ hU hUI ok hX hc hfc hy hfy hgy
  have hcst := w439725.w627863 S ι hφ hU hUI ok hξ hX hc hη w368782
  have w046396 := w628217.w935685 η OnePoint.infty (w225003 hφ (X := X) r).w807418 w
  rw [hη.w171322, ← hsplit, hcst] at w046396
  linarith

end w920300.w047857.w644876
