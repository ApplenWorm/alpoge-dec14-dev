module
public import P.M87529
public import P.M14801

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w644876.w645679
open w357961 w357961.w080701 w357961.w560388 w903466 Matrix w920300.w296662 w920300.w047857

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : w322504.{0} (w702044 p)} {X : w248723 m Ω (w025060 p (w868153 U) (w868153 U))}
  {φ : Ω.tov747052.Hom W.M.tov747052} (hφ : w322504.w289513 φ)

theorem w188091 (hU : IsOpen U) (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam)
    (hX : ∀ N, w480725 N → w322504.w842033 φ (hφ Unit) (X.ζ N) = S.w966821 (w868153 U) lam ι N) :
    w560912.w880964 (w085783 S (m + 1) (w978905 r (m + 1) (w868153 U)) (fun ω α => w223371 ι r α ω) 0)
      (w322504.w842033 φ (hφ Unit) (X.v945348 (-((r : ℤ) • w154551 r))).up) := by
  have hk : (∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (((fun _ : Fin (r + 1) => r) l : ℕ) : ℤ)) =
      (r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ) := by
    rw [Finset.smul_sum]
    simp [Finsupp.smul_single]
  have w778637 : w085783 S (m + 1) (w978905 r (m + 1) (w868153 U)) (fun ω α => w357546 ι (v663444 (α : ℕ) : w617383 p m) ω) 0 =
      w322504.w842033 φ (hφ Unit) (X.v945348 ((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ))).up := by
    rw [← hk]
    exact w508392.w163965 S ι hφ hU hUI ok hX (fun _ => r)
  show w560912.w880964 (w085783 S (m + 1) (w978905 r (m + 1) (w868153 U)) (fun ω α => w357546 ι (v663444 (α : ℕ) : w617383 p m) ω) 0)
    (w322504.w842033 φ (hφ Unit) (X.v945348 (-((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ)))).up)
  rw [w778637, X.w439379]
  exact w322504.w253856 _ _ (X.v945348 _).w224517

end w920300.w047857.w644876.w645679
