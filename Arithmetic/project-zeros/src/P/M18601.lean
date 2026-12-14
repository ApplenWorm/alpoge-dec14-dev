module
public import P.M27275
public import P.M05742
public import P.M44948
public import P.M13273
public import P.M14801
public import P.M69131

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w508392
open w357961 w357961.w080701 w357961.w560388 w903466 Matrix w920300.w296662 w920300.w047857

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : w322504.{0} (w702044 p)} {X : w248723 m Ω (w025060 p (w868153 U) (w868153 U))}
  {φ : Ω.tov747052.Hom W.M.tov747052} (hφ : w322504.w289513 φ)

theorem w576919 (hU : IsOpen U) (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam) (hX : ∀ N, w480725 N → w322504.w842033 φ (hφ Unit) (X.ζ N) = S.w966821 (w868153 U) lam ι N)
    {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : w228431 (m + 1) c) :
    w560912.w746031 (w085783 S (m + 1) (w978905 r (m + 1) (w868153 U)) (fun ω α => w357546 ι (v663444 (α : ℕ) : w617383 p m) ω) 0)
        (w322504.w842033 φ (hφ Unit) (X.v945348 (-((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ)))).up)
        (w085783 S (m + 1) (w908345 c U) (fun ω α => w357546 ι (v663444 (α : ℕ) : w617383 p m) ω) 1) ∧
      w560912.w746031 (w085783 S (m + 1) (w978905 r (m + 1) (w868153 U)) (fun ω α => w357546 ι (v663444 (α : ℕ) : w617383 p m) ω) 0)
        (w322504.w842033 φ (hφ Unit) (X.v945348 (-((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ)))).up)
        ((X.v945348 (-∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (l : ℤ))).map hφ).up := by
  have hk : (∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (((fun _ : Fin (r + 1) => r) l : ℕ) : ℤ)) =
      (r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ) := by
    rw [Finset.smul_sum]
    simp [Finsupp.smul_single]
  have w778637 : w085783 S (m + 1) (w978905 r (m + 1) (w868153 U)) (fun ω α => w357546 ι (v663444 (α : ℕ) : w617383 p m) ω) 0 =
      w322504.w842033 φ (hφ Unit) (X.v945348 ((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ))).up := by
    rw [← hk]
    exact w163965 S ι hφ hU hUI ok hX (fun _ => r)
  have hneg : w322504.w842033 φ (hφ Unit) (X.v945348 (-((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ)))).up =
      w322504.w842033 φ (hφ Unit) (X.v945348 ((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ))).w807418 := by
    rw [X.w439379]
    rfl
  rw [w778637, hneg]
  refine ⟨?_, ?_⟩
  · obtain ⟨y, hy, hyΦ⟩ := w352262.w802286 S ι hφ hU hUI ok hX hc
    rw [← hyΦ]
    exact (w080701.w391645 φ (hφ Unit)).2 hy
  · exact (w080701.w391645 φ (hφ Unit)).2 (X.w929397 _ _).1

end w920300.w047857.w508392
