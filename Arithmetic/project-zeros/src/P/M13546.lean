module

public import P.M48366
public import P.M08298
public import P.M00916
public import P.M78812

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {sc : w816080} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem w095617 {qs Qs : σ → ℕ} [∀ α, NeZero (qs α)] [∀ α, NeZero (Qs α)]
    {as : σ → ℕ → ℝ → ℝ≥0} (hQ : ∀ α, (qs α : ℝ) * sc.T ^ 10 ≤ Qs α) (w869645 : ∀ α, Real.log (Qs α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hT : w841544 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (_J : ∀ α, w.w514595 sc (Qs α) (as α)) {ζ : ∀ α, w551197 w sc (qs α) (as α)} (hζ : ∀ α, w464626 (ζ α))
    {S : ℝ} (hS : ∑ α, Real.log (Qs α) ≤ S) :
    v974137 (w889322.v361912 fun α => (ζ α).tow889322) S 2 (2 * v670591 sc 1 * √(Fintype.card σ)) := by
  have hR := w215428 (w := w) (sc := sc) hQ w869645 hT hσ _J hζ
  have hM : v974137 (v243971 1 qs (w889322.v361912 fun α => (_J α).tow223076.tow889322)) S 2 0 := by
    have h := w576979 (q' := qs) (1 : ℝ≥0) (w889322.v361912 fun α => (_J α).tow223076.tow889322) (S := S)
      (by
        rw [Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Qs α))]
        exact hS)
    have h2 : (2 : ℝ) * ((1 : ℝ≥0) : ℝ) = 2 := by norm_num
    rwa [h2] at h
  intro X X' hX hX' τ w551961 hτ1 hpr
  have h1 := hR X hX
  have h2 := hR X' hX'
  have h3 := hM X X' hX hX' τ w551961 hτ1 hpr
  have t := dist_triangle4 ((w889322.v361912 fun α => (ζ α).tow889322).Y X)
    ((v243971 1 qs (w889322.v361912 fun α => (_J α).tow223076.tow889322)).Y X)
    ((v243971 1 qs (w889322.v361912 fun α => (_J α).tow223076.tow889322)).Y X')
    ((w889322.v361912 fun α => (ζ α).tow889322).Y X')
  rw [dist_comm] at h1
  linarith

end w920300.w648824
