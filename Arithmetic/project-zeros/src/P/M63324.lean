module

public import P.M08298
import P.M88122

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w394860

open w883580 w357961 w357961.w080701 w903466

variable {w : w883580.w178017}

theorem w491640 {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ}
    (w167635 : v477383.w318935 ν pt) {t : ℝ≥0} (ht : 0 < t) (R : ℕ) (z : Fin k → w889322 w Γ) (X : w131897 → Γ)
    (y : w.A.M.F) (hy : y.v463997 = 0) :
    ((k : ℝ) * t)⁻¹ * ∑ v, w530770 (w904492.w381057 R (t • (z v).Y X)) y ≤ w530770 ((v477383.w482450 hν pt t R z).Y X) y := by
  classical
  set D := v477383.w143472 hν t R z X with hD
  let nd : Fin k → OnePoint ℚ := fun v => ((ν v : ℚ) : OnePoint ℚ)
  have w112726 : Function.Injective nd := by
    intro a b h
    apply hν
    have h' : ((ν a : ℚ)) = (ν b : ℚ) := OnePoint.coe_injective h
    exact_mod_cast h'
  let N : Finset (OnePoint ℚ) := Finset.univ.image nd
  let w476996 : OnePoint ℚ → w.A.M.F := fun u => if h : ∃ v, nd v = u then D.z h.choose else 0
  have w808970 : ∀ v, D.z v = w476996 (nd v) := by
    intro v
    have h : ∃ v', nd v' = nd v := ⟨v, rfl⟩
    simp only [w476996, h, dite_true]
    rw [w112726 h.choose_spec]
  have hN : ∀ u, u ∈ N ↔ u ∈ Set.range nd := by
    intro u
    simp [N]
  have w745081 : ∀ v, D.v957874 v (w904492.v749107 (nd v)) = 0 := by
    intro v
    simp [w904492.v999155.v957874, D, v477383.w143472, w883580.w348812, v477383.w004295, w904492.v749107, nd]
  let Λ := w904492.w143928.v122109 ℚ
  have hHN := D.w882868 Λ N w476996 nd hN w745081 w808970
  have h1 := hHN.le (w904492.w628217.w220534 Λ y) (by
    unfold w904492.w628217.w106031
    rw [w904492.w628217.w060490]
    simp)
  rw [w904492.w628217.w915378] at h1
  have hoff : D.w932892 (v385319 pt) := by
    refine w883580.w192740 _ _ (Int.isCoprime_iff_gcd_eq_one.2 w167635.1) (fun v => ?_) _ R _
    have := w167635.2 v
    simp only [v477383.w004295]
    simp
    intro h
    apply this
    linarith
  obtain ⟨s, c, hc, hs⟩ := w904492.w828406 hoff.1
  have h2 := w904492.w628217.w024730 (w904492.w628217.w220534 Λ y) (D.v565840.w034975 Λ 0) s
  rw [w904492.w628217.w714518, w904492.w569116.w209835, w904492.w143928.v833934] at h2
  have h3 : D.v565840.v892529 (w904492.v749107 s) = D.v565840.v892529 (v385319 pt) := by
    rw [w883580.w419384 D (w904492.w420380 s) hoff (by rw [hs]; simp; ring), w904492.v999155.w775319 D hoff]
  have hsum : ∑ u ∈ N, w530770 (w476996 u) y = ∑ v, w530770 (w904492.w381057 R (t • (z v).Y X)) y := by
    rw [Finset.sum_image (fun a _ b _ h => w112726 h)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← w808970]
    rfl
  have hyc : y.w219048 = y := by
    unfold w560912.w219048
    rw [hy, neg_zero, w560912.w352774]
  have w829029 : w530770 (D.v565840.v892529 (v385319 pt)).w219048 y = w530770 (D.v565840.v892529 (v385319 pt)) y := by
    have e := w560912.w401340 (L := w.A.M.Sub Unit) (by exact w.A.mass) (D.v565840.v892529 (v385319 pt)) y
    rw [hyc, hy, mul_zero, sub_zero] at e
    exact e
  have key : ∑ v, w530770 (w904492.w381057 R (t • (z v).Y X)) y ≤ w530770 (D.v565840.v892529 (v385319 pt)).w219048 y := by
    rw [w829029, w044525, ← h3, ← hsum]
    exact h1.trans h2
  show ((k : ℝ) * t)⁻¹ * _ ≤ w530770 (((k : ℝ≥0) * t)⁻¹ • (D.v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ))).w219048) y
  rw [w126598]
  push_cast
  exact mul_le_mul_of_nonneg_left key (by positivity)

end w920300.Filter.w394860
