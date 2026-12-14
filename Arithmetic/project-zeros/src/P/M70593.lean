module

public import P.M70871
public import P.M17862
public import P.M88122
public import P.M42796

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w920300.v493898.w925054
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w920300.v493898

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w078840 (w : w178017 L) {ω : v052466} (hω : w.w231743 ω) {y : w.W.M.F} {R B : ℝ}
    (hy : w.IsRat y R B) {x : ∀ P : Nat.Primes, (w.A.res P).M.F} {e δ ν : ℝ} (h : w728443 w ω y x e δ)
    (hδ : δ ≤ 1 / 2) (hx : ∀ P ∈ ω.S, w225675 (x P) ≤ ν) : w225675 y ≤ ν + 3 * e + δ := by
  classical
  obtain ⟨g, hg0, w112245, w892596⟩ := h
  have hw0 := ω.nonneg
  have he0 : 0 ≤ e :=
    le_trans (Finset.sum_nonneg fun P _ => mul_nonneg (hw0 P) (hg0 P)) w112245
  set G := ω.S.filter (fun P => dist (w.v040221 P y) (x P) ≤ g P + δ ∧ 0 < ω.w P) with hG
  have w541321 : 1 / 2 ≤ ∑ P ∈ G, ω.w P := by
    unfold v052466.w953472 at w892596
    have hsplit := Finset.sum_filter_add_sum_filter_not ω.S
      (fun P => dist (w.v040221 P y) (x P) ≤ g P + δ) ω.w
    have hG' : ∑ P ∈ ω.S.filter (fun P => dist (w.v040221 P y) (x P) ≤ g P + δ), ω.w P =
        ∑ P ∈ G, ω.w P := by
      rw [hG, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun P _ => ?_
      by_cases h1 : dist (w.v040221 P y) (x P) ≤ g P + δ
      · by_cases h2 : 0 < ω.w P
        · simp [h1, h2]
        · have h3 : ω.w P = 0 := le_antisymm (not_lt.1 h2) (hw0 P)
          simp [h1, h3]
      · simp [h1]
    have h1 := ω.w654244
    have h4 : ∑ P ∈ ω.S.filter (fun P => ¬ dist (w.v040221 P y) (x P) ≤ g P + δ), ω.w P ≤ δ := by
      convert w892596 using 2
    linarith
  have w748697 : G.Nonempty := Finset.nonempty_of_sum_ne_zero (f := ω.w) (ne_of_gt (by linarith))
  obtain ⟨P, hPG, w704251⟩ := Finset.exists_le_of_sum_le (f := fun P => ω.w P * g P)
    (g := fun P => ω.w P * (2 * e)) w748697 (by
      have hsub : ∑ P ∈ G, ω.w P * g P ≤ ∑ P ∈ ω.S, ω.w P * g P :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun P _ _ => mul_nonneg (hw0 P) (hg0 P)
      have hmul : ∑ P ∈ G, ω.w P * (2 * e) = (∑ P ∈ G, ω.w P) * (2 * e) := Finset.sum_mul _ _ _ |>.symm
      show ∑ P ∈ G, ω.w P * g P ≤ ∑ P ∈ G, ω.w P * (2 * e)
      rw [hmul]
      nlinarith)
  obtain ⟨w572634, hdist, w398848⟩ : P ∈ ω.S ∧ dist (w.v040221 P y) (x P) ≤ g P + δ ∧ 0 < ω.w P := by
    have := Finset.mem_filter.1 hPG
    exact ⟨this.1, this.2.1, this.2.2⟩
  have w220496 : g P ≤ 2 * e := le_of_mul_le_mul_left w704251 w398848
  have hSp : P ∈ w.w467740 := hω (Finset.mem_coe.2 w572634)
  have w209920 : w357961.v296260 (w.W.M.Sub Unit) = 1 := by rw [w322504.w948958]; exact w.W.mass
  have w934791 : w357961.v296260 ((w.A.res P).M.Sub Unit) = 1 := by rw [w322504.w948958]; exact (w.A.res P).mass
  have hyc : w225675 y = w225675 y.w219048 := by
    have h1 := w560912.w643623 w209920 y
    rw [hy.mean] at h1
    exact (pow_left_inj₀ (w603083 _) (w603083 _) two_ne_zero).1 (by rw [h1]; ring)
  have hy1 : w225675 y = w225675 (w.v040221 P y).w219048 := by
    rw [hyc, w.w374367 hSp]
    unfold w883580.Field.v166225.w420401
    exact (w883580.Field.v640539.w802703 (w.res (w.w526876 P hSp)) y).symm
  have w631905 : w225675 (w.v040221 P y) ≤ w225675 (x P) + dist (w.v040221 P y) (x P) := by
    unfold w903466.w225675
    linarith [dist_triangle (w.v040221 P y) (x P) 0]
  calc w225675 y = w225675 (w.v040221 P y).w219048 := hy1
    _ ≤ w225675 (w.v040221 P y) := w560912.w257955 w934791 _
    _ ≤ w225675 (x P) + dist (w.v040221 P y) (x P) := w631905
    _ ≤ ν + (g P + δ) := add_le_add (hx P w572634) hdist
    _ ≤ ν + 3 * e + δ := by linarith

end w920300.v493898.w925054
