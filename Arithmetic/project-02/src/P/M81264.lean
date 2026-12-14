import P.M97754

noncomputable section
namespace w439130.w618655.w584360
open w902588 w497509
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [w030724 k K] (L : w325526)
include L

theorem w538728 (X : Frame k K) (s : Finset (w877358 k K)) (hs1 : X.K.support ⊆ s)
    (w344415 : ∀ P : w877358 k K, P.v121985 X.x ≠ 0 → P ∈ s) :
    ∑ P ∈ s, max 0 (X.K P) ≤ 2 * (w236986 k K : ℤ) - 2 + 2 * w668302 k X.x := by
  have w795580 : X.K.v957260 = 2 * (w236986 k K : ℤ) - 2 := L.w350606 k K X
  rw [w445574 X.K s hs1] at w795580
  have h1 : ∑ P ∈ s, max 0 (X.K P) = ∑ P ∈ s, X.K P + ∑ P ∈ s, max 0 (-X.K P) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun P _ => by simp only [max_def]; split_ifs <;> omega
  have h2 : ∑ P ∈ s, max 0 (-X.K P) ≤ 2 * w668302 k X.x := by
    rw [w524193 L (v750773 X) s w344415, Finset.mul_sum]
    exact Finset.sum_le_sum fun P _ => (w771286 L X P).1
  linarith

theorem w502213 (X : Frame k K) :
    {P | X.K P ≠ 0}.ncard ≤ 2 * w236986 k K + 4 * w668302 k X.x := by
  let s := X.K.support ∪ (w902588.v964276 k X.x).support
  have hs1 : X.K.support ⊆ s := Finset.subset_union_left
  have w344415 : ∀ P : w877358 k K, P.v121985 X.x ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_right _ (v728558 L (v750773 X) h)
  have e1 : {P | X.K P ≠ 0} = ↑X.K.support := by ext P; simp
  rw [e1, Set.ncard_coe_finset]
  have hc : (X.K.support.card : ℤ) ≤ ∑ P ∈ s, (max 0 (X.K P) + max 0 (-P.v121985 X.x)) := by
    calc (X.K.support.card : ℤ) = ∑ P ∈ X.K.support, (1 : ℤ) := by simp
      _ ≤ ∑ P ∈ X.K.support, (max 0 (X.K P) + max 0 (-P.v121985 X.x)) :=
          Finset.sum_le_sum fun P hP => by
            have hK : X.K P ≠ 0 := Finsupp.mem_support_iff.mp hP
            have h2 := (w771286 L X P).2
            by_cases h : X.K P < 0
            · have := h2 h; simp only [max_def]; split_ifs <;> omega
            · simp only [max_def]; split_ifs <;> omega
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs1 fun P _ _ => by
          simp only [max_def]; split_ifs <;> omega
  rw [Finset.sum_add_distrib, ← w524193 L (v750773 X) s w344415] at hc
  have := w538728 L X s hs1 w344415
  have hp : (0 : ℤ) ≤ w668302 k X.x := by positivity
  zify; linarith

theorem w934600 (X : Frame k K) (w : ℕ) :
    ∀ φ ∈ X.R w 0, w668302 k φ ≤ w * (2 * w236986 k K + 2 * w668302 k X.x) := by
  intro φ hφ
  by_cases h0 : φ = 0
  · rw [h0, w027017]; exact Nat.zero_le _
  have hφ' : φ ∈ w169090 k ((w : ℤ) • X.K + 0) := hφ
  have hm : ∀ P : w877358 k K, P.v494659 (-((w : ℤ) * X.K P)) φ := by
    intro P
    have := (L.w335429 k K _ φ).mp hφ' P
    simpa using this
  let s := X.K.support ∪ (w902588.v964276 k X.x).support ∪ (w902588.v964276 k φ).support
  have hs1 : X.K.support ⊆ s := fun P h => Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have w344415 : ∀ P : w877358 k K, P.v121985 X.x ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (v728558 L (v750773 X) h))
  have w874173 : ∀ P : w877358 k K, P.v121985 φ ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_right _ (v728558 L h0 h)
  have hw : (0 : ℤ) ≤ w := by positivity
  have hK := w538728 L X s hs1 w344415
  zify
  rw [w524193 L h0 s w874173]
  calc ∑ P ∈ s, max 0 (-P.v121985 φ) ≤ ∑ P ∈ s, (w : ℤ) * max 0 (X.K P) :=
        Finset.sum_le_sum fun P _ => by
          rcases hm P with h | h
          · exact absurd h h0
          rcases le_total 0 (X.K P) with hk | hk
          · rw [max_eq_right hk]; exact max_le (mul_nonneg hw hk) (by linarith)
          · rw [max_eq_left hk, mul_zero]
            exact max_le le_rfl (by nlinarith [mul_nonneg hw (neg_nonneg.mpr hk)])
    _ = (w : ℤ) * ∑ P ∈ s, max 0 (X.K P) := by rw [Finset.mul_sum]
    _ ≤ (w : ℤ) * (2 * (w236986 k K : ℤ) + 2 * w668302 k X.x) :=
        mul_le_mul_of_nonneg_left (by linarith) hw

theorem w169553 (X : Frame k K) (f : K) :
    w668302 k (X.D f) ≤ 2 * w668302 k f + 2 * w236986 k K + 2 * w668302 k X.x := by
  by_cases hf : f = 0
  · rw [hf, map_zero, w027017]; exact Nat.zero_le _
  by_cases hD : X.D f = 0
  · rw [hD, w027017]; exact Nat.zero_le _
  let s := X.K.support ∪ (w902588.v964276 k X.x).support ∪ (w902588.v964276 k f).support ∪
    (w902588.v964276 k (X.D f)).support
  have hs1 : X.K.support ⊆ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have w344415 : ∀ P : w877358 k K, P.v121985 X.x ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (v728558 L (v750773 X) h)))
  have w874173 : ∀ P : w877358 k K, P.v121985 f ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (v728558 L hf h))
  have w122819 : ∀ P : w877358 k K, P.v121985 (X.D f) ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_right _ (v728558 L hD h)
  zify
  rw [w524193 L hD s w122819]
  have h1 : ∑ P ∈ s, max 0 (-P.v121985 (X.D f)) ≤
      ∑ P ∈ s, (max 0 (X.K P) + 2 * max 0 (-P.v121985 f)) :=
    Finset.sum_le_sum fun P _ => w570667 L X P hf hD
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← w524193 L hf s w874173] at h1
  have := w538728 L X s hs1 w344415
  linarith

end w439130.w618655.w584360
