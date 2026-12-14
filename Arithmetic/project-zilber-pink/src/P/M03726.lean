import Mathlib
import P.M98769
import P.M30070

namespace v648205

namespace w507089

namespace w836705

namespace v349236

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

open v648205.w507089.w413431

private theorem w878338 {X : Type*} [AddCommGroup X] (σ : AddMonoid.End X)
    (w946805 : ℕ → AddSubgroup X) (w936621 : ∀ r x, x ∈ w946805 r → σ x ∈ w946805 r) (r i : ℕ) (y : X)
    (hy : y ∈ w946805 r) : (σ ^ i) y ∈ w946805 r := by
  induction i generalizing y with
  | zero => rw [pow_zero]; exact hy
  | succ i ih => rw [pow_succ]; exact ih (σ y) (w936621 r y hy)

private theorem w082476 {X : Type*} [AddCommGroup X] (σ : AddMonoid.End X) (n : ℕ)
    (w946805 : ℕ → AddSubgroup X) (w936621 : ∀ r x, x ∈ w946805 r → σ x ∈ w946805 r) (r : ℕ) (y : X)
    (hy : y ∈ w946805 r) : w917488 σ n y ∈ w946805 r := by
  have e : w917488 σ n y = ∑ i ∈ Finset.range n, (σ ^ i) y := by
    unfold w917488; exact AddMonoidHom.finsetSum_apply _ _ _
  rw [e]
  exact AddSubgroup.sum_mem _ (fun i _ => w878338 σ w946805 w936621 r i y hy)

private theorem w010653 {X : Type*} [AddCommGroup X] (w946805 : ℕ → AddSubgroup X)
    (T : AddMonoid.End X) (K : AddSubgroup X) (w286934 : ∀ r y, y ∈ w946805 r → T y ∈ w946805 r) (hTK : ∀ y, T y ∈ K)
    (hsep : ∀ x, (∀ r, x ∈ w946805 r) → x = 0)
    (hcomp : ∀ y : ℕ → X, (∀ r, y r ∈ w946805 r) →
      ∃ s, ∀ r, s - ∑ i ∈ Finset.range r, y i ∈ w946805 r)
    (step : ∀ r x, x ∈ w946805 r → x ∈ K → ∃ y ∈ w946805 r, x - T y ∈ w946805 (r + 1))
    (htop : w946805 0 = ⊤) (x : X) (hx : x ∈ K) : ∃ s, T s = x := by
  classical
  let f : ℕ → X → X := fun r z =>
    if h : z ∈ w946805 r ∧ z ∈ K then Classical.choose (step r z h.1 h.2) else 0
  let xs : ℕ → X := fun r => Nat.rec (motive := fun _ => X) x (fun r z => z - T (f r z)) r
  let w660904 : ℕ → X := fun r => f r (xs r)
  have w240830 : xs 0 = x := rfl
  have w443532 : ∀ r, xs (r + 1) = xs r - T (w660904 r) := fun r => rfl
  have hf : ∀ r (h : xs r ∈ w946805 r ∧ xs r ∈ K),
      w660904 r = Classical.choose (step r (xs r) h.1 h.2) := fun r h => dif_pos h
  have hmem : ∀ r, xs r ∈ w946805 r ∧ xs r ∈ K := by
    intro r
    induction r with
    | zero => exact ⟨by rw [htop]; exact AddSubgroup.mem_top _, hx⟩
    | succ r ih =>
      have hspec := Classical.choose_spec (step r (xs r) ih.1 ih.2)
      rw [w443532, hf r ih]
      exact ⟨hspec.2, K.sub_mem ih.2 (hTK _)⟩
  have hy : ∀ r, w660904 r ∈ w946805 r := by
    intro r
    rw [hf r (hmem r)]
    exact (Classical.choose_spec (step r (xs r) (hmem r).1 (hmem r).2)).1
  have hsum : ∀ r, xs r = x - T (∑ i ∈ Finset.range r, w660904 i) := by
    intro r
    induction r with
    | zero => rw [w240830, Finset.sum_range_zero, map_zero, sub_zero]
    | succ r ih => rw [w443532, ih, Finset.sum_range_succ, map_add]; abel
  obtain ⟨s, hs⟩ := hcomp w660904 hy
  refine ⟨s, ?_⟩
  have h0 : x - T s = 0 := by
    apply hsep
    intro r
    have e : x - T s = xs r - T (s - ∑ i ∈ Finset.range r, w660904 i) := by
      rw [hsum r, map_sub]; abel
    rw [e]
    exact (w946805 r).sub_mem (hmem r).1 (w286934 r _ (hs r))
  exact (sub_eq_zero.mp h0).symm

theorem w091923 {X : Type*} [AddCommGroup X] (σ : AddMonoid.End X)
    (n : ℕ) (hσ : σ ^ n = 1) (w946805 : ℕ → AddSubgroup X) (hanti : ∀ r, w946805 (r + 1) ≤ w946805 r)
    (htop : w946805 0 = ⊤) (w936621 : ∀ r x, x ∈ w946805 r → σ x ∈ w946805 r)
    (hsep : ∀ x, (∀ r, x ∈ w946805 r) → x = 0)
    (hcomp : ∀ y : ℕ → X, (∀ r, y r ∈ w946805 r) →
      ∃ s, ∀ r, s - ∑ i ∈ Finset.range r, y i ∈ w946805 r)
    (w586492 : ∀ r x, x ∈ w946805 r → σ x - x ∈ w946805 (r + 1) → ∃ y ∈ w946805 r, x - w917488 σ n y ∈ w946805 (r + 1))
    (g1 : ∀ r x, x ∈ w946805 r → w917488 σ n x ∈ w946805 (r + 1) →
      ∃ y ∈ w946805 r, x - (y - σ y) ∈ w946805 (r + 1)) :
    Nat.card (v019152 σ n) = 1 ∧ Nat.card (w881043 σ n) = 1 := by
  have w945698 : ∀ r y, y ∈ w946805 r → w917488 σ n y ∈ w946805 r := w082476 σ n w946805 w936621
  constructor
  · have key : ∀ z : (1 - σ).ker, (z : X) ∈ (w917488 σ n).range := by
      intro z
      obtain ⟨s, hs⟩ := w010653 w946805 (w917488 σ n) (1 - σ).ker w945698
        (fun y => w179303 σ n hσ (AddMonoidHom.mem_range.mpr ⟨y, rfl⟩)) hsep hcomp
        (fun r w hw hwK => w586492 r w hw (by
          have h1 : w - σ w = 0 := AddMonoidHom.mem_ker.mp hwK
          have h2 : σ w - w = 0 := by rw [← neg_sub, h1, neg_zero]
          rw [h2]; exact zero_mem _)) htop z z.2
      exact AddMonoidHom.mem_range.mpr ⟨s, hs⟩
    have hz : ∀ q : v019152 σ n, q = 0 := by
      intro q
      refine QuotientAddGroup.induction_on (C := fun q => q = (0 : v019152 σ n)) q ?_
      intro z
      exact (QuotientAddGroup.eq_zero_iff z).mpr (AddSubgroup.mem_addSubgroupOf.mpr (key z))
    have : Subsingleton (v019152 σ n) := ⟨fun a b => (hz a).trans (hz b).symm⟩
    exact Nat.card_of_subsingleton (0 : v019152 σ n)
  · have hDf : ∀ r y, y ∈ w946805 r → (1 - σ) y ∈ w946805 r := by
      intro r y hy
      show y - σ y ∈ w946805 r
      exact (w946805 r).sub_mem hy (w936621 r y hy)
    have key : ∀ z : (w917488 σ n).ker, (z : X) ∈ (1 - σ).range := by
      intro z
      obtain ⟨s, hs⟩ := w010653 w946805 (1 - σ) (w917488 σ n).ker hDf
        (fun y => w391202 σ n hσ (AddMonoidHom.mem_range.mpr ⟨y, rfl⟩)) hsep hcomp
        (fun r w hw hwK => g1 r w hw (by
          have h1 : w917488 σ n w = 0 := AddMonoidHom.mem_ker.mp hwK
          rw [h1]; exact zero_mem _))
        htop z z.2
      exact AddMonoidHom.mem_range.mpr ⟨s, hs⟩
    have hz : ∀ q : w881043 σ n, q = 0 := by
      intro q
      refine QuotientAddGroup.induction_on (C := fun q => q = (0 : w881043 σ n)) q ?_
      intro z
      exact (QuotientAddGroup.eq_zero_iff z).mpr (AddSubgroup.mem_addSubgroupOf.mpr (key z))
    have : Subsingleton (w881043 σ n) := ⟨fun a b => (hz a).trans (hz b).symm⟩
    exact Nat.card_of_subsingleton (0 : w881043 σ n)

end v349236

end w836705

end w507089

end v648205
