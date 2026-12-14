module
public import P.M18644
public import P.M92575

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w047857.w702770

open w357961 w357961.w080701 w357961.w560388 w903466

variable {p m : ℕ} [Fact p.Prime] {Ω : w322504.{0} (w702044 p)} {κ : ℝ} (X : w248723 m Ω κ)

theorem w411955 (k k' : ℕ →₀ ℤ) : w357961.w560388.v957874 (k + k') = w357961.w560388.v957874 k + w357961.w560388.v957874 k' := by
  funext x
  unfold w357961.w560388.v957874
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ c₁ c₂ => by push_cast; ring)]
  rfl

theorem w505399 (k : ℕ →₀ ℤ) : (X.v945348 k).up = X.C.w499190 ((X.w486091 k).mem.toLp (w357961.w560388.v957874 k)) := rfl

theorem w472317 (k k' : ℕ →₀ ℤ) : (X.v945348 (k + k')).up = (X.v945348 k).up ⊞₂ (X.v945348 k').up := by
  rw [w505399, w505399, w505399, ← X.C.w246466, ← MemLp.toLp_add]
  congr 1
  exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x => congrFun (w411955 k k') x)

theorem w455806 : (X.v945348 0).up = 0 := by
  have h0 : w357961.w560388.v957874 (0 : ℕ →₀ ℤ) = 0 := by
    funext x
    unfold w357961.w560388.v957874
    exact Finsupp.sum_zero_index
  have hm : MemLp (0 : (ℕ → ℝ) → ℝ) 2 X.C.ν := h0 ▸ (X.w486091 0).mem
  rw [w505399, MemLp.toLp_congr _ hm (Filter.Eventually.of_forall fun x => congrFun h0 x), MemLp.toLp_zero,
    X.C.w020489]

theorem w260539 (l n : ℕ) :
    (X.v945348 (Finsupp.single l (n : ℤ))).up = (n : ℝ≥0) • X.ζ (v657442 (v663444 l : w617383 p m)) := by
  have w745081 : w357961.w560388.v957874 (Finsupp.single l (n : ℤ)) =
      ((n : ℝ≥0) : ℝ) • w357961.w560388.v957874 (Finsupp.single l 1) := by
    funext x
    unfold w357961.w560388.v957874
    simp [Finsupp.sum_single_index]
  rw [w505399, MemLp.toLp_congr _ ((X.w486091 (Finsupp.single l 1)).mem.const_smul ((n : ℝ≥0) : ℝ))
    (Filter.Eventually.of_forall fun x => congrFun w745081 x),
    MemLp.toLp_const_smul _ (X.w486091 (Finsupp.single l 1)).mem, X.C.w308769, ← w505399,
    show X.v945348 (Finsupp.single l 1) = X.w110838 l from rfl, X.w778701]

theorem w066176 {k : ℕ →₀ ℤ} (hk : ∀ l, 0 ≤ k l) :
    (X.v945348 k).up = w381257 k.support fun l => ((k l).toNat : ℝ≥0) • X.ζ (v657442 (v663444 l : w617383 p m)) := by
  have hL : ∀ L : List ℕ, (X.v945348 (L.map fun l => Finsupp.single l (k l)).sum).up =
      (L.map fun l => ((k l).toNat : ℝ≥0) • X.ζ (v657442 (v663444 l : w617383 p m))).foldr (· ⊞₂ ·) 0 := by
    intro L
    induction L with
    | nil =>
      simp only [List.map_nil, List.sum_nil, List.foldr_nil]
      exact w455806 X
    | cons l L ih =>
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      rw [w472317, ih]
      congr 1
      have hs : Finsupp.single l (k l) = Finsupp.single l (((k l).toNat : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg (hk l)]
      rw [hs, w260539]
  have hk' : k = (k.support.toList.map fun l => Finsupp.single l (k l)).sum := by
    rw [Finset.sum_map_toList]
    exact (Finsupp.sum_single k).symm
  unfold w381257
  conv_lhs => rw [hk']
  exact hL _

end w920300.w047857.w702770
