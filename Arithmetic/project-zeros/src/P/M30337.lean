module

public import P.M39422
public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Algebra.Order.Floor.Semifield

@[expose] public section

namespace w920300.w124839

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

theorem w273486 (f g : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun x => f x + g x) s ≤ eVariationOn f s + eVariationOn g s := by
  apply iSup_le
  rintro ⟨n, ⟨u, hu, us⟩⟩
  calc ∑ i ∈ Finset.range n, edist (f (u (i + 1)) + g (u (i + 1))) (f (u i) + g (u i))
      ≤ ∑ i ∈ Finset.range n, (edist (f (u (i + 1))) (f (u i)) +
          edist (g (u (i + 1))) (g (u i))) := by
        gcongr with i hi
        exact edist_add_add_le _ _ _ _
    _ = ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) +
          ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i)) := Finset.sum_add_distrib
    _ ≤ eVariationOn f s + eVariationOn g s :=
        add_le_add (eVariationOn.sum_le hu us) (eVariationOn.sum_le hu us)

theorem w848930 (f g : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun x => f x - g x) s ≤ eVariationOn f s + eVariationOn g s := by
  apply iSup_le
  rintro ⟨n, ⟨u, hu, us⟩⟩
  calc ∑ i ∈ Finset.range n, edist (f (u (i + 1)) - g (u (i + 1))) (f (u i) - g (u i))
      ≤ ∑ i ∈ Finset.range n, (edist (f (u (i + 1))) (f (u i)) +
          edist (g (u (i + 1))) (g (u i))) := by
        gcongr with i hi
        rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
        exact ENNReal.ofReal_le_ofReal (dist_sub_sub_le _ _ _ _)
    _ = ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) +
          ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i)) := Finset.sum_add_distrib
    _ ≤ eVariationOn f s + eVariationOn g s :=
        add_le_add (eVariationOn.sum_le hu us) (eVariationOn.sum_le hu us)

theorem w194040 (c : ℝ) (f : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun x => c * f x) s ≤ ENNReal.ofReal |c| * eVariationOn f s := by
  apply iSup_le
  rintro ⟨n, ⟨u, hu, us⟩⟩
  calc ∑ i ∈ Finset.range n, edist (c * f (u (i + 1))) (c * f (u i))
      = ∑ i ∈ Finset.range n, ENNReal.ofReal |c| * edist (f (u (i + 1))) (f (u i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
          ENNReal.ofReal_mul (abs_nonneg _)]
    _ = ENNReal.ofReal |c| * ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ ENNReal.ofReal |c| * eVariationOn f s := by
        gcongr
        exact eVariationOn.sum_le hu us

theorem w970332 {ι : Type*} (t : Finset ι) (f : ι → ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun x => ∑ i ∈ t, f i x) s ≤ ∑ i ∈ t, eVariationOn (f i) s := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact le_of_eq (eVariationOn.constant_on
      (Set.subsingleton_singleton.anti (Set.image_subset_iff.2 fun x _ => Set.mem_singleton (0 : ℝ))))
  | insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    exact (w273486 (f j) (fun x => ∑ i ∈ t, f i x) s).trans (add_le_add le_rfl ih)

theorem w018213 {c a b T : ℝ} (hc : 0 ≤ c) (hab : a ≤ b) :
    eVariationOn (fun u => if a ≤ u ∧ u < b then c else 0) (Set.Icc 0 T) ≤
      ENNReal.ofReal (2 * c) := by
  have hsplit : (fun u : ℝ => if a ≤ u ∧ u < b then c else 0) =
      fun u => (if a ≤ u then c else 0) - (if b ≤ u then c else 0) := by
    funext u
    by_cases h1 : a ≤ u <;> by_cases h2 : b ≤ u <;> simp [h1, h2] <;> linarith
  have hmono : ∀ d : ℝ, eVariationOn (fun u : ℝ => if d ≤ u then c else 0) (Set.Icc 0 T) ≤
      ENNReal.ofReal c := by
    intro d
    rcases lt_or_ge T 0 with hT | hT
    · rw [Set.Icc_eq_empty (not_le.mpr hT), eVariationOn.subsingleton _ Set.subsingleton_empty]
      exact zero_le
    have hm : MonotoneOn (fun u : ℝ => if d ≤ u then c else 0) (Set.Icc 0 T) := by
      intro x _ y _ hxy
      by_cases hx : d ≤ x
      · have hy : d ≤ y := hx.trans hxy
        simp [hx, hy]
      · by_cases hy : d ≤ y <;> simp [hx, hy, hc]
    have h := hm.eVariationOn_eq (a := 0) (b := T) ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩
    rw [Set.inter_self] at h
    rw [h]
    apply ENNReal.ofReal_le_ofReal
    by_cases h0 : d ≤ 0 <;> by_cases hT' : d ≤ T <;> simp [h0, hT', hc]
  rw [hsplit]
  refine (w848930 _ _ _).trans ?_
  rw [show (2 : ℝ) * c = c + c by ring, ENNReal.ofReal_add hc hc]
  exact add_le_add (hmono a) (hmono b)

theorem w273435 (sh : G → ℕ → ℝ) (K0 : ℕ) (T c : ℝ) (f : G → ℝ → ℝ) :
    w417772 sh K0 T (fun τ u => c * f τ u) = c ^ 2 * w417772 sh K0 T f := by
  simp only [w417772, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun c' _ => ?_
  refine Finset.sum_congr rfl fun τ _ => ?_
  have h : (∫ u in (0 : ℝ)..T, c * f τ (u - j * Real.log p) * (c * f (c' ^ j * τ) u) *
      Real.exp (-u)) = c ^ 2 * ∫ u in (0 : ℝ)..T, f τ (u - j * Real.log p) *
        f (c' ^ j * τ) u * Real.exp (-u) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext u
    ring
  rw [h]
  ring

theorem w244093 (T c : ℝ) (f : G → ℝ → ℝ) :
    w917169 T (fun τ u => c * f τ u) = c * w917169 T f := by
  simp only [w917169, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext u
  ring

theorem w159767 (T c : ℝ) (f : G → ℝ → ℝ) :
    v296260 T (fun τ u => c * f τ u) = c * v296260 T f := by
  simp only [v296260, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← intervalIntegral.integral_const_mul]

theorem w613527 {m r : ℕ} (hm : 0 < m) {x : ℝ} (h1 : (r : ℝ) * (1 / m) ≤ x)
    (h2 : x < ((r : ℝ) + 1) * (1 / m)) : ⌊x⌋₊ = ⌊(r : ℝ) * (1 / m)⌋₊ := by
  have w670618 : (0 : ℝ) < m := by exact_mod_cast hm
  have hq : ⌊(r : ℝ) * (1 / m)⌋₊ = r / m := by
    rw [mul_one_div]
    exact Nat.floor_div_eq_div r m
  rw [hq]
  have hx0 : 0 ≤ x := le_trans (by positivity) h1
  rw [Nat.floor_eq_iff hx0]
  constructor
  · refine le_trans ?_ h1
    rw [mul_one_div, le_div_iff₀ w670618]
    exact_mod_cast Nat.div_mul_le_self r m
  · refine lt_of_lt_of_le h2 ?_
    rw [mul_one_div, div_le_iff₀ w670618]
    have := Nat.lt_mul_div_succ r hm
    have h' : r + 1 ≤ (r / m + 1) * m := by rw [mul_comm]; omega
    exact_mod_cast h'

end w920300.w124839
