module
public import P.M39135

@[expose] public section

noncomputable section
namespace w387988.w610544
open Finset

section Order
variable {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) {x y : K}

theorem v232594 (hx : x ≠ 0) (hy : y ≠ 0) : v121985 v (x * y) = v121985 v x + v121985 v y := by
  rw [v121985, v121985, v121985, map_mul, WithZero.log_mul (v.ne_zero_iff.2 hx) (v.ne_zero_iff.2 hy), neg_add]

theorem w926864 (x : K) : v121985 v x⁻¹ = -v121985 v x := by rw [v121985, v121985, map_inv₀, WithZero.log_inv]

theorem w620740 (hx : x ≠ 0) (hy : y ≠ 0) : v121985 v (x / y) = v121985 v x - v121985 v y := by
  rw [div_eq_mul_inv, v232594 v hx (inv_ne_zero hy), w926864, sub_eq_add_neg]

theorem v755959 (x : K) : v121985 v (-x) = v121985 v x := by rw [v121985, v121985, v.map_neg]

theorem w373073 (hx : x ≠ 0) (m : ℤ) : m ≤ v121985 v x ↔ v x ≤ WithZero.exp (-m) := by
  rw [v121985, le_neg, WithZero.log_le_iff_le_exp (v.ne_zero_iff.2 hx)]

theorem w638470 (hx : x ≠ 0) : v121985 v x = 0 ↔ v x = 1 := by
  rw [v121985, neg_eq_zero]
  refine ⟨fun h => ?_, fun h => by rw [h, WithZero.log_one]⟩
  rw [← WithZero.exp_log (v.ne_zero_iff.2 hx), h, WithZero.exp_zero]

theorem w288425 {ι : Type} {s : Finset ι} {z : ι → K} {m : ℤ} (h : ∀ i ∈ s, z i ≠ 0 → m ≤ v121985 v (z i))
    (hs : ∑ i ∈ s, z i ≠ 0) : m ≤ v121985 v (∑ i ∈ s, z i) := by
  refine (w373073 v hs m).2 (v.map_sum_le fun i hi => ?_)
  by_cases hz : z i = 0
  · simp [hz]
  · exact (w373073 v hz m).1 (h i hi hz)

theorem w762136 (hx : x ≠ 0) (hy : y ≠ 0) (h : v121985 v x < v121985 v y) : x + y ≠ 0 ∧ v121985 v (x + y) = v121985 v x := by
  have w573381 : v y < v x := by
    rw [v121985, v121985, neg_lt_neg_iff] at h
    exact (WithZero.log_lt_log (v.ne_zero_iff.2 hy) (v.ne_zero_iff.2 hx)).1 h
  have := v.map_add_eq_of_lt_left w573381
  exact ⟨v.ne_zero_iff.1 (this ▸ v.ne_zero_iff.2 hx), by rw [v121985, v121985, this]⟩

theorem w383884 (t t' : K) : 0 ≤ w161648 v t t' := le_max_left _ _

end Order

namespace v421866
variable {K : Type} [Field K] (X : v421866 K) {u u' u'' : K}

theorem v915263 (h : u ∈ X.Γ) : u ≠ 0 := left_ne_zero_of_mul_eq_one (X.w778560 u h)

theorem w462109 (h : u ∈ X.Γ) : X.w199037 u = u⁻¹ := eq_inv_of_mul_eq_one_right (X.w778560 u h)

theorem w065116 (u : K) : 0 ≤ X.size u :=
  sum_nonneg fun p _ => mul_nonneg (Int.cast_nonneg (abs_nonneg _)) (X.w_nonneg p)

theorem w396815 (h : u ≠ 0) (h' : u' ≠ 0) :
    X.size (u / u') = ∑ p, (|v121985 (X.val p) u - v121985 (X.val p) u'| : ℤ) * X.w p := by
  simp only [size, w620740 _ h h']

theorem w828857 (h : u ≠ 0) (h' : u' ≠ 0) : X.size (u / u') = X.size (u' / u) := by
  simp only [X.w396815 h h', X.w396815 h' h, abs_sub_comm]

theorem w143255 (h : u ≠ 0) (h' : u' ≠ 0) (h'' : u'' ≠ 0) :
    X.size (u / u'') ≤ X.size (u / u') + X.size (u' / u'') := by
  rw [X.w396815 h h'', X.w396815 h h', X.w396815 h' h'', ← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  rw [← add_mul, ← Int.cast_add]
  exact mul_le_mul_of_nonneg_right (Int.cast_le.2 (abs_sub_le _ _ _)) (X.w_nonneg p)

theorem w474796 {ι : Type} [Fintype ι] (z : ι → K) (i : ι) : X.size (z i) ≤ X.v563674 z :=
  single_le_sum (f := fun i => X.size (z i)) (fun _ _ => X.w065116 _) (mem_univ i)

end v421866

section Weights
variable {K ι : Type} [Fintype ι] {b : ι → K → ℝ}

theorem w780473 (b : ι → K → ℝ) (Y : Finset K) : 0 ≤ v333875 b Y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem w318289 (b : ι → K → ℝ) (Y : Finset K) : v333875 b Y = ∑ u ∈ Y, ∑ i, b i u ^ 2 := sum_comm

theorem v056680.w754256 {A : Finset K} (h : v056680 A b) : v333875 b A ≤ Fintype.card ι := by
  simpa [v333875] using sum_le_card_nsmul univ (fun i => v296260 (b i) A) 1 fun i _ => (h i).2

theorem w627038 {κ : Type} (hb : ∀ i u, 0 ≤ b i u) {Z : Finset (ι → K)} (s : Finset κ)
    (W : κ → Finset (ι → K)) (h : ∀ z ∈ Z, ∃ k ∈ s, z ∈ W k) : v668546 b Z ≤ ∑ k ∈ s, v668546 b (W k) := by
  classical
  have hp : ∀ z : ι → K, 0 ≤ ∏ i, b i (z i) := fun z => prod_nonneg fun i _ => hb i _
  calc v668546 b Z ≤ ∑ z ∈ Z, ∑ k ∈ s, if z ∈ W k then ∏ i, b i (z i) else 0 := by
        refine sum_le_sum fun z hz => ?_
        obtain ⟨k, hk, hz⟩ := h z hz
        refine le_trans (le_of_eq ?_) (single_le_sum (f := fun k => if z ∈ W k then ∏ i, b i (z i) else 0)
          (fun k _ => by split_ifs; exacts [hp z, le_rfl]) hk)
        simp only [hz, ite_true]
    _ ≤ ∑ k ∈ s, v668546 b (W k) := by
        rw [sum_comm]
        refine sum_le_sum fun k _ => ?_
        rw [← sum_filter]
        exact sum_le_sum_of_subset_of_nonneg (fun z hz => (mem_filter.1 hz).2) fun z _ _ => hp z

end Weights

end w387988.w610544
