module
public import Q.M32042

@[expose] public section

noncomputable section
namespace w548559
open MvPolynomial
open scoped Polynomial ENNReal

namespace w137641

lemma w211542 (x : ℝ≥0∞) (d : ℕ) :
    ∑' s : ℕ, (if d ≤ s then x ^ s else 0) = x ^ d * (1 - x)⁻¹ := by
  set g : ℕ → ℝ≥0∞ := fun s => if d ≤ s then x ^ s else 0 with hg
  rw [← (ENNReal.summable (f := fun n => g (n + d))).sum_add_tsum_nat_add',
    Finset.sum_eq_zero fun i hi => by
      simp only [hg, Finset.mem_range] at hi ⊢
      exact if_neg (by omega),
    zero_add, ← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun n => by
    simp only [hg, if_pos (Nat.le_add_left d n), pow_add, mul_comm]
open Classical in
lemma v233583 {A : Type*} (σ : A → ℕ) (x : ℝ≥0∞) :
    ∑' s : ℕ, x ^ s * ∑' a, (if σ a ≤ s then (1:ℝ≥0∞) else 0) = (1 - x)⁻¹ * ∑' a, x ^ σ a := by
  simp_rw [← ENNReal.tsum_mul_left, mul_ite, mul_one, mul_zero]
  rw [ENNReal.tsum_comm]
  simp_rw [w211542]
  rw [ENNReal.tsum_mul_right, mul_comm, ENNReal.tsum_mul_left]

private lemma w760286 {B : Type*} (τ : B → ℕ) (s : ℕ) :
    ∑' b, (if τ b ≤ s then (1:ℝ≥0∞) else 0) = (({b | τ b ≤ s} : Set B).encard : ℝ≥0∞) := by
  rw [← ENNReal.tsum_set_one, tsum_subtype {b | τ b ≤ s} fun _ => (1:ℝ≥0∞)]
  exact tsum_congr fun b => by simp [Set.indicator_apply]
end w137641

theorem w701961 {A C k : Type*} [Field k] (σ : A → ℕ) (w499190 : C → ℕ) {x : ℝ≥0∞} (hx0 : 0 < x)
    (hx : x < 1) (h : ∑' c, x ^ w499190 c < ∑' a, x ^ σ a) (M : C → A → k)
    (hM : ∀ c a, M c a ≠ 0 → w499190 c ≤ σ a) :
    ∃ u : A →₀ k, u ≠ 0 ∧ ∀ c, (u.sum fun a t => t * M c a) = 0 := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : ℕ, ∑' c, (if w499190 c ≤ s then (1:ℝ≥0∞) else 0)
      < ∑' a, (if σ a ≤ s then (1:ℝ≥0∞) else 0) := by
    by_contra w713276
    push_neg at w713276
    have h1 := ENNReal.tsum_le_tsum fun s => mul_le_mul' (le_refl (x ^ s)) (w713276 s)
    rw [w137641.v233583, w137641.v233583, ENNReal.mul_le_mul_iff_right (by simp)
      (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hx).ne')] at h1
    exact h1.not_gt h
  rw [w137641.w760286, w137641.w760286, ENat.toENNReal_lt] at hs
  have hSC : ({c | w499190 c ≤ s} : Set C).Finite := Set.encard_lt_top_iff.1 (hs.trans_le le_top)
  set FC := hSC.toFinset
  rw [hSC.encard_eq_coe_toFinset_card] at hs
  obtain ⟨T, w146135, hT⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hs)
  have w286934 : T.Finite := Set.finite_of_encard_eq_coe (k := FC.card + 1) (by rw [hT]; push_cast; rfl)
  set w747705 := w286934.toFinset
  have hcard : w747705.card = FC.card + 1 := by
    have := w286934.encard_eq_coe_toFinset_card
    rw [hT] at this
    exact_mod_cast this.symm
  let L : (w747705 →₀ k) →ₗ[k] (FC → k) :=
    Finsupp.linearCombination k (fun a : w747705 => fun c : FC => M c.1 a.1)
  have w441061 : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_finsupp_self, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
      Fintype.card_coe, hcard]
    omega)
  obtain ⟨v, w573381, w961853⟩ := (Submodule.ne_bot_iff _).1 w441061
  refine ⟨Finsupp.mapDomain Subtype.val v, fun h => w961853 ?_, fun c => ?_⟩
  · exact Finsupp.mapDomain_injective Subtype.val_injective (by rw [h, Finsupp.mapDomain_zero])
  rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  by_cases hc : c ∈ FC
  · have := congrFun (LinearMap.mem_ker.1 w573381) ⟨c, hc⟩
    simpa [L, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply] using this
  · simp only [Finsupp.sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    have ha : σ a.1 ≤ s := w146135 (w286934.mem_toFinset.1 a.2)
    have w646646 : M c a.1 = 0 := by
      by_contra w713276
      exact hc (hSC.mem_toFinset.2 ((hM c a.1 w713276).trans ha))
    simp [w646646]
end w548559
