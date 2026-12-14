import Mathlib

namespace w439130.w772194.w438592.w564264.w626297

open Polynomial

private theorem w459463 (m : Multiset ℂ) (f : ℂ → ℂ) {B : ℝ} (h0 : 0 ≤ B)
    (hB : ∀ u ∈ m, ‖f u‖ ≤ B) : ‖(m.map f).prod‖ ≤ B ^ Multiset.card m := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ, norm_mul]
    have ha := hB a (Multiset.mem_cons_self a m)
    have hm := ih fun u hu => hB u (Multiset.mem_cons_of_mem hu)
    calc ‖f a‖ * ‖(m.map f).prod‖ ≤ B * B ^ Multiset.card m := mul_le_mul ha hm (norm_nonneg _) h0
      _ = B ^ Multiset.card m * B := by ring

private theorem w240684 (m : Multiset ℂ) (f : ℂ → ℂ) {ρ : ℝ} (h0 : 0 ≤ ρ)
    (hB : ∀ u ∈ m, ρ ≤ ‖f u‖) : ρ ^ Multiset.card m ≤ ‖(m.map f).prod‖ := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ, norm_mul]
    have ha := hB a (Multiset.mem_cons_self a m)
    have hm := ih fun u hu => hB u (Multiset.mem_cons_of_mem hu)
    calc ρ ^ Multiset.card m * ρ = ρ * ρ ^ Multiset.card m := by ring
      _ ≤ ‖f a‖ * ‖(m.map f).prod‖ := mul_le_mul ha hm (pow_nonneg h0 _) (norm_nonneg _)

private theorem w630455 {p : ℂ[X]} (hp : p.Monic) : (p.roots.map fun a => X - C a).prod = p :=
  prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp IsAlgClosed.card_roots_eq_natDegree

private theorem w455369 {p : ℂ[X]} (hp : p.Monic) (s : ℂ) :
    p.eval s = (p.roots.map fun a => s - a).prod := by
  conv_lhs => rw [← w630455 hp]
  rw [eval_multiset_prod, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun a _ => by simp

theorem w820374 {p : ℂ[X]} (hp : p.Monic) {R : ℝ} (hR : ∀ u ∈ p.roots, ‖u‖ ≤ R)
    {t : ℂ} (ht : t ∈ p.roots) (s : ℂ) :
    ‖p.eval s‖ ≤ ‖s - t‖ * (‖s‖ + R) ^ (p.natDegree - 1) := by
  classical
  have w221876 : 0 ≤ ‖s‖ + R := add_nonneg (norm_nonneg _) ((norm_nonneg t).trans (hR t ht))
  rw [w455369 hp, ← Multiset.prod_map_erase ht, norm_mul]
  have hcard : Multiset.card (p.roots.erase t) = p.natDegree - 1 := by
    rw [Multiset.card_erase_of_mem ht, IsAlgClosed.card_roots_eq_natDegree, Nat.pred_eq_sub_one]
  rw [← hcard]
  refine mul_le_mul_of_nonneg_left (w459463 _ _ w221876 fun u hu => ?_) (norm_nonneg _)
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (hR u (Multiset.mem_of_mem_erase hu)))

theorem w373065 {p : ℂ[X]} (hp : p.Monic) {R : ℝ} (hR : ∀ u ∈ p.roots, ‖u‖ ≤ R)
    {t t' : ℂ} (ht : t ∈ p.roots) (ht' : t' ∈ p.roots) (w713276 : t ≠ t') :
    ‖p.derivative.eval t‖ ≤ ‖t - t'‖ * (2 * R) ^ (p.natDegree - 2) := by
  classical
  have w221876 : 0 ≤ 2 * R := by have := (norm_nonneg t).trans (hR t ht); linarith
  have hd : p.derivative.eval t = ((p.roots.erase t).map fun a => t - a).prod := by
    conv_lhs => rw [← w630455 hp]
    exact eval_multiset_prod_X_sub_C_derivative ht
  have w025873 : t' ∈ p.roots.erase t := (Multiset.mem_erase_of_ne (Ne.symm w713276)).2 ht'
  rw [hd, ← Multiset.prod_map_erase w025873, norm_mul]
  have hcard : Multiset.card ((p.roots.erase t).erase t') = p.natDegree - 2 := by
    rw [Multiset.card_erase_of_mem w025873, Multiset.card_erase_of_mem ht,
      IsAlgClosed.card_roots_eq_natDegree]
    simp only [Nat.pred_eq_sub_one]
    omega
  rw [← hcard]
  refine mul_le_mul_of_nonneg_left (w459463 _ _ w221876 fun u hu => ?_) (norm_nonneg _)
  have hu' : u ∈ p.roots := Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hu)
  calc ‖t - u‖ ≤ ‖t‖ + ‖u‖ := norm_sub_le _ _
    _ ≤ R + R := add_le_add (hR t ht) (hR u hu')
    _ = 2 * R := by ring

theorem w964652 {p : ℂ[X]} (hp : p.Monic) {ρ : ℝ} (hρ : 0 < ρ) {s : ℂ}
    (hs : ‖p.eval s‖ < ρ ^ p.natDegree) : ∃ t ∈ p.roots, ‖s - t‖ < ρ := by
  by_contra h
  simp only [not_exists, not_and, not_lt] at h
  have := w240684 p.roots (fun a => s - a) hρ.le h
  rw [IsAlgClosed.card_roots_eq_natDegree, ← w455369 hp] at this
  linarith

theorem w606604 {p : ℂ[X]} (hp : p.Monic) {t : ℂ} (ht : p.IsRoot t) :
    ‖t‖ ≤ 1 + ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ := by
  have hS : 0 ≤ ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases h1 : ‖t‖ ≤ 1
  · linarith
  replace h1 := not_le.1 h1
  have hd : p.natDegree ≠ 0 := by
    intro h0
    replace h0 := eq_one_of_monic_natDegree_zero hp h0
    have : p.eval t = 0 := ht
    rw [h0, eval_one] at this
    exact one_ne_zero this
  have heval : p.eval t = 0 := ht
  rw [eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul] at heval
  have w462571 : t ^ p.natDegree = -∑ i ∈ Finset.range p.natDegree, p.coeff i * t ^ i := by
    linear_combination heval
  have hb : ‖t‖ ^ p.natDegree ≤
      (∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖) * ‖t‖ ^ (p.natDegree - 1) := by
    calc ‖t‖ ^ p.natDegree = ‖t ^ p.natDegree‖ := (norm_pow _ _).symm
      _ = ‖∑ i ∈ Finset.range p.natDegree, p.coeff i * t ^ i‖ := by rw [w462571, norm_neg]
      _ ≤ ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ * ‖t‖ ^ (p.natDegree - 1) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
          rw [norm_mul, norm_pow]
          have hi' := Finset.mem_range.1 hi
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1.le (by omega)) (norm_nonneg _)
      _ = _ := by rw [Finset.sum_mul]
  have hsplit : ‖t‖ ^ p.natDegree = ‖t‖ * ‖t‖ ^ (p.natDegree - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hpos : 0 < ‖t‖ ^ (p.natDegree - 1) := pow_pos (by linarith) _
  rw [hsplit] at hb
  have := le_of_mul_le_mul_right hb hpos
  linarith

end w439130.w772194.w438592.w564264.w626297
