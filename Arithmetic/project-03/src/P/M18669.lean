module
public import P.M67458

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open ComplexConjugate

private def w109196 {n : ℕ} (c y : Fin n → ℂ) (w : ℂ) : ℂ :=
  ∑ s, if y s = w then c s else 0

private theorem w323911 (W : Finset ℂ) :
    ∀ a : ℂ → ℂ, (∀ m : ℕ, ∑ w ∈ W, a w * w ^ m = 0) → ∀ w ∈ W, a w = 0 := by
  classical
  induction W using Finset.induction_on with
  | empty => simp
  | insert w₀ S hw₀ ih =>
    intro a ha
    have hb : ∀ w ∈ S, a w * (w - w₀) = 0 := by
      refine ih (fun w => a w * (w - w₀)) (fun m => ?_)
      have h1 := ha (m + 1)
      have h0 := ha m
      rw [Finset.sum_insert hw₀] at h1 h0
      have hsplit : ∑ w ∈ S, a w * (w - w₀) * w ^ m =
          ∑ w ∈ S, a w * w ^ (m + 1) - w₀ * ∑ w ∈ S, a w * w ^ m := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun w _ => by ring
      rw [hsplit]
      linear_combination h1 - w₀ * h0
    have hS : ∀ w ∈ S, a w = 0 := fun w hw =>
      (mul_eq_zero.mp (hb w hw)).resolve_right (sub_ne_zero.mpr fun h => hw₀ (h ▸ hw))
    have h0 := ha 0
    rw [Finset.sum_insert hw₀, Finset.sum_eq_zero fun w hw => by rw [hS w hw, zero_mul]] at h0
    simp only [pow_zero, mul_one, add_zero] at h0
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact h0
    · exact hS w hw

private theorem w827664 {n : ℕ} (c y : Fin n → ℂ) (W : Finset ℂ)
    (hW : ∀ s, y s ∈ W) (m : ℕ) :
    ∑ s, c s * y s ^ m = ∑ w ∈ W, w109196 c y w * w ^ m := by
  classical
  unfold w109196
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_ite_eq]
  simp [hW s]

private theorem w243606 {n : ℕ} (P : ℂ → Prop) [DecidablePred P] (c y : Fin n → ℂ)
    (w : ℂ) :
    w109196 (fun s => if P (y s) then c s else 0) y w = if P w then w109196 c y w else 0 := by
  unfold w109196
  split_ifs with hw
  · exact Finset.sum_congr rfl fun s _ => by by_cases h : y s = w <;> simp [h, hw]
  · exact Finset.sum_eq_zero fun s _ => by by_cases h : y s = w <;> simp [h, hw]

theorem w471566 : w944254 := by
  classical
  intro n e z _ w688553 R m
  set W : Finset ℂ := Finset.univ.image z ∪ Finset.univ.image (fun s => conj (z s))
  have w925840 : ∀ s, z s ∈ W := fun s =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ s))
  have w673740 : ∀ s, conj (z s) ∈ W := fun s =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem (fun s => conj (z s)) (Finset.mem_univ s))
  have hconj : ∀ k : ℕ, ∑ s, conj (e s) * conj (z s) ^ k = w389621 e z k := by
    intro k
    rw [← Complex.conj_eq_iff_im.mpr (w688553 k)]
    simp only [w389621, map_sum, map_mul, map_pow]
  have hAB : ∀ w ∈ W,
      w109196 e z w = w109196 (fun s => conj (e s)) (fun s => conj (z s)) w := by
    have h := w323911 W
      (fun w => w109196 e z w - w109196 (fun s => conj (e s)) (fun s => conj (z s)) w)
      (fun k => by
        simp only [sub_mul, Finset.sum_sub_distrib]
        rw [← w827664 _ _ W w925840, ← w827664 _ _ W w673740, hconj,
          w389621, sub_self])
    exact fun w hw => sub_eq_zero.mp (h w hw)
  have hL : w429092 e z R m =
      ∑ w ∈ W, (if ‖w‖ = R then w109196 e z w else 0) * w ^ m := by
    rw [w429092, Finset.sum_filter]
    rw [show (∑ s, if ‖z s‖ = R then e s * z s ^ m else 0) =
        ∑ s, (if ‖z s‖ = R then e s else 0) * z s ^ m from
      Finset.sum_congr rfl fun s _ => by split_ifs <;> simp]
    rw [w827664 _ _ W w925840]
    exact Finset.sum_congr rfl fun w _ => by rw [w243606 (fun w => ‖w‖ = R)]
  have hR : conj (w429092 e z R m) = ∑ w ∈ W,
      (if ‖w‖ = R then w109196 (fun s => conj (e s)) (fun s => conj (z s)) w else 0) *
        w ^ m := by
    rw [w429092, Finset.sum_filter, map_sum]
    rw [show (∑ s, conj (if ‖z s‖ = R then e s * z s ^ m else 0)) =
        ∑ s, (if ‖conj (z s)‖ = R then conj (e s) else 0) * conj (z s) ^ m from
      Finset.sum_congr rfl fun s _ => by split_ifs <;> simp_all]
    rw [w827664 _ _ W w673740]
    exact Finset.sum_congr rfl fun w _ => by rw [w243606 (fun w => ‖w‖ = R)]
  rw [← Complex.conj_eq_iff_im, hR, hL]
  exact Finset.sum_congr rfl fun w hw => by rw [hAB w hw]

end w439130.v447140.v804606
