module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace w932335
variable {Ω α β : Type*} [Fintype Ω]
open Classical in
def v780494 (p : Ω → Prop) : ℝ := (Finset.univ.filter p).card / Fintype.card Ω
open Classical in
def H (Y : Ω → α) : ℝ := ∑ a ∈ Finset.univ.image Y, Real.negMulLog (v780494 fun ω => Y ω = a)
def w589353 (Y : Ω → α) (Z : Ω → β) : ℝ := H (fun ω => (Y ω, Z ω)) - H Z

section w564485

private theorem w360908 (p : Ω → Prop) : 0 ≤ v780494 p := by
  unfold v780494; positivity

private theorem w344807 {p q : Ω → Prop} (h : ∀ ω, p ω → q ω) : v780494 p ≤ v780494 q := by
  classical
  unfold v780494
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card fun ω hω => ?_)) (Nat.cast_nonneg _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
  exact h ω hω

private theorem w151949 (p : Ω → Prop) : v780494 p ≤ 1 := by
  unfold v780494
  exact div_le_one_of_le₀ (Nat.cast_le.2 (Finset.card_le_univ _)) (Nat.cast_nonneg _)

private theorem w248610 (ω : Ω) : (0 : ℝ) < Fintype.card Ω :=
  Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨ω⟩)

private theorem w712618 {p : Ω → Prop} {ω : Ω} (h : p ω) : 0 < v780494 p := by
  unfold v780494
  refine div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨ω, ?_⟩)) (w248610 ω)
  simpa using h

private theorem w994991 (Y : Ω → α) (ω : Ω) : 0 < v780494 fun ω' => Y ω' = Y ω :=
  w712618 (ω := ω) rfl

private theorem w141769 [Nonempty Ω] (p : Ω → Prop) : v780494 (fun ω => ¬ p ω) = 1 - v780494 p := by
  classical
  have hN := (w248610 (Classical.arbitrary Ω)).ne'
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Ω)) p
  rw [Finset.card_univ] at h
  unfold v780494
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hN, ← h, Nat.cast_add, add_comm]
  congr

private theorem w266787 (Y : Ω → α) (p : Ω → Prop) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    ∑ a ∈ s, v780494 (fun ω => Y ω = a ∧ p ω) = v780494 p := by
  classical
  unfold v780494
  rw [← Finset.sum_div, Finset.card_eq_sum_card_fiberwise (f := Y) (t := s) fun ω _ => hs ω, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 2
  ext ω
  simp [and_comm]

private theorem w778833 (Y : Ω → α) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    ∑ a ∈ s, v780494 (fun ω => Y ω = a) ≤ 1 := by
  have h := w266787 Y (fun _ => True) hs
  simp only [and_true] at h
  exact h ▸ w151949 _

private theorem w641032 (Y : Ω → α) (g : α → ℝ) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    (∑ ω, g (Y ω)) / Fintype.card Ω = ∑ a ∈ s, v780494 (fun ω => Y ω = a) * g a := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := Y) (t := s) fun ω _ => hs ω, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => g a) fun ω hω => by rw [(Finset.mem_filter.1 hω).2],
    Finset.sum_const, nsmul_eq_mul, v780494, div_mul_eq_mul_div]

private theorem w560838 (p : Ω → Prop) [DecidablePred p] (x y : ℝ) :
    (∑ ω, if p ω then x else y) / Fintype.card Ω = v780494 p * x + v780494 (fun ω => ¬ p ω) * y := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, add_div, v780494, v780494,
    div_mul_eq_mul_div, div_mul_eq_mul_div]
  congr

private theorem w727818 [Nonempty Ω] (c : ℝ) : (∑ _ω : Ω, c) / Fintype.card Ω = c := by
  have hN := (w248610 (Classical.arbitrary Ω)).ne'
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hN]

private theorem w132437 {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    (∑ ω, f ω) / Fintype.card Ω ≤ (∑ ω, g ω) / Fintype.card Ω :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h ω) (Nat.cast_nonneg _)

private theorem w158933 (Y : Ω → α) :
    H Y = (∑ ω, -Real.log (v780494 fun ω' => Y ω' = Y ω)) / Fintype.card Ω := by
  classical
  rw [w641032 Y (fun a => -Real.log (v780494 fun ω' => Y ω' = a)) (s := Finset.univ.image Y)
    fun ω => Finset.mem_image_of_mem Y (Finset.mem_univ ω), H]
  refine Finset.sum_congr (by congr) fun a _ => ?_
  rw [Real.negMulLog, neg_mul, mul_neg]

private theorem w513129 [IsEmpty Ω] (Y : Ω → α) : H Y = 0 := by
  simp [w158933]

private theorem w055510 [IsEmpty Ω] (Y : Ω → α) (Z : Ω → β) : w589353 Y Z = 0 := by
  simp [w589353, w513129]

private theorem w899499 {Y : Ω → α} {Z : Ω → β} (h : ∀ ω ω', Z ω = Z ω' → Y ω = Y ω') : H Y ≤ H Z := by
  rw [w158933, w158933]
  exact w132437 fun ω => neg_le_neg (Real.log_le_log (w994991 Z ω) (w344807 fun ω' => h ω' ω))

private theorem w042897 (Y : Ω → α) (q : α → ℝ) (hq : ∀ ω, 0 < q (Y ω)) (s : Finset α) (hs : ∀ ω, Y ω ∈ s)
    (h0 : ∀ a ∈ s, 0 ≤ q a) (h1 : ∑ a ∈ s, q a ≤ 1) :
    H Y ≤ (∑ ω, -Real.log (q (Y ω))) / Fintype.card Ω := by
  rcases isEmpty_or_nonempty Ω with w976298 | w976298
  · simp [w513129]
  have w167635 : ∀ ω, -Real.log (v780494 fun ω' => Y ω' = Y ω) ≤
      -Real.log (q (Y ω)) + q (Y ω) / (v780494 fun ω' => Y ω' = Y ω) - 1 := fun ω => by
    have h := Real.log_le_sub_one_of_pos (div_pos (hq ω) (w994991 Y ω))
    rw [Real.log_div (hq ω).ne' (w994991 Y ω).ne'] at h
    linarith
  have w502249 : (∑ ω, q (Y ω) / v780494 fun ω' => Y ω' = Y ω) / Fintype.card Ω ≤ 1 := by
    rw [w641032 Y (fun a => q a / v780494 fun ω' => Y ω' = a) hs]
    refine le_trans (Finset.sum_le_sum fun a ha => ?_) h1
    rw [mul_div_assoc', mul_comm, mul_div_assoc]
    exact mul_le_of_le_one_right (h0 a ha) (div_self_le_one _)
  have h := w132437 w167635
  rw [← w158933, Finset.sum_sub_distrib, Finset.sum_add_distrib, sub_div, add_div, w727818] at h
  linarith

private theorem w768536 (Y : Ω → α) (Z : Ω → β) (r : α → β → ℝ) (hr : ∀ ω, 0 < r (Y ω) (Z ω))
    (s : β → Finset α) (hs : ∀ ω, Y ω ∈ s (Z ω)) (h0 : ∀ a b, 0 ≤ r a b) (h1 : ∀ b, ∑ a ∈ s b, r a b ≤ 1) :
    w589353 Y Z ≤ (∑ ω, -Real.log (r (Y ω) (Z ω))) / Fintype.card Ω := by
  classical
  have w512847 : ∀ ω, Z ω ∈ Finset.univ.image Z := fun ω => Finset.mem_image_of_mem Z (Finset.mem_univ ω)
  let e : (Σ _ : β, α) ↪ α × β := ⟨fun x => (x.2, x.1), by rintro ⟨b, a⟩ ⟨b', a'⟩ ⟨⟩; rfl⟩
  have h := w042897 (fun ω => (Y ω, Z ω)) (fun x => v780494 (fun ω => Z ω = x.2) * r x.1 x.2)
    (fun ω => mul_pos (w994991 Z ω) (hr ω)) (((Finset.univ.image Z).sigma s).map e)
    (fun ω => Finset.mem_map.2 ⟨⟨Z ω, Y ω⟩, Finset.mem_sigma.2 ⟨w512847 ω, hs ω⟩, rfl⟩)
    (fun x _ => mul_nonneg (w360908 _) (h0 _ _)) (by
      rw [Finset.sum_map, Finset.sum_sigma]
      refine le_trans (Finset.sum_le_sum fun b _ => ?_) (w778833 Z w512847)
      change ∑ a ∈ s b, v780494 (fun ω => Z ω = b) * r a b ≤ _
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (w360908 _) (h1 b))
  have hsplit : ∀ ω, -Real.log (v780494 (fun ω' => Z ω' = Z ω) * r (Y ω) (Z ω)) =
      -Real.log (v780494 fun ω' => Z ω' = Z ω) + -Real.log (r (Y ω) (Z ω)) := fun ω => by
    rw [Real.log_mul (w994991 Z ω).ne' (hr ω).ne', neg_add]
  simp only [hsplit] at h
  rw [Finset.sum_add_distrib, add_div, ← w158933] at h
  rw [w589353]
  linarith

private theorem w650191 (Y : Ω → α) (Z : Ω → β) (f : β → α) (s : Finset α) (hs : ∀ ω, Y ω ∈ s) :
    w589353 Y Z ≤ Real.binEntropy (v780494 fun ω => Y ω ≠ f (Z ω)) +
      (v780494 fun ω => Y ω ≠ f (Z ω)) * Real.log s.card := by
  classical
  rcases isEmpty_or_nonempty Ω with w976298 | w976298
  · simp [w055510, v780494]
  have hk : (0 : ℝ) < s.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨_, hs (Classical.arbitrary Ω)⟩)
  set ε := v780494 fun ω => Y ω ≠ f (Z ω) with hε
  have hε0 : 0 ≤ ε := w360908 _
  have w316566 : ε ≤ 1 := w151949 _
  have hright : v780494 (fun ω => ¬ Y ω ≠ f (Z ω)) = 1 - ε := w141769 _
  have h := w768536 Y Z (fun a b => if a ≠ f b then ε / s.card else 1 - ε)
    (fun ω => by
      split_ifs with hω
      · exact div_pos (w712618 (ω := ω) hω) hk
      · exact hright ▸ w712618 (ω := ω) hω)
    (fun _ => s) hs (fun a b => by split_ifs; exacts [div_nonneg hε0 hk.le, sub_nonneg.2 w316566])
    (fun b => by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have w594172 : ((s.filter fun a => a ≠ f b).card : ℝ) ≤ s.card :=
        Nat.cast_le.2 (Finset.card_filter_le _ _)
      have w071654 : ((s.filter fun a => ¬ a ≠ f b).card : ℝ) ≤ 1 := by
        refine Nat.cast_le_one.2 (Finset.card_le_one.2 fun a ha a' ha' => ?_)
        rw [not_not.1 (Finset.mem_filter.1 ha).2, not_not.1 (Finset.mem_filter.1 ha').2]
      have h₁ := mul_le_mul_of_nonneg_right w594172 (div_nonneg hε0 hk.le)
      have h₂ := mul_le_mul_of_nonneg_right w071654 (sub_nonneg.2 w316566)
      rw [mul_div_cancel₀ _ hk.ne'] at h₁
      linarith)
  simp only [apply_ite fun x => -Real.log x] at h
  rw [w560838, hright, ← hε] at h
  have w463900 : ε * -Real.log (ε / s.card) = ε * -Real.log ε + ε * Real.log s.card := by
    rcases hε0.eq_or_lt with h0 | h0
    · simp [← h0]
    · rw [Real.log_div h0.ne' hk.ne']; ring
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  linarith

private theorem w297222 (Y : Ω → α) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) : H Y ≤ Real.log s.card := by
  rcases isEmpty_or_nonempty Ω with w976298 | w976298
  · simpa only [w513129] using Real.log_natCast_nonneg s.card
  have hk : (0 : ℝ) < s.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨_, hs (Classical.arbitrary Ω)⟩)
  have h := w042897 Y (fun _ => (s.card : ℝ)⁻¹) (fun _ => inv_pos.2 hk) s hs (fun _ _ => (inv_pos.2 hk).le)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hk.ne'])
  rwa [w727818, Real.log_inv, neg_neg] at h

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : ι → Type*} [∀ i, Fintype (Θ i)]

end w564485

theorem w296624 (Y : Ω → α) (Z : Ω → β) : w589353 Y Z ≤ H Y := by
  classical
  have hY : ∀ ω, Y ω ∈ Finset.univ.image Y := fun ω => Finset.mem_image_of_mem Y (Finset.mem_univ ω)
  rw [w158933]
  exact w768536 Y Z (fun a _ => v780494 fun ω => Y ω = a) (w994991 Y) (fun _ => Finset.univ.image Y) hY
    (fun _ _ => w360908 _) fun _ => w778833 Y hY
theorem w176568 [Fintype α] (Y : Ω → α) (Z : Ω → β) (f : β → α) :
    w589353 Y Z ≤ Real.binEntropy (v780494 fun ω => Y ω ≠ f (Z ω)) +
      (v780494 fun ω => Y ω ≠ f (Z ω)) * Real.log (Fintype.card α) :=
  w650191 Y Z f Finset.univ fun _ => Finset.mem_univ _
variable {γ : Type*}
theorem w814336 (p : Ω → Prop) : 0 ≤ v780494 p := w360908 p
theorem w019106 (p : Ω → Prop) : v780494 p ≤ 1 := w151949 p
theorem w763856 (Y : Ω → α) : 0 ≤ H Y := by
  rw [w158933]
  exact div_nonneg (Finset.sum_nonneg fun ω _ => neg_nonneg.2 (Real.log_nonpos (w814336 _) (w019106 _)))
    (Nat.cast_nonneg _)
theorem w415776 {Y : Ω → α} {Z : Ω → β} (h : ∀ ω ω', Z ω = Z ω' → Y ω = Y ω') : H Y ≤ H Z :=
  w899499 h
theorem w684151 {Y : Ω → α} {Z : Ω → β} (h : ∀ ω ω', Z ω = Z ω' ↔ Y ω = Y ω') : H Y = H Z :=
  le_antisymm (w415776 fun ω ω' => (h ω ω').1) (w415776 fun ω ω' => (h ω ω').2)
theorem w266719 {Ω' : Type*} [Fintype Ω'] (e : Ω' ≃ Ω) (Y : Ω → α) : H (Y ∘ e) = H Y := by
  classical
  have hpr : ∀ p : Ω → Prop, v780494 (fun ω' => p (e ω')) = v780494 p := fun p => by
    unfold v780494
    rw [Fintype.card_congr e]
    congr 2
    exact Finset.card_equiv e fun ω' => by simp
  rw [w158933, w158933, Fintype.card_congr e, ← e.sum_comp]
  congr 1
  exact Finset.sum_congr rfl fun ω' _ => by rw [← hpr fun ω => Y ω = Y (e ω')]; rfl
theorem w340130 [Fintype α] (Y : Ω → α) : H Y ≤ Real.log (Fintype.card α) :=
  w297222 Y fun _ => Finset.mem_univ _
theorem w718600 (Y : Ω → α) :
    H Y = (∑ ω, -Real.log (v780494 fun ω' => Y ω' = Y ω)) / Fintype.card Ω := w158933 Y
theorem w293663 [Fintype α] [Nonempty Ω] {Y : Ω → α} (h : ∀ a, v780494 (fun ω => Y ω = a) = 1 / Fintype.card α) :
    H Y = Real.log (Fintype.card α) := by
  rw [w158933]
  simp only [h, one_div, Real.log_inv, neg_neg]
  exact w727818 _
theorem w011795 (Y : Ω → α) (Z : Ω → β) : H (fun ω => (Y ω, Z ω)) ≤ H Y + H Z := by
  have := w296624 Y Z
  rw [w589353] at this; linarith
theorem w716159 {Y : Ω → α} {Z : Ω → β} (h : ∀ a b, v780494 (fun ω => Y ω = a ∧ Z ω = b) =
    v780494 (fun ω => Y ω = a) * v780494 fun ω => Z ω = b) : H (fun ω => (Y ω, Z ω)) = H Y + H Z := by
  rw [w158933, w158933 Y, w158933 Z, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [Prod.mk.injEq]
  rw [h, Real.log_mul (w994991 Y ω).ne' (w994991 Z ω).ne', neg_add]
theorem w376791 (Y : Ω → α) (Z : Ω → β) (f : β → α) (s : Finset α) (hs : ∀ ω, Y ω ∈ s) :
    w589353 Y Z ≤ Real.binEntropy (v780494 fun ω => Y ω ≠ f (Z ω)) +
      (v780494 fun ω => Y ω ≠ f (Z ω)) * Real.log s.card := w650191 Y Z f s hs
end w932335

end w357961
