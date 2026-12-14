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

private theorem w308188 (p : Ω → Prop) [DecidablePred p] :
    v780494 p = (Finset.univ.filter p).card / Fintype.card Ω := by
  unfold v780494; congr

private theorem w360908 (p : Ω → Prop) : 0 ≤ v780494 p := by
  unfold v780494; positivity

private theorem w151949 (p : Ω → Prop) : v780494 p ≤ 1 := by
  unfold v780494
  exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_le_univ _) (Nat.cast_nonneg _)

private theorem w344807 {p q : Ω → Prop} (h : ∀ ω, p ω → q ω) : v780494 p ≤ v780494 q := by
  classical
  rw [w308188, w308188]
  gcongr
  exact h _

private theorem w712618 {p : Ω → Prop} {ω : Ω} (h : p ω) : 0 < v780494 p := by
  classical
  rw [w308188]
  apply div_pos
  · exact_mod_cast Finset.card_pos.2 ⟨ω, by simp [h]⟩
  · exact_mod_cast Fintype.card_pos_iff.2 ⟨ω⟩

private theorem w994991 (Y : Ω → α) (ω : Ω) : 0 < v780494 fun ω' => Y ω' = Y ω :=
  w712618 (rfl : Y ω = Y ω)

private theorem w141769 [Nonempty Ω] (p : Ω → Prop) : v780494 (fun ω => ¬ p ω) = 1 - v780494 p := by
  classical
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [w308188, w308188, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hc, ← Nat.cast_add,
    add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ]

private theorem w744597 {Ω' : Type*} [Fintype Ω'] (e : Ω' ≃ Ω) (p : Ω → Prop) :
    v780494 (fun ω' => p (e ω')) = v780494 p := by
  classical
  rw [w308188, w308188, Fintype.card_congr e, ← Finset.sum_boole, ← Finset.sum_boole]
  rw [Equiv.sum_comp e (fun ω => if p ω then (1 : ℝ) else 0)]

private theorem w641032 (Y : Ω → α) (g : α → ℝ) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    (∑ ω, g (Y ω)) / Fintype.card Ω = ∑ a ∈ s, v780494 (fun ω => Y ω = a) * g a := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := s) (g := Y)
    (fun ω _ => hs ω) (fun ω => g (Y ω)), Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [w308188, Finset.sum_congr rfl fun ω hω => by rw [(Finset.mem_filter.1 hω).2],
    Finset.sum_const, nsmul_eq_mul]
  ring

private theorem w560838 (p : Ω → Prop) [DecidablePred p] (x y : ℝ) :
    (∑ ω, if p ω then x else y) / Fintype.card Ω = v780494 p * x + v780494 (fun ω => ¬ p ω) * y := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, w308188, w308188 (fun ω => ¬ p ω),
    nsmul_eq_mul, nsmul_eq_mul]
  ring

private theorem w727818 [Nonempty Ω] (c : ℝ) : (∑ _ω : Ω, c) / Fintype.card Ω = c := by
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

private theorem w132437 {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    (∑ ω, f ω) / Fintype.card Ω ≤ (∑ ω, g ω) / Fintype.card Ω := by
  gcongr with ω
  exact h ω

private theorem w778833 (Y : Ω → α) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    ∑ a ∈ s, v780494 (fun ω => Y ω = a) ≤ 1 := by
  have h := w641032 Y (fun _ => (1 : ℝ)) hs
  simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  rw [← h]
  exact div_le_one_of_le₀ le_rfl (Nat.cast_nonneg _)

private theorem w158933 (Y : Ω → α) :
    H Y = (∑ ω, -Real.log (v780494 fun ω' => Y ω' = Y ω)) / Fintype.card Ω := by
  classical
  rw [w641032 Y (fun a => -Real.log (v780494 fun ω' => Y ω' = a))
    (fun ω => Finset.mem_image_of_mem Y (Finset.mem_univ ω)), H]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.negMulLog]
  ring

private theorem w513129 [IsEmpty Ω] (Y : Ω → α) : H Y = 0 := by
  simp [H]

private theorem w899499 {Y : Ω → α} {Z : Ω → β} (h : ∀ ω ω', Z ω = Z ω' → Y ω = Y ω') :
    H Y ≤ H Z := by
  rw [w158933, w158933]
  apply w132437
  intro ω
  exact neg_le_neg (Real.log_le_log (w994991 Z ω) (w344807 fun ω' w399353 => h ω' ω w399353))

private theorem w042897 (Y : Ω → α) (q : α → ℝ) (hq : ∀ ω, 0 < q (Y ω)) (s : Finset α)
    (hs : ∀ ω, Y ω ∈ s) (h0 : ∀ a ∈ s, 0 ≤ q a) (h1 : ∑ a ∈ s, q a ≤ 1) :
    H Y ≤ (∑ ω, -Real.log (q (Y ω))) / Fintype.card Ω := by
  classical
  have ht : ∀ ω, Y ω ∈ Finset.univ.image Y :=
    fun ω => Finset.mem_image_of_mem Y (Finset.mem_univ ω)
  rw [w641032 Y (fun a => -Real.log (q a)) ht, H]
  have key : ∀ a ∈ Finset.univ.image Y, Real.negMulLog (v780494 fun ω => Y ω = a) +
      ((v780494 fun ω => Y ω = a) - q a) ≤ (v780494 fun ω => Y ω = a) * -Real.log (q a) := by
    intro a ha
    obtain ⟨ω, -, rfl⟩ := Finset.mem_image.1 ha
    have hp := w994991 Y ω
    have hl := Real.log_le_sub_one_of_pos (div_pos (hq ω) hp)
    rw [Real.log_div (hq ω).ne' hp.ne'] at hl
    have hm := mul_le_mul_of_nonneg_left hl hp.le
    have he : (v780494 fun ω' => Y ω' = Y ω) * (q (Y ω) / (v780494 fun ω' => Y ω' = Y ω) - 1) =
        q (Y ω) - v780494 fun ω' => Y ω' = Y ω := by field_simp
    simp only [Real.negMulLog]
    linarith
  have hsum : ∑ a ∈ Finset.univ.image Y, q a ≤ ∑ a ∈ Finset.univ.image Y,
      v780494 fun ω => Y ω = a := by
    rcases isEmpty_or_nonempty Ω with w976298 | w976298
    · simp
    have h := w641032 Y (fun _ => (1 : ℝ)) ht
    have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_self hc] at h
    rw [← h]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun a ha _ => h0 a ha) h1
    intro a ha
    obtain ⟨ω, -, rfl⟩ := Finset.mem_image.1 ha
    exact hs ω
  have h2 := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h2
  linarith

private theorem w768536 (Y : Ω → α) (Z : Ω → β) (r : α → β → ℝ)
    (hr : ∀ ω, 0 < r (Y ω) (Z ω)) (s : Finset α) (hs : ∀ ω, Y ω ∈ s) (h0 : ∀ a b, 0 ≤ r a b)
    (h1 : ∀ b, ∑ a ∈ s, r a b ≤ 1) :
    w589353 Y Z ≤ (∑ ω, -Real.log (r (Y ω) (Z ω))) / Fintype.card Ω := by
  classical
  have w512847 : ∀ ω, Z ω ∈ Finset.univ.image Z :=
    fun ω => Finset.mem_image_of_mem Z (Finset.mem_univ ω)
  have hw : ∑ x ∈ s ×ˢ Finset.univ.image Z, (v780494 fun ω => Z ω = x.2) * r x.1 x.2 ≤ 1 := by
    rw [Finset.sum_product_right]
    calc ∑ b ∈ Finset.univ.image Z, ∑ a ∈ s, (v780494 fun ω => Z ω = b) * r a b
        = ∑ b ∈ Finset.univ.image Z, (v780494 fun ω => Z ω = b) * ∑ a ∈ s, r a b := by
          simp_rw [Finset.mul_sum]
      _ ≤ ∑ b ∈ Finset.univ.image Z, v780494 fun ω => Z ω = b :=
          Finset.sum_le_sum fun b _ => mul_le_of_le_one_right (w360908 _) (h1 b)
      _ ≤ 1 := w778833 Z w512847
  have hg := w042897 (fun ω => (Y ω, Z ω)) (fun x => (v780494 fun ω => Z ω = x.2) * r x.1 x.2)
    (fun ω => mul_pos (w994991 Z ω) (hr ω)) (s ×ˢ Finset.univ.image Z)
    (fun ω => Finset.mem_product.2 ⟨hs ω, w512847 ω⟩) (fun x _ => mul_nonneg (w360908 _) (h0 _ _)) hw
  have e : ∀ ω, -Real.log ((v780494 fun ω' => Z ω' = Z ω) * r (Y ω) (Z ω)) =
      -Real.log (v780494 fun ω' => Z ω' = Z ω) + -Real.log (r (Y ω) (Z ω)) := fun ω => by
    rw [Real.log_mul (w994991 Z ω).ne' (hr ω).ne']
    ring
  rw [Finset.sum_congr rfl fun ω _ => e ω, Finset.sum_add_distrib, add_div, ← w158933 Z] at hg
  unfold w589353
  linarith

private theorem w650191 (Y : Ω → α) (Z : Ω → β) (f : β → α) (s : Finset α)
    (hs : ∀ ω, Y ω ∈ s) :
    w589353 Y Z ≤ Real.binEntropy (v780494 fun ω => Y ω ≠ f (Z ω)) +
      (v780494 fun ω => Y ω ≠ f (Z ω)) * Real.log s.card := by
  classical
  rcases isEmpty_or_nonempty Ω with w976298 | w976298
  · simp [w589353, w513129, v780494]
  have w644953 : Ω := w976298.some
  set ε := v780494 fun ω => Y ω ≠ f (Z ω) with hε
  have w890153 : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.2 ⟨_, hs w644953⟩
  have hε0 : 0 ≤ ε := w360908 _
  have w316566 : ε ≤ 1 := w151949 _
  have hn : v780494 (fun ω => ¬ Y ω = f (Z ω)) = ε := rfl
  have w112801 : v780494 (fun ω => Y ω = f (Z ω)) = 1 - ε := by
    have := w141769 (fun ω => Y ω = f (Z ω))
    rw [hn] at this
    linarith
  have hq : 0 ≤ ε / s.card := div_nonneg hε0 w890153.le
  let r : α → β → ℝ := fun a b => if a = f b then 1 - ε else ε / s.card
  have hr : ∀ ω, 0 < r (Y ω) (Z ω) := by
    intro ω
    by_cases h : Y ω = f (Z ω)
    · simp only [r, h, ↓reduceIte]
      have := w712618 (p := fun ω => Y ω = f (Z ω)) h
      linarith
    · simp only [r, h, ↓reduceIte]
      exact div_pos (w712618 (p := fun ω => Y ω ≠ f (Z ω)) h) w890153
  have h0 : ∀ a b, 0 ≤ r a b := by
    intro a b
    simp only [r]
    split_ifs <;> linarith
  have h1 : ∀ b, ∑ a ∈ s, r a b ≤ 1 := by
    intro b
    calc ∑ a ∈ s, r a b ≤ ∑ a ∈ s, ((if a = f b then 1 - ε else 0) + ε / s.card) :=
          Finset.sum_le_sum fun a _ => by simp only [r]; split_ifs <;> linarith
      _ = (if f b ∈ s then 1 - ε else 0) + ε := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const, nsmul_eq_mul,
            mul_div_cancel₀ _ w890153.ne']
      _ ≤ 1 := by split_ifs <;> linarith
  have hm := w768536 Y Z r hr s hs h0 h1
  have e : ∀ ω, -Real.log (r (Y ω) (Z ω)) =
      if Y ω = f (Z ω) then -Real.log (1 - ε) else -Real.log (ε / s.card) := by
    intro ω
    simp only [r]
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl fun ω _ => e ω, w560838 (fun ω => Y ω = f (Z ω)), w112801, hn] at hm
  refine hm.trans (le_of_eq ?_)
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  by_cases hz : ε = 0
  · simp [hz]
  · rw [Real.log_div hz w890153.ne']
    ring

private theorem w297222 (Y : Ω → α) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    H Y ≤ Real.log s.card := by
  rcases isEmpty_or_nonempty Ω with w976298 | w976298
  · rw [w513129]
    exact Real.log_natCast_nonneg _
  have w890153 : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.2 ⟨_, hs w976298.some⟩
  have h := w042897 Y (fun _ => 1 / (s.card : ℝ)) (fun _ => by positivity) s hs
    (fun _ _ => by positivity)
    (le_of_eq (by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel w890153.ne']))
  rwa [w727818, one_div, Real.log_inv, neg_neg] at h

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : ι → Type*} [∀ i, Fintype (Θ i)]

end w564485

theorem w296624 (Y : Ω → α) (Z : Ω → β) : w589353 Y Z ≤ H Y := by
  classical
  have hY : ∀ ω, Y ω ∈ Finset.univ.image Y :=
    fun ω => Finset.mem_image_of_mem Y (Finset.mem_univ ω)
  have h := w768536 Y Z (fun a _ => v780494 fun ω => Y ω = a) (fun ω => w994991 Y ω) _ hY
    (fun _ _ => w360908 _) (fun _ => w778833 Y hY)
  rwa [← w158933 Y] at h
theorem w176568 [Fintype α] (Y : Ω → α) (Z : Ω → β) (f : β → α) :
    w589353 Y Z ≤ Real.binEntropy (v780494 fun ω => Y ω ≠ f (Z ω)) +
      (v780494 fun ω => Y ω ≠ f (Z ω)) * Real.log (Fintype.card α) := by
  have h := w650191 Y Z f Finset.univ fun _ => Finset.mem_univ _
  rwa [Finset.card_univ] at h
variable {γ : Type*}
theorem w814336 (p : Ω → Prop) : 0 ≤ v780494 p := w360908 p
theorem w019106 (p : Ω → Prop) : v780494 p ≤ 1 := w151949 p
theorem w763856 (Y : Ω → α) : 0 ≤ H Y := by
  unfold H
  exact Finset.sum_nonneg fun _ _ => Real.negMulLog_nonneg (w360908 _) (w151949 _)
theorem w415776 {Y : Ω → α} {Z : Ω → β} (h : ∀ ω ω', Z ω = Z ω' → Y ω = Y ω') :
    H Y ≤ H Z := w899499 h
theorem w684151 {Y : Ω → α} {Z : Ω → β} (h : ∀ ω ω', Z ω = Z ω' ↔ Y ω = Y ω') : H Y = H Z :=
  le_antisymm (w899499 fun ω ω' => (h ω ω').1) (w899499 fun ω ω' => (h ω ω').2)
theorem w266719 {Ω' : Type*} [Fintype Ω'] (e : Ω' ≃ Ω) (Y : Ω → α) : H (Y ∘ e) = H Y := by
  rw [w158933, w158933, Fintype.card_congr e, ← Equiv.sum_comp e]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  exact congrArg (fun t => -Real.log t) (w744597 e fun x => Y x = Y (e ω))
theorem w340130 [Fintype α] (Y : Ω → α) : H Y ≤ Real.log (Fintype.card α) := by
  have h := w297222 Y (s := Finset.univ) fun _ => Finset.mem_univ _
  rwa [Finset.card_univ] at h
theorem w718600 (Y : Ω → α) :
    H Y = (∑ ω, -Real.log (v780494 fun ω' => Y ω' = Y ω)) / Fintype.card Ω := w158933 Y
theorem w293663 [Fintype α] [Nonempty Ω] {Y : Ω → α}
    (h : ∀ a, v780494 (fun ω => Y ω = a) = 1 / Fintype.card α) :
    H Y = Real.log (Fintype.card α) := by
  rw [w158933]
  simp_rw [h, one_div, Real.log_inv, neg_neg]
  exact w727818 _
theorem w011795 (Y : Ω → α) (Z : Ω → β) : H (fun ω => (Y ω, Z ω)) ≤ H Y + H Z := by
  have h := w296624 Y Z
  unfold w589353 at h
  linarith
theorem w716159 {Y : Ω → α} {Z : Ω → β} (h : ∀ a b, v780494 (fun ω => Y ω = a ∧ Z ω = b) =
    v780494 (fun ω => Y ω = a) * v780494 fun ω => Z ω = b) : H (fun ω => (Y ω, Z ω)) = H Y + H Z := by
  rw [w158933, w158933 Y, w158933 Z, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  have e : (v780494 fun ω' => (Y ω', Z ω') = (Y ω, Z ω)) =
      (v780494 fun ω' => Y ω' = Y ω) * v780494 fun ω' => Z ω' = Z ω := by
    rw [← h]
    simp only [Prod.mk.injEq]
  rw [e, Real.log_mul (w994991 Y ω).ne' (w994991 Z ω).ne']
  ring
theorem w376791 (Y : Ω → α) (Z : Ω → β) (f : β → α) (s : Finset α) (hs : ∀ ω, Y ω ∈ s) :
    w589353 Y Z ≤ Real.binEntropy (v780494 fun ω => Y ω ≠ f (Z ω)) +
      (v780494 fun ω => Y ω ≠ f (Z ω)) * Real.log s.card := w650191 Y Z f s hs
end w932335

end w357961
