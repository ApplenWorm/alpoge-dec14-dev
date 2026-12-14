module

public import P.M63189

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961.w932335
variable {Ω α β : Type*} [Fintype Ω]

private theorem w262259 {p q : Ω → Prop} (h : ∀ ω, p ω ↔ q ω) : v780494 p = v780494 q :=
  congrArg v780494 (funext fun ω => propext (h ω))

private theorem w712618 {p : Ω → Prop} {ω : Ω} (h : p ω) : 0 < v780494 p :=
  div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨ω, by simpa using h⟩))
    (Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨ω⟩))

private theorem w996276 {p : Ω → Prop} (h : ∀ ω, ¬p ω) : v780494 p = 0 := by
  simp [v780494, h]

private theorem w641032 (Y : Ω → α) (g : α → ℝ) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    (∑ ω, g (Y ω)) / Fintype.card Ω = ∑ a ∈ s, v780494 (fun ω => Y ω = a) * g a := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := Y) (t := s) fun ω _ => hs ω, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => g a) fun ω hω => by rw [(Finset.mem_filter.1 hω).2],
    Finset.sum_const, nsmul_eq_mul, v780494, div_mul_eq_mul_div]

private theorem w710407 [Nonempty Ω] (Y : Ω → α) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    ∑ a ∈ s, v780494 (fun ω => Y ω = a) = 1 := by
  simpa using (w641032 Y (fun _ => 1) hs).symm

private theorem w110082 {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : 0 < p → 0 < q) :
    p * (Real.log q - Real.log p) ≤ q - p ∧ (p * (Real.log q - Real.log p) = q - p → p = q) := by
  rcases hp.eq_or_lt with rfl | hp
  · exact ⟨by simpa using hq, fun e => by simpa using e⟩
  have ratio := div_pos (h hp) hp
  have e : q - p = p * (q / p - 1) := by field_simp
  rw [← Real.log_div (h hp).ne' hp.ne', e]
  refine ⟨mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ratio) hp.le, fun eq => ?_⟩
  by_contra ne
  have ne' : q / p ≠ 1 := fun one => ne ((div_eq_one_iff_eq hp.ne').1 one).symm
  exact (Real.log_lt_sub_one_of_pos ratio ne').ne (mul_left_cancel₀ hp.ne' eq)

theorem w381724 [Nonempty Ω] (Y : Ω → α) (q : α → ℝ) (hq : ∀ ω, 0 < q (Y ω)) (s : Finset α)
    (hs : ∀ ω, Y ω ∈ s) (h0 : ∀ a ∈ s, 0 ≤ q a) (h1 : ∑ a ∈ s, q a = 1)
    (e : H Y = (∑ ω, -Real.log (q (Y ω))) / Fintype.card Ω) : ∀ a ∈ s, v780494 (fun ω => Y ω = a) = q a := by
  have pos : ∀ a, 0 < v780494 (fun ω => Y ω = a) → 0 < q a := fun a ha => by
    by_contra h
    exact ha.ne' (w996276 fun ω e => h (e ▸ hq ω))
  have term := fun a ha => w110082 (w814336 fun ω => Y ω = a) (h0 a ha) (pos a)
  rw [w718600, w641032 Y (fun a => -Real.log (v780494 fun ω => Y ω = a)) hs,
    w641032 Y (fun a => -Real.log (q a)) hs] at e
  have total : ∑ a ∈ s, v780494 (fun ω => Y ω = a) * (Real.log (q a) - Real.log (v780494 fun ω => Y ω = a)) =
      ∑ a ∈ s, (q a - v780494 fun ω => Y ω = a) := by
    simp only [mul_neg, Finset.sum_neg_distrib, neg_inj] at e
    simp only [mul_sub, Finset.sum_sub_distrib, e, h1, w710407 Y hs, sub_self]
  exact fun a ha => (term a ha).2 ((Finset.sum_eq_sum_iff_of_le fun a ha => (term a ha).1).1 total a ha)

theorem w533461 {Y : Ω → α} {Z : Ω → β} (h : H (fun ω => (Y ω, Z ω)) = H Y + H Z) (a : α) (b : β) :
    v780494 (fun ω => Y ω = a ∧ Z ω = b) = v780494 (fun ω => Y ω = a) * v780494 fun ω => Z ω = b := by
  classical
  rcases isEmpty_or_nonempty Ω with w976298 | w976298
  · simp [v780494]
  have hY : ∀ ω, Y ω ∈ insert a (Finset.univ.image Y) := fun ω => by simp
  have w512847 : ∀ ω, Z ω ∈ insert b (Finset.univ.image Z) := fun ω => by simp
  have w427035 : ∀ ω, 0 < v780494 fun ω' => Y ω' = Y ω := fun ω => w712618 (ω := ω) rfl
  have w868722 : ∀ ω, 0 < v780494 fun ω' => Z ω' = Z ω := fun ω => w712618 (ω := ω) rfl
  rw [w262259 (q := fun ω => (Y ω, Z ω) = (a, b)) fun _ => Prod.mk_inj.symm]
  refine w381724 (fun ω => (Y ω, Z ω)) (fun c => v780494 (fun ω => Y ω = c.1) * v780494 fun ω => Z ω = c.2)
    (fun ω => mul_pos (w427035 ω) (w868722 ω)) _ (fun ω => Finset.mk_mem_product (hY ω) (w512847 ω))
    (fun _ _ => mul_nonneg (w814336 _) (w814336 _)) ?_ ?_ (a, b) (by simp)
  · rw [Finset.sum_product' (f := fun a b => v780494 (fun ω => Y ω = a) * v780494 fun ω => Z ω = b), ← Finset.sum_mul_sum,
      w710407 Y hY, w710407 Z w512847, one_mul]
  · simp only [fun ω => Real.log_mul (w427035 ω).ne' (w868722 ω).ne', neg_add, Finset.sum_add_distrib, add_div]
    rw [h, w718600 Y, w718600 Z]

end w357961.w932335
