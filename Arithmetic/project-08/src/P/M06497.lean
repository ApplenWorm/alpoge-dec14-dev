module

public import P.M32518
public import P.M63189

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961.w253223
open w359708

section Finite
variable {A B α β : Type*} [Fintype A] [Fintype B]

private theorem w712618 {p : A → Prop} {a : A} (h : p a) : 0 < w932335.v780494 p := by
  unfold w932335.v780494
  refine div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨a, by simpa using h⟩)) ?_
  exact Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩)

private theorem w994991 (f : A → α) (a : A) : 0 < w932335.v780494 fun u => f u = f a := w712618 (a := a) rfl

private theorem w753562 (p : A → Prop) (q : B → Prop) :
    w932335.v780494 (fun z : A × B => p z.1 ∧ q z.2) = w932335.v780494 p * w932335.v780494 q := by
  classical
  unfold w932335.v780494
  rw [div_mul_div_comm, Fintype.card_prod, ← Nat.cast_mul, ← Nat.cast_mul, ← Finset.card_product]
  congr 3
  ext z
  simp

theorem w001780 [Nonempty A] [Nonempty B] (f : A → α) (g : B → β) :
    w932335.H (fun z : A × B => (f z.1, g z.2)) = w932335.H f + w932335.H g := by
  have hA : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hB : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have w167635 : ∀ z : A × B, -Real.log (w932335.v780494 fun z' : A × B => (f z'.1, g z'.2) = (f z.1, g z.2)) =
      -Real.log (w932335.v780494 fun a => f a = f z.1) + -Real.log (w932335.v780494 fun b => g b = g z.2) := fun z => by
    simp only [Prod.mk.injEq]
    rw [w753562 (fun a => f a = f z.1) fun b => g b = g z.2,
      Real.log_mul (w994991 f _).ne' (w994991 g _).ne', neg_add]
  rw [w932335.w718600, w932335.w718600 f, w932335.w718600 g]
  simp only [w167635, Finset.sum_add_distrib, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_prod, Nat.cast_mul, ← Finset.mul_sum]
  field_simp

theorem w541969 {f : A → α} {g : A → β} (h : ∀ a a', f a = f a' → g a = g a') (e : w932335.H f ≤ w932335.H g)
    {a a' : A} (hg : g a = g a') : f a = f a' := by
  classical
  have hA : (0 : ℝ) < Fintype.card A := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩)
  have hsub : ∀ b, (Finset.univ.filter fun u => f u = f b) ⊆ Finset.univ.filter fun u => g u = g b :=
    fun b u hu => by simpa using h u b (by simpa using hu)
  have hpr : ∀ b, (w932335.v780494 fun u => f u = f b) ≤ w932335.v780494 fun u => g u = g b := fun b => by
    unfold w932335.v780494
    refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) hA.le
    convert Finset.card_le_card (hsub b)
  have hle : ∀ b ∈ Finset.univ, -Real.log (w932335.v780494 fun u => g u = g b) ≤ -Real.log (w932335.v780494 fun u => f u = f b) :=
    fun b _ => neg_le_neg (Real.log_le_log (w994991 f b) (hpr b))
  rw [w932335.w718600, w932335.w718600, div_le_div_iff_of_pos_right hA] at e
  have heq := (Finset.sum_eq_sum_iff_of_le hle).1 (le_antisymm (Finset.sum_le_sum hle) e) a' (Finset.mem_univ _)
  have hcard := Real.log_injOn_pos (w994991 g a') (w994991 f a') (neg_injective heq)
  unfold w932335.v780494 at hcard
  rw [div_left_inj' hA.ne', Nat.cast_inj] at hcard
  have w181343 := Finset.eq_of_subset_of_card_le (hsub a') (by convert hcard.le)
  have : a ∈ Finset.univ.filter fun u => f u = f a' := by rw [w181343]; simpa using hg
  simpa using this

end Finite

set_option linter.unusedSectionVars false
variable {N : Type} [w855532 N] [DecidableEq N] {I I' : Finset N} {Y Y' : v973332 N}

theorem w976547 (I : Finset N) (ω : v257026 N) : w253013 I (v973109 I fun n => ω n) ω :=
  w947243.2 fun n hn => by simp [v973109, hn]

theorem w035656 (I : Finset N) (Y : v973332 N) :
    w536605 I Y = w932335.H fun a : (n : I) → Fin (w855532.size (n : N)) => Quotient.mk Y (v973109 I a) := by
  rw [w536605, w932335.w718600, Finset.expect_eq_sum_div_card, Finset.card_univ]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.nnratCast_dens, w932335.v780494]
  congr 5
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq]
  exact ⟨Y.symm', Y.symm'⟩

theorem w757052 (I : Finset N) (h : Y ≤ Y') : w536605 I Y' ≤ w536605 I Y := by
  rw [w035656, w035656]
  exact w932335.w415776 fun _ _ e => Quotient.sound (h (Quotient.exact e))

theorem w844830 (I : Finset N) : w536605 I (⊤ : v973332 N) = 0 := by
  rw [w536605]
  exact Finset.expect_eq_zero fun a _ => by simp

theorem w201594 (hY : Y.w662836 I) (h : Y ≤ Y') (e : w536605 I Y ≤ w536605 I Y') : Y = Y' := by
  rw [w035656, w035656] at e
  refine le_antisymm h fun a b hab => ?_
  have ha := hY (w976547 I a)
  have hb := hY (w976547 I b)
  have key := w541969 (fun _ _ e => Quotient.sound (h (Quotient.exact e))) e
    (a := fun n => a n) (a' := fun n => b n) (Quotient.sound (Y'.trans (h ha) (Y'.trans hab (Y'.symm (h hb)))))
  exact Y.trans (Y.symm ha) (Y.trans (Quotient.exact key) hb)

theorem w054016 (hd : Disjoint I I') (hY : Y.w662836 I) (hY' : Y'.w662836 I') :
    w536605 (I ∪ I') (Y ⊓ Y') = w536605 I Y + w536605 I' Y' := by
  let e := Equiv.piFinsetUnion (fun n : N => Fin (w855532.size n)) hd
  have left : ∀ z, Y (v973109 (I ∪ I') (e z)) (v973109 I z.1) := fun z => hY (w947243.2 fun n hn => by
    have hn' : n ∈ I ∪ I' := Finset.mem_union_left _ hn
    rw [v973109, v973109, dite_eq_left hn, dite_eq_left hn']
    exact Equiv.piFinsetUnion_left _ hd hn hn')
  have right : ∀ z, Y' (v973109 (I ∪ I') (e z)) (v973109 I' z.2) := fun z => hY' (w947243.2 fun n hn => by
    have hn' : n ∈ I ∪ I' := Finset.mem_union_right _ hn
    rw [v973109, v973109, dite_eq_left hn, dite_eq_left hn']
    exact Equiv.piFinsetUnion_right _ hd hn hn')
  rw [w035656, w035656, w035656, ← w001780, ← w932335.w266719 e]
  refine w932335.w684151 fun z z' => ?_
  simp only [Prod.mk.injEq, Function.comp_apply, Quotient.eq]
  exact ⟨fun h => ⟨Y.trans (left z) (Y.trans h.1 (Y.symm (left z'))),
      Y'.trans (right z) (Y'.trans h.2 (Y'.symm (right z')))⟩,
    fun h => ⟨Y.trans (Y.symm (left z)) (Y.trans h.1 (left z')),
      Y'.trans (Y'.symm (right z)) (Y'.trans h.2 (right z'))⟩⟩

theorem w777642 (h : I ⊆ I') (hY : Y.w662836 I) : w536605 I' Y = w536605 I Y := by
  have := w054016 (I' := I' \ I) (Y' := ⊤) Finset.disjoint_sdiff hY le_top
  rwa [Finset.union_sdiff_of_subset h, inf_top_eq, w844830, add_zero] at this

end w357961.w253223
