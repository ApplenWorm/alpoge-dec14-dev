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

private theorem w994991 (f : A → α) (a : A) : 0 < w932335.v780494 fun u => f u = f a := by
  unfold w932335.v780494
  exact div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨a, by simp⟩))
    (Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩))

private theorem w753562 (p : A → Prop) (q : B → Prop) :
    w932335.v780494 (fun z : A × B => p z.1 ∧ q z.2) = w932335.v780494 p * w932335.v780494 q := by
  classical
  unfold w932335.v780494
  rw [div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul, ← Fintype.card_prod,
    ← Finset.card_product]
  congr 3
  ext z
  simp

theorem w001780 [Nonempty A] [Nonempty B] (f : A → α) (g : B → β) :
    w932335.H (fun z : A × B => (f z.1, g z.2)) = w932335.H f + w932335.H g := by
  classical
  have w657810 : w932335.v780494 (fun _ : A => True) = 1 := by unfold w932335.v780494; simp
  have w453553 : w932335.v780494 (fun _ : B => True) = 1 := by unfold w932335.v780494; simp
  have h1 : ∀ a, w932335.v780494 (fun z : A × B => f z.1 = a) = w932335.v780494 (f · = a) := fun a => by
    simpa [w453553] using w753562 (f · = a) fun _ : B => True
  have h2 : ∀ b, w932335.v780494 (fun z : A × B => g z.2 = b) = w932335.v780494 (g · = b) := fun b => by
    simpa [w657810] using w753562 (fun _ : A => True) (g · = b)
  rw [w932335.w716159 fun a b => by rw [w753562 (f · = a) (g · = b), h1, h2]]
  unfold w932335.H
  simp only [h1, h2]
  congr 2 <;> ext <;> simp

theorem w541969 {f : A → α} {g : A → β} (h : ∀ a a', f a = f a' → g a = g a')
    (e : w932335.H f ≤ w932335.H g) {a a' : A} (hg : g a = g a') : f a = f a' := by
  classical
  have hl : ∀ u ∈ Finset.univ,
      -Real.log (w932335.v780494 fun v => g v = g u) ≤ -Real.log (w932335.v780494 fun v => f v = f u) :=
    fun u _ => neg_le_neg (Real.log_le_log (w994991 f u) (by
      unfold w932335.v780494
      refine div_le_div_of_nonneg_right
        (Nat.cast_le.2 (Finset.card_le_card fun v w573381 => ?_)) (by simp)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at w573381 ⊢
      exact h v u w573381))
  have hc : (0 : ℝ) < Fintype.card A := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩)
  rw [w932335.w718600, w932335.w718600, div_le_div_iff_of_pos_right hc] at e
  have hp := (Finset.sum_eq_sum_iff_of_le hl).1 (le_antisymm (Finset.sum_le_sum hl) e) a (by simp)
  have hq := Real.log_injOn_pos (w994991 g a) (w994991 f a) (neg_inj.1 hp)
  unfold w932335.v780494 at hq
  rw [div_left_inj' hc.ne', Nat.cast_inj] at hq
  have hs := Finset.eq_of_subset_of_card_le (fun v w573381 => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at w573381 ⊢
    exact h v a w573381) hq.le
  rw [Finset.ext_iff] at hs
  simpa [eq_comm] using (hs a').2 (by simpa using hg.symm)

end Finite

set_option linter.unusedSectionVars false
variable {N : Type} [w855532 N] [DecidableEq N] {I I' : Finset N} {Y Y' : v973332 N}

private theorem w660725 {Z : v973332 N} {J : Finset N} (w512847 : Z.w662836 J) {x x' y y' : v257026 N}
    (hx : w253013 J x x') (hy : w253013 J y y') : Z x y ↔ Z x' y' :=
  ⟨fun q => Z.trans' (Z.symm' (w512847 hx)) (Z.trans' q (w512847 hy)),
    fun q => Z.trans' (w512847 hx) (Z.trans' q (Z.symm' (w512847 hy)))⟩

theorem w976547 (I : Finset N) (ω : v257026 N) : w253013 I (v973109 I fun n => ω n) ω :=
  funext fun n => by simp [v973109]

theorem w035656 (I : Finset N) (Y : v973332 N) :
    w536605 I Y =
      w932335.H fun a : (n : I) → Fin (w855532.size (n : N)) => Quotient.mk Y (v973109 I a) := by
  classical
  rw [w932335.w718600, w536605, Finset.expect_eq_sum_div_card, Finset.card_univ]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.dens, w932335.v780494]
  push_cast
  congr 5
  ext b
  simp [Quotient.eq, Setoid.comm' Y]

theorem w757052 (I : Finset N) (h : Y ≤ Y') : w536605 I Y' ≤ w536605 I Y := by
  rw [w035656, w035656]
  exact w932335.w415776 fun a b e => Quotient.eq.2 (h (Quotient.eq.1 e))

theorem w844830 (I : Finset N) : w536605 I (⊤ : v973332 N) = 0 := by
  simp [w536605]

theorem w201594 (hY : Y.w662836 I) (h : Y ≤ Y') (e : w536605 I Y ≤ w536605 I Y') : Y = Y' := by
  rw [w035656, w035656] at e
  refine Setoid.ext fun x y => ⟨fun q => h q, fun q => ?_⟩
  have hx := hY (w976547 I x)
  have hy := hY (w976547 I y)
  have k := w541969 (fun a b q => Quotient.eq.2 (h (Quotient.eq.1 q))) e
    (Quotient.eq.2 (Y'.trans' (h hx) (Y'.trans' q (Y'.symm' (h hy)))))
  exact Y.trans' (Y.symm' hx) (Y.trans' (Quotient.eq.1 k) hy)

theorem w054016 (hd : Disjoint I I') (hY : Y.w662836 I) (hY' : Y'.w662836 I') :
    w536605 (I ∪ I') (Y ⊓ Y') = w536605 I Y + w536605 I' Y' := by
  let e := Equiv.piFinsetUnion (fun n : N => Fin (w855532.size n)) hd
  rw [w035656, w035656, w035656, ← w001780,
    ← w932335.w266719 e fun c => Quotient.mk (Y ⊓ Y') (v973109 (I ∪ I') c)]
  refine w932335.w684151 fun z z' => ?_
  have l : ∀ z, w253013 I (v973109 I z.1) (v973109 (I ∪ I') (e z)) := fun ⟨a, b⟩ =>
    funext fun n => by simp [e, v973109, Equiv.piFinsetUnion_left]
  have r : ∀ z, w253013 I' (v973109 I' z.2) (v973109 (I ∪ I') (e z)) := fun ⟨a, b⟩ =>
    funext fun n => by simp [e, v973109, Equiv.piFinsetUnion_right]
  simp only [Function.comp_apply, Prod.mk.injEq, Quotient.eq]
  exact and_congr (w660725 hY (l z) (l z')) (w660725 hY' (r z) (r z'))

theorem w777642 (h : I ⊆ I') (hY : Y.w662836 I) : w536605 I' Y = w536605 I Y := by
  have := w054016 Finset.disjoint_sdiff hY (le_top : w253013 (I' \ I) ≤ ⊤)
  rwa [Finset.union_sdiff_of_subset h, inf_top_eq, w844830, add_zero] at this

end w357961.w253223
