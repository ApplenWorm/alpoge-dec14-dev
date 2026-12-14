import P.M77963
import P.M57893

set_option autoImplicit false
noncomputable section
namespace w837530.w450164
open Matrix w581521 w581521.L w581521.w234091 w399838 w399838.K
open w399838.w276988 (w899648 w763140)
variable {F : ℕ → ℕ} {R : ℕ} {D D' E : w063846}
theorem v654344 (k) : ad D.L ℤ (Pi.single k 1) = D.L.c k := by
  simp only [ad, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]; rfl
theorem w573989 {κ : Type} [DecidableEq κ] (s : w224615 D R) {f : Fin D.n → κ} (i : f.Injective) (k p q) :
    |ad D.L ℤ ((Pi.single k 1 : κ → ℤ) ∘ f) p q| ≤ R := by
  obtain ⟨l, rfl⟩ | n := em (∃ l, f l = k)
  · rw [show (Pi.single (f l) 1 : κ → ℤ) ∘ f = Pi.single l 1 from funext fun j => by simp [Pi.single_apply, i.eq_iff], v654344]
    exact s.2.1.2 l p q
  · rw [show (Pi.single k 1 : κ → ℤ) ∘ f = 0 from funext fun j => by simp [not_exists.1 n j], w611040]
    exact Int.natCast_nonneg R
theorem w261064 {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : w028215 e) (a : w224615 D R) (b : w224615 D' R) : w224615 E (R + R) := by
  have l := Nat.le_add_right R R
  refine ⟨a.1.trans l, ⟨le_trans (by simpa using (Fintype.card_congr e).ge) (add_le_add a.2.1.1 b.2.1.1), fun k p q => ?_⟩, fun y => ?_⟩
  · have := h.1 ℤ ((Pi.single k 1 : _ → ℤ) ∘ e ∘ .inl) ((Pi.single k 1 : _ → ℤ) ∘ e ∘ .inr)
    rw [show v780494 e _ _ = (Pi.single k 1 : _ → ℤ) from funext (e.surjective.forall.2 (by rintro (i | i) <;> simp [v780494]))] at this
    rw [← v654344, this]
    have u := w573989 (w899648 a l) (e.injective.comp Sum.inl_injective) k
    have v := w573989 (w899648 b l) (e.injective.comp Sum.inr_injective) k
    obtain ⟨p | p, rfl⟩ := e.surjective p <;> obtain ⟨q | q, rfl⟩ := e.surjective q <;>
      simp only [w234091.w283160, reindex_apply, submatrix_apply, e.symm_apply_apply]
    exacts [u p q, Int.natCast_nonneg _, Int.natCast_nonneg _, v p q]
  · change w123946 _ (E.y₀ y.1)
    rw [h.2.2, v780494, Function.comp_apply]
    obtain i | i := e.symm y.1
    exacts [w763140 a.2.2 l (i, ()), w763140 b.2.2 l (i, ())]
end w837530.w450164
