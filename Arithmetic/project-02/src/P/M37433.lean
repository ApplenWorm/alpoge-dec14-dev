import P.M70914
import P.M13587

namespace w439130.w902588.v878938

open Module TensorProduct
open scoped NNReal Classical

theorem w190186 : w248943 := by
  intro c hA hB hI hT w146135 hS hL L Ω F _ _ _ _ _ _ t ht hg C p hp w844735 a a' n α α' ha' ha hF hN hN'
  have ad : ∀ m : ℤ, 2 ≤ m → w092911 (C.ν m) (C.X.R m 0) := fun m hm => (hB L Ω F t ht hg C m hm).1
  have h1 := ad a (by omega)
  have h2 := ad a' (by omega)
  have hτ := w146135 Ω F F L t ht _ _ _ _ h1 h2
  have e0 : w744042 C.X a a' 0 = box (C.X.R a 0) (C.X.R a' 0) := by rw [w744042, w921236, inf_top_eq]
  have w611627 := (hA.degree L Ω t ht F F (F ⊗[Ω] F)).tensor _ _ _ (TensorProduct.mk Ω F F) _ _ α α' h1 h2 hτ
    (fun b v w573381 v' hv' => (hT Ω F F b.1 _ _ _ _ (h1.1 b) (h2.1 b)).2.2 v w573381 v' hv') hN hN'
  have := hS Ω (F ⊗[Ω] F) F L t ht _ (fun i => C.ν (a + a' + i)) (w744042 C.X a a') (w656176 C.X.D) p
    (fun i => ((i * (i - a) : ℕ) : ℝ) / 2) (α + α') n (e0 ▸ hτ) (fun i => by rw [w744042, w527055, w744042, inf_assoc])
    (e0 ▸ w611627) hp fun i hi => by
      rw [hF i hi]
      exact ⟨ad _ (by omega), fun b => hL L Ω F t ht C.X b hg _ (w844735 b) a a' i ha' ha (hF i hi)⟩
  refine this.trans (add_le_add (le_of_eq (Finset.sum_congr rfl fun i hi => ?_))
    (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)))
  · rw [hF i (Finset.mem_range.1 hi)]
  · have rk : ∀ m : ℕ, 2 ≤ m → (finrank Ω (C.X.R m 0) : ℝ) ≤ 2 * w236986 Ω F * m := by
      intro m hm
      have hd : ((m : ℤ) • C.X.K + 0).v957260 = m * (2 * w236986 Ω F - 2) := by rw [add_zero, w706039, c.w350606]
      have hg' : (2 : ℤ) ≤ w236986 Ω F := by exact_mod_cast hg
      have hm' : (2 : ℤ) ≤ m := by exact_mod_cast hm
      have := c.w556807 Ω F _ (by rw [hd]; nlinarith)
      rw [hd] at this
      have h' : (finrank Ω (C.X.R m 0) : ℤ) ≤ 2 * w236986 Ω F * m := by
        unfold Frame.R
        nlinarith
      exact_mod_cast h'
    rw [e0, ((hI Ω F F _).2 _).1]
    push_cast
    refine (mul_le_mul (rk a (by omega)) (rk a' (by omega)) (by positivity) (by positivity)).trans (le_of_eq ?_)
    ring

end w439130.w902588.v878938
