module
public import P.M92537

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w761928.w297494

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400

variable {Pl w776805 σ : Type} (e : w561867 Pl w776805 σ) {N Q : σ → ℕ}

theorem w252639 (u : ℤ) (b : Box Q) (z : Box N) (α : σ) (hα : ¬ e.w907039 α) :
    w175179 e u b z α = b α := by
  unfold w175179
  rw [w561867.w034583 e u _ α hα, w561867.w034583 e u _ α hα]
  simp only [w961946, add_sub_cancel_right]

theorem w645462 [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (u : ℤ) (b : Box Q) (z : Box N) (π : Pl)
    (hu : |u| * (N (e.lo π) : ℤ) ≤ N (e.up π)) (w068227 : N (e.lo π) ≤ Q (e.lo π)) :
    w175179 e u b z (e.up π) = b (e.up π) + ((u * ((b (e.lo π)).val : ℤ) : ℤ) : ZMod (Q (e.up π))) +
      (((if w861512 e u z π then Int.sign u * (N (e.up π) : ℤ) else 0) : ℤ) : ZMod (Q (e.up π))) -
      (((if w810592 e b z π then u * (Q (e.lo π) : ℤ) else 0) : ℤ) : ZMod (Q (e.up π))) := by
  have w329554 : (0 : ℤ) ≤ (z (e.lo π)).val := Nat.cast_nonneg _
  have w147078 : ((z (e.lo π)).val : ℤ) < N (e.lo π) := by exact_mod_cast ZMod.val_lt _
  have w121220 : (0 : ℤ) ≤ (z (e.up π)).val := Nat.cast_nonneg _
  have hzu : ((z (e.up π)).val : ℤ) < N (e.up π) := by exact_mod_cast ZMod.val_lt _
  have w128625 : (0 : ℤ) < N (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hC : ((w961946 b z (e.lo π)).val : ℤ) = (b (e.lo π)).val + (z (e.lo π)).val -
      (if w810592 e b z π then (Q (e.lo π) : ℤ) else 0) := by
    have w067733 : (z (e.lo π)).val < Q (e.lo π) := lt_of_lt_of_le (ZMod.val_lt _) w068227
    have hbl : (b (e.lo π)).val < Q (e.lo π) := ZMod.val_lt _
    have w573381 : (w961946 b z (e.lo π)).val = ((b (e.lo π)).val + (z (e.lo π)).val) % Q (e.lo π) := by
      simp only [w961946]
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt w067733]
    rw [w573381]
    unfold w810592
    by_cases h : Q (e.lo π) ≤ (b (e.lo π)).val + (z (e.lo π)).val
    · have h2 : (b (e.lo π)).val + (z (e.lo π)).val - Q (e.lo π) < Q (e.lo π) := by omega
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt h2, if_pos (decide_eq_true h)]
      omega
    · have h2 : (b (e.lo π)).val + (z (e.lo π)).val < Q (e.lo π) := by omega
      rw [Nat.mod_eq_of_lt h2, if_neg (fun h' => h (of_decide_eq_true h'))]
      omega
  have habs : |u * ((z (e.lo π)).val : ℤ)| < N (e.up π) := by
    rw [abs_mul, abs_of_nonneg w329554]
    rcases eq_or_ne u 0 with h0 | h0
    · subst h0; simpa using w128625
    · have h1 : 1 ≤ |u| := Int.one_le_abs h0
      nlinarith [mul_nonneg (abs_nonneg u) (by linarith : (0 : ℤ) ≤ N (e.lo π) - 1 - (z (e.lo π)).val)]
  obtain ⟨w239942, w667311⟩ := abs_lt.mp habs
  have hW : ((z (e.up π) + ((u * ((z (e.lo π)).val : ℤ) : ℤ) : ZMod (N (e.up π)))).val : ℤ) =
      (z (e.up π)).val + u * (z (e.lo π)).val - (if w861512 e u z π then Int.sign u * (N (e.up π) : ℤ) else 0) := by
    have hcast : z (e.up π) + ((u * ((z (e.lo π)).val : ℤ) : ℤ) : ZMod (N (e.up π))) =
        ((((z (e.up π)).val : ℤ) + u * ((z (e.lo π)).val : ℤ) : ℤ) : ZMod (N (e.up π))) := by
      simp
    rw [hcast]
    unfold w861512
    obtain ⟨s, hs⟩ : ∃ s : ℤ, s = ((z (e.up π)).val : ℤ) + u * ((z (e.lo π)).val : ℤ) := ⟨_, rfl⟩
    rw [← hs]
    rcases lt_or_ge s 0 with hneg | hnn
    · have hu0 : u < 0 := by
        by_contra hc
        push_neg at hc
        have := mul_nonneg hc w329554
        linarith
      rw [if_pos (decide_eq_true (Or.inl hneg)), Int.sign_eq_neg_one_of_neg hu0]
      rw [show ((s : ℤ) : ZMod (N (e.up π))) = ((s + N (e.up π) : ℤ) : ZMod (N (e.up π))) by simp,
        ZMod.val_intCast, Int.emod_eq_of_lt (by linarith) (by linarith)]
      ring
    · rcases lt_or_ge s (N (e.up π)) with hlt | w112245
      · rw [if_neg (fun h' => by
          rcases of_decide_eq_true h' with h'' | h''
          · linarith
          · linarith), ZMod.val_intCast, Int.emod_eq_of_lt hnn hlt, sub_zero]
      · have hu0 : 0 < u := by
          by_contra hc
          push_neg at hc
          have := mul_nonpos_of_nonpos_of_nonneg hc w329554
          linarith
        rw [if_pos (decide_eq_true (Or.inr w112245)), Int.sign_eq_one_of_pos hu0]
        rw [show ((s : ℤ) : ZMod (N (e.up π))) = ((s - N (e.up π) : ℤ) : ZMod (N (e.up π))) by simp,
          ZMod.val_intCast, Int.emod_eq_of_lt (by linarith) (by linarith)]
        ring
  have hW' : (((z (e.up π) + ((u * ((z (e.lo π)).val : ℤ) : ℤ) : ZMod (N (e.up π)))).val : ℕ) :
      ZMod (Q (e.up π))) = ((((z (e.up π)).val + u * (z (e.lo π)).val -
        (if w861512 e u z π then Int.sign u * (N (e.up π) : ℤ) else 0) : ℤ)) : ZMod (Q (e.up π))) := by
    rw [← hW, Int.cast_natCast]
  unfold w175179
  rw [w561867.w449472 e u _ π, w561867.w449472 e u _ π, hC, hW']
  simp only [w961946]
  by_cases hcb : w810592 e b z π = true <;> by_cases hwb : w861512 e u z π = true <;>
    simp only [hcb, hwb, if_true, if_false, ↓reduceIte] <;> push_cast <;> ring

end w920300.v307400.w761928.w297494
