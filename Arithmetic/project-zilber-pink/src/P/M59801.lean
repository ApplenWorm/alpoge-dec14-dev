import P.M89270
import P.M56286
import P.M78907
import P.M03261
import P.M22545

set_option autoImplicit false
noncomputable section
namespace w399838.w930260.w241335
open w810138 w810138.w645496 Polynomial IntermediateField
theorem w849025 (k R : ℕ) : w299695.E k R ≤ A k R := by
  have t : ∀ x j, w299695.w731930 j x ≤ ack 4 (x + j) := fun x j => by
    induction j with
    | zero => exact (lt_ack_right 4 x).le
    | succ j i =>
      have := Nat.pow_le_pow_right two_pos i
      have := Nat.two_pow_pos (ack 4 (x + j))
      rw [w299695.w835149, ← add_assoc, show ack 4 (x + j + 1) = ack 3 (ack 4 (x + j)) from ack_succ_succ 3 _, ack_three, pow_add]
      omega
  induction k with
  | zero => exact le_rfl
  | succ k i =>
    rw [w299695.w781078, A, Function.iterate_succ_apply']
    exact (t _ _).trans ((ack_mono_right 4 (show _ ≤ ack 2 (A k R) by rw [ack_two]; omega)).trans (ack_ack_lt_ack_max_add_two 4 2 _).le)
theorem v516095 {z : ℂ} {n : ℕ} (h : IsPrimitiveRoot z n) (p : 0 < n) : Module.finrank ℚ ℚ⟮z⟯ ≤ n := by
  rw [adjoin.finrank (h.isIntegral p).tower_top]
  exact (natDegree_le_of_dvd (minpoly.dvd ℚ z (p := X ^ n - C 1) (by simp [h.pow_eq_one])) (X_pow_sub_C_ne_zero p 1)).trans_eq
    natDegree_X_pow_sub_C
theorem v639631 (g M : ℕ) : Fintype.card (Equiv.Perm (w529675 g M)) ≤ (M ^ (g + g)).factorial := by simp [Fintype.card_perm]
theorem v463679 {g R : ℕ} (h : g + g ≤ R) : Fintype.card (w613553 g) ≤ R := by simpa using h
variable [Sc]
theorem w220504 {S : w632472} {β : Type} {F : β → w632472} {P : β → Prop} (j : ℕ) (o : ∃ c, P c)
    (h : ∀ R, w524132 R → S.p R → ∃ c, (F c).p (w299695.E j R) ∧ P c) : w213904 S (Nat.add j 2) F P :=
  .w095575 o fun R b s => (h R b s).imp fun c x => ⟨(F c).mono x.1 (w849025 j R), x.2⟩
theorem w886459 (g : ℕ) (c : ℝ) (hc : 0 < c) : w213904 ((w943200 g).v873474 (w856118 c)) 4 w856118 (w236842 fun h : w005260 => h g c hc) :=
  w220504 2 (w314442 g c hc) fun R b s => (w614009 g c hc R b s.1 ((le_abs_self _).trans s.2)).imp fun _ h =>
    ⟨(abs_of_pos (inv_pos.2 h.2.1)).trans_le h.1, h.2⟩
theorem w407511 (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ) (hc : 0 < c) :
    w213904 ((w943200 (Fintype.card κ)).v873474 (w856118 c)) 7 w943200 (w236842 fun h : w672972 => h κ c hc) :=
  w220504 5 (w081541 κ c hc) fun R b s => let ⟨C, l, h⟩ := w394268 κ c hc R b s.1 ((le_abs_self _).trans s.2)
    ⟨max C 0, (abs_of_nonneg (le_max_right _ _)).trans_le (max_le l (Nat.cast_nonneg _)), fun Q χ ν 𝒜 w n a A m e i j =>
      (h Q χ ν 𝒜 w n a A m e i j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) n.le)⟩
theorem w020316 (κ : Type) [Fintype κ] [DecidableEq κ] : w213904 (w943200 (Fintype.card κ)) 4 w943200 (w236842 fun h : w230523.w749787 => h κ) :=
  w220504 2 (w230523.Z.w020316 w230523.v385814 w230523.Z.w617143 κ) (w230523.Z.w045014 w230523.v385814 κ)
theorem w393090 (o : w167404) (g : ℕ) (c : ℝ) (hc : 0 < c) : w213904 ((w943200 g).v873474 (w856118 c)) 15 w943200 (w236842 fun h : w167404 => h g c hc) :=
  w220504 13 (o g c hc) fun R b s => w023656 w085930 w927982 g c hc R b s.1 ((le_abs_self _).trans s.2)
theorem w748634 (h2 : v972529) (d : w514288) (f : w230523.w459039) (g M c 𝒯) (b : Base g M c 𝒯) (hM : 0 < M) :
    w213904 ((w943200 M).v873474 (w943200 (M ^ (2 * g)))) 3 w943200 (w236842 fun h : w645496.w276988 => h g M c 𝒯 b hM) :=
  w220504 1 (T.w748634 h2 d f g M c 𝒯 b hM) fun R B s => T.w868185 h2 d f g M c 𝒯 b hM R B s.1 s.2
theorem v799560 (g : ℕ) (c : ℝ) (hc : 0 < c) : w213904 ((w943200 g).v873474 (w856118 c)) 6 w856118 (w236842 fun h : v191352 => h g c hc) :=
  w220504 4 (w039942 g c hc) fun R b s => let ⟨x, η, l, h⟩ := w016017.2.2.2.2.1 g c hc R b s.1 ((le_abs_self _).trans s.2)
    ⟨x, (abs_of_pos (inv_pos.2 h.1)).trans_le l, η, h⟩
theorem w441847 (w925231 : w930260.w006228) (w293067 : w930260.w883958) (g : ℕ) : w930260.w143928 (v836415 2) (w943200 g) fun M => ∃ 𝒯, w810138.w816164 g M 𝒯 := by
  obtain ⟨c, hc, mv⟩ := w293067 g
  obtain ⟨c', η, h1, h2, h3, h4⟩ := v799560 g c hc
  obtain ⟨M₀, m0, l⟩ := w925231 g c' h1
  exact ⟨M₀, m0, fun M hM d => let ⟨f, 𝒯, b⟩ := l M hM d; ⟨𝒯, hM, f, c, c', η, h1, h2, h3, mv, h4, b⟩⟩
end w399838.w930260.w241335
