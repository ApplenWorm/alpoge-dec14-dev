module

public import P.M51188
public import P.M26220

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w502244.w658928

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem w068157 {A B : w131897 → Prop} (h : ∀ ω, A ω → B ω) : v780494 A ≤ v780494 B := by
  unfold v780494
  exact measureReal_mono (fun ω hω => h ω hω)

private theorem w484581 {τ : Type} [Fintype τ] [DecidableEq τ] {q : τ → ℕ} [∀ α, NeZero (q α)]
    {Z : w131897 → ∀ α, ZMod (q α)} (w512847 : w369767 Z) (α : τ) : w369767 fun o => Z o α := by
  have hb : v527728 (Pi.evalAddMonoidHom (fun β => ZMod (q β)) α) :=
    w904530 _ (fun y => ⟨Function.update 0 α y, by simp⟩)
  exact w512847.comp hb

private theorem w350114 {n : ℕ} [NeZero n] {P : ZMod n → Prop} (s : Finset ℕ)
    (h : ∀ y, P y → y.val ∈ s) : w932335.v780494 P ≤ (s.card : ℝ) / n := by
  classical
  unfold w932335.v780494
  rw [ZMod.card]
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  apply div_le_div_of_nonneg_right _ hn.le
  exact_mod_cast Finset.card_le_card_of_injOn (fun y : ZMod n => y.val)
    (fun y hy => h y (Finset.mem_filter.mp hy).2)
    (fun y _ z _ hyz => ZMod.val_injective n hyz)

theorem w691704 (e : w561867 Unit Empty σ) {Γ : σ → Type} [∀ α, Fintype (Γ α)] (F : ∀ α, w889322 w (Γ α))
    (Z : w131897 → ∀ α, Γ α) :
    (w889322.v361912 F).Y Z = (F (e.up ())).Y (fun o => Z o (e.up ())) ⊞₂ (F (e.lo ())).Y (fun o => Z o (e.lo ())) := by
  have w713276 : e.up () ≠ e.lo () := by
    intro h
    have := e.injective h
    simp at this
  have huniv : (Finset.univ : Finset σ) = {e.up (), e.lo ()} := by
    ext α
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
    obtain ⟨x, rfl⟩ := e.surjective α
    rcases x with ⟨⟨⟩, i⟩ | x
    · fin_cases i
      · left; rfl
      · right; rfl
    · exact x.elim
  show w889322.w467756 F Z = _
  unfold w889322.w467756
  rw [huniv, w357961.w080701.w352282.w853008 w713276]

theorem w909884 (e : w561867 Unit Empty σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.w342685 a Q α)] (ha : e.w077896 a Q) (w158765 : a ≤ 2) {wi : ℤ} (hw0 : 0 ≤ wi) {Hn T : ℝ}
    (w119855 : 1 ≤ Hn) (hwH : (wi : ℝ) ≤ Hn) (hT : 1 ≤ T) (hQ : Hn * T ^ 4 * Q (e.lo ()) ≤ Q (e.up ()))
    {X' : w131897 → Box (e.w342685 a Q)} (hX' : w369767 X') :
    w369767 (v908891 (fun o => e.ex a wi (X' o) (e.up ())) (fun o => e.ex a wi (X' o) (e.lo ()))) ∧
      (∀ o, ((e.w146183 a (X' o) () : ℕ) : ZMod (Q (e.lo ()))) = e.ex a wi (X' o) (e.lo ())) ∧
      v780494 (fun o => ((X' o (e.up ())).val : ℤ) ≠
        (a : ℤ) * (((e.ex a wi (X' o) (e.up ())).val : ℤ) + wi * ((e.ex a wi (X' o) (e.lo ())).val : ℤ)) +
          ((e.ex a wi (X' o) (e.lo ())).val : ℤ)) ≤ 2 * (T ^ 4)⁻¹ ∧
      ∀ s : ℤ, 0 ≤ s → (s : ℝ) ≤ Hn →
        v780494 (fun o => ((e.w381272 s (e.ex a wi (X' o)) (e.up ())).val : ℤ) ≠
          ((e.ex a wi (X' o) (e.up ())).val : ℤ) + s * ((e.ex a wi (X' o) (e.lo ())).val : ℤ)) ≤ (T ^ 4)⁻¹ := by
  classical
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hw0
  have w713276 : e.up () ≠ e.lo () := by
    intro h
    have := e.injective h
    simp at this
  have w905690 : e.symm (e.up ()) = Sum.inl ((), 0) := e.symm_apply_apply _
  have w721173 : e.symm (e.lo ()) = Sum.inl ((), 1) := e.symm_apply_apply _
  have w357478 : e.w342685 a Q (e.up ()) = a * Q (e.up ()) := by simp [w561867.w342685, w905690]
  have w134102 : e.w342685 a Q (e.lo ()) = Q (e.lo ()) / a := by simp [w561867.w342685, w721173]
  have w285892 : ∀ X : Box (e.w342685 a Q),
      e.ex a (n : ℤ) X (e.up ()) = ((e.w779102 a n X () : ℤ) : ZMod (Q (e.up ()))) := by
    intro X; simp [w561867.ex, w905690]
  have w645554 : ∀ X : Box (e.w342685 a Q),
      e.ex a (n : ℤ) X (e.lo ()) = ((e.w146183 a X () : ℕ) : ZMod (Q (e.lo ()))) := by
    intro X; simp [w561867.ex, w721173]
  have w702711 : ∀ X : Box (e.w342685 a Q), (X (e.lo ())).val < Q (e.lo ()) / a := by
    intro X; exact lt_of_lt_of_eq (ZMod.val_lt (X (e.lo ()))) w134102
  have w341688 : ∀ X : Box (e.w342685 a Q), (X (e.up ())).val < a * Q (e.up ()) := by
    intro X; exact lt_of_lt_of_eq (ZMod.val_lt (X (e.up ()))) w357478
  have w800715 : ∀ X : Box (e.w342685 a Q), e.w146183 a X () < Q (e.lo ()) := by
    intro X
    have hr : (X (e.up ())).val % a < a := Nat.mod_lt _ ha.1
    have hd : a * (Q (e.lo ()) / a) = Q (e.lo ()) := Nat.mul_div_cancel' (ha.2 ())
    have h1 : a * ((X (e.lo ())).val + 1) ≤ a * (Q (e.lo ()) / a) := Nat.mul_le_mul_left _ (w702711 X)
    rw [hd, Nat.mul_add, Nat.mul_one] at h1
    unfold w561867.w146183
    linarith
  have w983056 : ∀ X : Box (e.w342685 a Q), (e.ex a (n : ℤ) X (e.lo ())).val = e.w146183 a X () := by
    intro X; rw [w645554, ZMod.val_natCast, Nat.mod_eq_of_lt (w800715 X)]
  have hE : w369767 fun o => e.ex a (n : ℤ) (X' o) := hX'.comp (e.w142416 ha _)
  refine ⟨?_, fun o => (w645554 (X' o)).symm, ?_, ?_⟩
  · let g : Box Q →+ ZMod (Q (e.up ())) × ZMod (Q (e.lo ())) :=
      (Pi.evalAddMonoidHom (fun β => ZMod (Q β)) (e.up ())).prod
        (Pi.evalAddMonoidHom (fun β => ZMod (Q β)) (e.lo ()))
    have hg : v527728 g := w904530 g (by
      rintro ⟨y₁, y₂⟩
      refine ⟨Function.update (Function.update 0 (e.up ()) y₁) (e.lo ()) y₂, ?_⟩
      simp [g, w713276])
    exact hE.comp hg
  · have key : ∀ X : Box (e.w342685 a Q), ¬ ((X (e.up ())).val / a < (1 + n) * Q (e.lo ())) →
        ((X (e.up ())).val : ℤ) = (a : ℤ) * (((e.ex a (n : ℤ) X (e.up ())).val : ℤ) +
          (n : ℤ) * ((e.ex a (n : ℤ) X (e.lo ())).val : ℤ)) + ((e.ex a (n : ℤ) X (e.lo ())).val : ℤ) := by
      intro X hX
      rw [not_lt] at hX
      have hx := w702711 X
      have hxl : (X (e.lo ())).val < Q (e.lo ()) := lt_of_lt_of_le hx (Nat.div_le_self _ _)
      have w157548 : (X (e.up ())).val / a < Q (e.up ()) := by
        rw [Nat.div_lt_iff_lt_mul ha.1, mul_comm]; exact w341688 X
      have w815067 := w800715 X
      have w653346 : n * e.w146183 a X () ≤ n * Q (e.lo ()) := Nat.mul_le_mul_left _ w815067.le
      have hsum : (X (e.lo ())).val + n * e.w146183 a X () < (X (e.up ())).val / a := by
        rw [Nat.add_mul, Nat.one_mul] at hX; linarith
      have w597482 : 0 ≤ e.w779102 a n X () := by
        unfold w561867.w779102
        have : (((X (e.lo ())).val + n * e.w146183 a X () : ℕ) : ℤ) < (((X (e.up ())).val / a : ℕ) : ℤ) := by
          exact_mod_cast hsum
        simp only [Nat.cast_add, Nat.cast_mul] at this
        linarith
      have w185478 : e.w779102 a n X () < Q (e.up ()) := by
        unfold w561867.w779102
        have : (((X (e.up ())).val / a : ℕ) : ℤ) < (Q (e.up ()) : ℤ) := by exact_mod_cast w157548
        have h2 : (0 : ℤ) ≤ (n : ℤ) * (e.w146183 a X () : ℤ) := by positivity
        have h3 : (0 : ℤ) ≤ ((X (e.lo ())).val : ℤ) := by positivity
        linarith
      have w436378 : ((e.ex a (n : ℤ) X (e.up ())).val : ℤ) = e.w779102 a n X () := by
        rw [w285892, ZMod.val_intCast, Int.emod_eq_of_lt w597482 (by exact_mod_cast w185478)]
      rw [w436378, w983056 X]
      have w083233 := Nat.div_add_mod (X (e.up ())).val a
      have hz : (a : ℤ) * (((X (e.up ())).val / a : ℕ) : ℤ) + (((X (e.up ())).val % a : ℕ) : ℤ) =
          ((X (e.up ())).val : ℤ) := by exact_mod_cast w083233
      unfold w561867.w779102 w561867.w146183
      simp only [Nat.cast_add, Nat.cast_mul]
      linear_combination -hz
    have w216720 : (0 : ℝ) < T ^ 4 := by positivity
    have w396826 : (0 : ℝ) < Q (e.up ()) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have ha0 : (0 : ℝ) < a := by exact_mod_cast ha.1
    have hn : (n : ℝ) ≤ Hn := by exact_mod_cast hwH
    have w329053 : (0 : ℝ) ≤ Q (e.lo ()) := by positivity
    calc _ ≤ v780494 (fun o => (X' o (e.up ())).val / a < (1 + n) * Q (e.lo ())) :=
          w068157 (fun o h => by by_contra h'; exact h (key _ h'))
      _ = w932335.v780494 (fun y : ZMod (e.w342685 a Q (e.up ())) => y.val / a < (1 + n) * Q (e.lo ())) :=
          w063112.w134808 (w484581 hX' _) (fun y => y.val / a < (1 + n) * Q (e.lo ()))
      _ ≤ ((Finset.range ((1 + n) * Q (e.lo ()) * a)).card : ℝ) / (e.w342685 a Q (e.up ()) : ℕ) :=
          w350114 _ (fun y hy => Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul ha.1).mp hy))
      _ ≤ 2 * (T ^ 4)⁻¹ := by
          rw [Finset.card_range, w357478]
          push_cast
          have w137697 : (1 + n) * (Q (e.lo ()) : ℝ) * T ^ 4 ≤ 2 * Q (e.up ()) := by
            have h1 : (1 + n : ℝ) ≤ 2 * Hn := by linarith
            calc (1 + n) * (Q (e.lo ()) : ℝ) * T ^ 4 ≤ 2 * Hn * Q (e.lo ()) * T ^ 4 := by
                  gcongr
              _ = 2 * (Hn * T ^ 4 * Q (e.lo ())) := by ring
              _ ≤ 2 * Q (e.up ()) := by linarith
          rw [div_le_iff₀ (by positivity)]
          have := mul_le_mul_of_nonneg_right w137697 (inv_nonneg.mpr w216720.le)
          rw [mul_assoc, mul_inv_cancel₀ w216720.ne', mul_one] at this
          nlinarith
  · intro s hs0 w944985
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hs0
    have w388665 : w369767 fun o => e.ex a (n : ℤ) (X' o) (e.up ()) := w484581 hE _
    have key : ∀ Z : Box Q, ¬ (Q (e.up ()) ≤ (Z (e.up ())).val + m * Q (e.lo ())) →
        ((e.w381272 (m : ℤ) Z (e.up ())).val : ℤ) = ((Z (e.up ())).val : ℤ) + (m : ℤ) * ((Z (e.lo ())).val : ℤ) := by
      intro Z w512847
      rw [not_le] at w512847
      have hxl : (Z (e.lo ())).val < Q (e.lo ()) := ZMod.val_lt _
      have w978027 : m * (Z (e.lo ())).val ≤ m * Q (e.lo ()) := Nat.mul_le_mul_left _ hxl.le
      have hlt : (Z (e.up ())).val + m * (Z (e.lo ())).val < Q (e.up ()) := by linarith
      rw [e.w449472]
      have hc : Z (e.up ()) + ((((m : ℤ) * ((Z (e.lo ())).val : ℤ) : ℤ)) : ZMod (Q (e.up ()))) =
          (((((Z (e.up ())).val + m * (Z (e.lo ())).val : ℕ) : ℤ)) : ZMod (Q (e.up ()))) := by
        push_cast; simp
      rw [hc, ZMod.val_intCast, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt)]
      push_cast; ring
    have w216720 : (0 : ℝ) < T ^ 4 := by positivity
    have w396826 : (0 : ℝ) < Q (e.up ()) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hm : (m : ℝ) ≤ Hn := by exact_mod_cast w944985
    calc _ ≤ v780494 (fun o => Q (e.up ()) ≤ (e.ex a (n : ℤ) (X' o) (e.up ())).val + m * Q (e.lo ())) :=
          w068157 (fun o h => by by_contra h'; exact h (key _ h'))
      _ = w932335.v780494 (fun y : ZMod (Q (e.up ())) => Q (e.up ()) ≤ y.val + m * Q (e.lo ())) :=
          w063112.w134808 w388665 (fun y => Q (e.up ()) ≤ y.val + m * Q (e.lo ()))
      _ ≤ ((Finset.Ico (Q (e.up ()) - m * Q (e.lo ())) (Q (e.up ()))).card : ℝ) / (Q (e.up ()) : ℕ) :=
          w350114 _ (fun y hy => Finset.mem_Ico.mpr ⟨Nat.sub_le_iff_le_add.mpr hy, ZMod.val_lt y⟩)
      _ ≤ (T ^ 4)⁻¹ := by
          rw [Nat.card_Ico]
          have hc : ((Q (e.up ()) - (Q (e.up ()) - m * Q (e.lo ())) : ℕ) : ℝ) ≤ m * Q (e.lo ()) := by
            exact_mod_cast tsub_tsub_le
          have w137697 : (m : ℝ) * Q (e.lo ()) * T ^ 4 ≤ Q (e.up ()) := by
            calc (m : ℝ) * Q (e.lo ()) * T ^ 4 ≤ Hn * Q (e.lo ()) * T ^ 4 := by gcongr
              _ = Hn * T ^ 4 * Q (e.lo ()) := by ring
              _ ≤ Q (e.up ()) := hQ
          rw [div_le_iff₀ w396826]
          have := mul_le_mul_of_nonneg_right w137697 (inv_nonneg.mpr w216720.le)
          rw [mul_assoc, mul_inv_cancel₀ w216720.ne', mul_one] at this
          nlinarith

end w920300.w502244.w658928
