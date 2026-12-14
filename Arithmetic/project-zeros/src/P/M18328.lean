module

public import P.M51188

@[expose] public section

noncomputable section

namespace w920300.w502244.w902807

open w883580 w357961 w357961.w080701

theorem w826684 (U : ℕ) [NeZero U] (k : ℕ) [DecidablePred fun a : ZMod U => U ≤ a.val + k] :
    (Finset.univ.filter fun a : ZMod U => U ≤ a.val + k).card ≤ k := by
  calc _ ≤ (Finset.Ico (U - k) U).card := by
        apply Finset.card_le_card_of_injOn ZMod.val
        · intro a ha
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Finset.coe_Ico,
            Set.mem_Ico] at ha ⊢
          exact ⟨by omega, ZMod.val_lt a⟩
        · intro a _ b _ hab
          exact ZMod.val_injective U hab
    _ ≤ k := by rw [Nat.card_Ico]; omega

theorem w958763 (U : ℕ) [NeZero U] (k : ℕ) [DecidablePred fun a : ZMod U => a.val < k] :
    (Finset.univ.filter fun a : ZMod U => a.val < k).card ≤ k := by
  calc _ ≤ (Finset.range k).card := by
        apply Finset.card_le_card_of_injOn ZMod.val
        · intro a ha
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Finset.coe_range,
            Set.mem_Iio] at ha ⊢
          exact ha
        · intro a _ b _ hab
          exact ZMod.val_injective U hab
    _ = k := Finset.card_range k

theorem w603861 {U : ℕ} [NeZero U] {Γ : Type} [Fintype Γ] (A : w131897 → ZMod U) (B : w131897 → Γ)
    (h : w369767 fun o => (A o, B o)) (Q : ZMod U → Γ → Prop) [DecidableRel Q]
    {G : ℕ} (hQ : ∀ b, (Finset.univ.filter fun a : ZMod U => Q a b).card ≤ G) :
    v780494 (fun o => Q (A o) (B o)) ≤ (G : ℝ) / U := by
  classical
  refine (w063112.w134808 h (fun p : ZMod U × Γ => Q p.1 p.2)).trans_le ?_
  have hc : (Finset.univ.filter fun p : ZMod U × Γ => Q p.1 p.2).card ≤ G * Fintype.card Γ := by
    rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
    calc _ ≤ ∑ _b : Γ, G := Finset.sum_le_sum fun b _ => by
            have hb := hQ b
            rw [Finset.card_filter] at hb
            convert hb
      _ = G * Fintype.card Γ := by simp [mul_comm]
  have hU : (0 : ℝ) < U := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne U)
  unfold w932335.v780494
  rw [Fintype.card_prod, ZMod.card]
  rcases Nat.eq_zero_or_pos (Fintype.card Γ) with h0 | h0
  · rw [h0, mul_zero, Nat.cast_zero, div_zero]
    exact div_nonneg (Nat.cast_nonneg _) hU.le
  · have hΓ : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast h0
    rw [div_le_div_iff₀ (by push_cast; positivity) hU]
    have hc' : ((Finset.univ.filter fun p : ZMod U × Γ => Q p.1 p.2).card : ℝ) ≤
        G * Fintype.card Γ := by exact_mod_cast hc
    push_cast
    calc _ ≤ ((G : ℝ) * Fintype.card Γ) * U := mul_le_mul_of_nonneg_right (by convert hc') hU.le
      _ = _ := by ring

theorem w924666 {U : ℕ} [NeZero U] {Γ : Type} [Fintype Γ] (A : w131897 → ZMod U) (B : w131897 → Γ)
    (h : w369767 fun o => (A o, B o)) (g : Γ → ℕ) {G : ℕ} (hg : ∀ b, g b ≤ G) :
    v780494 (fun o => U ≤ (A o).val + g (B o)) ≤ (G : ℝ) / U := by
  classical
  exact w603861 A B h (fun a b => U ≤ a.val + g b) fun b => by
    convert (w826684 U (g b)).trans (hg b)

theorem w610781 {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    (X : w131897 → Box q) (hX : w369767 X) {α β : σ} (hαβ : α ≠ β) : w369767 fun o => (X o α, X o β) := by
  let f : Box q →+ ZMod (q α) × ZMod (q β) := (Pi.evalAddMonoidHom _ α).prod (Pi.evalAddMonoidHom _ β)
  have hf : Function.Surjective f := fun c => ⟨Pi.single α c.1 + Pi.single β c.2, by
    ext <;> simp [f, hαβ, hαβ.symm]⟩
  exact hX.comp (w904530 f hf)

theorem w213224 {U : ℕ} [NeZero U] {Γ : Type} [Fintype Γ] (A : w131897 → ZMod U) (B : w131897 → Γ)
    (h : w369767 fun o => (A o, B o)) (g : Γ → ℕ) {G : ℕ} (hg : ∀ b, g b ≤ G) {P : w131897 → Prop}
    (hP : ∀ o, P o → (A o).val < g (B o)) : v780494 P ≤ (G : ℝ) / U := by
  classical
  calc v780494 P ≤ v780494 (fun o => (A o).val < g (B o)) := 
        MeasureTheory.measureReal_mono fun o ho => hP o ho
    _ ≤ _ := w603861 A B h (fun a b => a.val < g b) fun b => by
        convert (w958763 U (g b)).trans (hg b)

end w920300.w502244.w902807
