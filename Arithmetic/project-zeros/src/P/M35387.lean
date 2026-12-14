module
public import P.M92537

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w761928.w297494

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400

variable {Pl w776805 σ : Type} (e : w561867 Pl w776805 σ) {N Q : σ → ℕ}

theorem w995400 [Fintype σ] [DecidableEq σ] [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] {B' : w131897 → Box Q}
    {Z : w131897 → Box N} (h : w369767 (v908891 B' Z)) {T : ℝ} (hT : 0 < T) (hQ : ∀ α, (N α : ℝ) * T ^ 8 ≤ Q α) (π : Pl) :
    v780494 (fun o => w810592 e (B' o) (Z o) π = true) ≤ (T ^ 8)⁻¹ := by
  classical
  let f : Box Q × Box N →+ ZMod (Q (e.lo π)) × ZMod (N (e.lo π)) :=
    { toFun := fun p => (p.1 (e.lo π), p.2 (e.lo π)), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := by
    rintro ⟨x, y⟩
    exact ⟨(Pi.single (e.lo π) x, Pi.single (e.lo π) y), by simp [f]⟩
  have hU : w369767 (⇑f ∘ v908891 B' Z) := h.comp (w904530 f hf)
  have h2 := w063112.w134808 hU
    (fun p : ZMod (Q (e.lo π)) × ZMod (N (e.lo π)) => Q (e.lo π) ≤ p.1.val + p.2.val)
  have h3 : v780494 (fun o => w810592 e (B' o) (Z o) π = true) =
      w357961.w932335.v780494 (fun p : ZMod (Q (e.lo π)) × ZMod (N (e.lo π)) => Q (e.lo π) ≤ p.1.val + p.2.val) := by
    rw [← h2]
    exact w063112.w262259 fun o => by simp [w810592, f]
  have key : ∀ (inst : DecidablePred fun p : ZMod (Q (e.lo π)) × ZMod (N (e.lo π)) =>
      Q (e.lo π) ≤ p.1.val + p.2.val),
      ((Finset.univ.filter fun p : ZMod (Q (e.lo π)) × ZMod (N (e.lo π)) =>
        Q (e.lo π) ≤ p.1.val + p.2.val).card : ℝ) ≤ N (e.lo π) * N (e.lo π) := by
    intro inst
    have hS : (Finset.univ.filter fun p : ZMod (Q (e.lo π)) × ZMod (N (e.lo π)) =>
        Q (e.lo π) ≤ p.1.val + p.2.val) ⊆
        (Finset.univ.filter fun x : ZMod (Q (e.lo π)) => Q (e.lo π) - N (e.lo π) ≤ x.val) ×ˢ Finset.univ := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_product, Finset.mem_filter]
      have h4 := ZMod.val_lt p.2
      have h5 := hp.2
      exact ⟨⟨Finset.mem_univ _, by omega⟩, Finset.mem_univ _⟩
    have hX : (Finset.univ.filter fun x : ZMod (Q (e.lo π)) => Q (e.lo π) - N (e.lo π) ≤ x.val).card ≤
        N (e.lo π) := by
      have h1 := Finset.card_le_card_of_injOn (fun x : ZMod (Q (e.lo π)) => x.val)
        (s := Finset.univ.filter fun x : ZMod (Q (e.lo π)) => Q (e.lo π) - N (e.lo π) ≤ x.val)
        (t := Finset.Ico (Q (e.lo π) - N (e.lo π)) (Q (e.lo π)))
        (fun x hx => by
          simp only [Finset.coe_filter, Finset.mem_coe, Set.mem_ofPred_eq,
            Finset.mem_univ, true_and, Finset.mem_Ico] at hx ⊢
          exact ⟨hx, ZMod.val_lt x⟩)
        (fun x _ y _ hxy => ZMod.val_injective _ hxy)
      rw [Nat.card_Ico] at h1
      omega
    have h7 : ((Finset.univ.filter fun x : ZMod (Q (e.lo π)) => Q (e.lo π) - N (e.lo π) ≤ x.val) ×ˢ
        (Finset.univ : Finset (ZMod (N (e.lo π))))).card ≤ N (e.lo π) * N (e.lo π) := by
      rw [Finset.card_product, Finset.card_univ, ZMod.card]
      exact Nat.mul_le_mul_right _ hX
    have w911673 := (Finset.card_le_card hS).trans h7
    exact_mod_cast w911673
  have w307765 : (0 : ℝ) < Q (e.lo π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have w595136 : (0 : ℝ) < N (e.lo π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have w795835 : 0 < T ^ 8 := by positivity
  rw [h3]
  unfold w357961.w932335.v780494
  rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, div_le_iff₀ (mul_pos w307765 w595136)]
  refine (key _).trans ?_
  rw [inv_mul_eq_div, le_div_iff₀ w795835]
  nlinarith [mul_le_mul_of_nonneg_right (hQ (e.lo π)) w595136.le]

end w920300.v307400.w761928.w297494
