module

public import P.M22798
public import P.M32419
public import P.M31066

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373.w375489
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w438752 (w : w178017 L) {κ : Type} [Fintype κ] [DecidableEq κ] {q q' q₂ : ℕ} [NeZero q]
    [NeZero q'] [NeZero q₂] (hq₂ : q₂ ≤ q) (X : w131897 → w778835 w.D q') (w975236 : κ → w131897 → w778835 w.D q)
    (w882611 : κ → w131897 → w778835 w.D q₂) (hU' : w369767 (v908891 X fun o k => w882611 k o)) :
    v780494 (fun o => (fun k => w.w425505 1 (w975236 k) (fun o' => -w.w623945 1 X o') o) ≠
             fun k j => (((w.w425505 1 (w882611 k) (fun o' => -w.w623945 1 X o') o j).val : ℕ) : ZMod q)) ≤
      v780494 (fun o => ∃ k j, ((w882611 k o j).val : ℕ) ≠ (w975236 k o j).val) +
        Fintype.card κ * Fintype.card w.D * (q' : ℝ) / q₂ := by
  classical
  have hrep : ∀ (t : w778835 w.D q') (j : w.D), (w.v072991 1).repr (-w136914 (w.v072991 1) t) j = -((t j).val : ℤ) := by
    intro t j
    rw [map_neg, Finsupp.neg_apply, w.w432699]
  refine (v724198.w268309 (B := fun o => ∃ k j, ((w882611 k o j).val : ℕ) ≠ (w975236 k o j).val)
    (C := fun o => ∃ x ∈ (Finset.univ : Finset (κ × w.D)), (w882611 x.1 o x.2).val < (X o x.2).val) ?_).trans ?_
  · intro o h1 h2 h
    apply h
    funext k j
    have e1 : (w882611 k o j).val = (w975236 k o j).val := by
      by_contra w713276
      exact h1 ⟨k, j, w713276⟩
    have e2 : (X o j).val ≤ (w882611 k o j).val := by
      by_contra hlt
      exact h2 ⟨(k, j), Finset.mem_univ _, lt_of_not_ge hlt⟩
    simp only [w178017.w425505, w178017.w623945, w251105, w909024, Pi.add_apply, hrep]
    have hy : w882611 k o j = (((w882611 k o j).val : ℕ) : ZMod q₂) := (ZMod.natCast_zmod_val _).symm
    have hx : w975236 k o j = (((w882611 k o j).val : ℕ) : ZMod q) := by
      rw [e1, ZMod.natCast_zmod_val]
    have h3 : w882611 k o j + (((-((X o j).val : ℤ)) : ℤ) : ZMod q₂) =
        (((w882611 k o j).val - (X o j).val : ℕ) : ZMod q₂) := by
      rw [Nat.cast_sub e2]
      conv_lhs => rw [hy]
      push_cast
      ring
    rw [h3, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt _)), hx,
      Nat.cast_sub e2]
    push_cast
    ring
  · gcongr
    refine (w591437.w521121 _ _).trans ?_
    have hp := w250976.1 hU'
    have w721131 : ∀ x : κ × w.D, v780494 (fun o => (w882611 x.1 o x.2).val < (X o x.2).val) ≤ (q' : ℝ) / q₂ := by
      intro x
      have hE : w369767 fun o => w882611 x.1 o x.2 :=
        w591437.w750216 (((w834876 (E := fun k o => w882611 k o)).1 hp.2.1).1 x.1) x.2
      have hI : Indep (fun o => w882611 x.1 o x.2) (fun o => X o x.2) :=
        hp.2.2.symm.mono (fun o o' e => by simp only at e; rw [show w882611 x.1 o = w882611 x.1 o' from congrFun e x.1])
          (fun o o' e => by rw [e])
      have hb := v724198.w950119 (E := fun o => w882611 x.1 o x.2) (Z := fun o => X o x.2) hE hI
        (fun (u : ZMod q') (v : ZMod q₂) => v.val < u.val) (m := q') (fun o => by
          have hsub : (Finset.univ.filter fun v : ZMod q₂ => v.val < (X o x.2).val).card ≤
              (Finset.range (X o x.2).val).card := by
            refine Finset.card_le_card_of_injOn ZMod.val (fun v w573381 => ?_) (fun v _ v' _ e => ZMod.val_injective _ e)
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at w573381
            simpa using w573381
          rw [Finset.card_range] at hsub
          have h4 : ((Finset.univ.filter fun v : ZMod q₂ => v.val < (X o x.2).val).card : ℝ) ≤ q' := by
            exact_mod_cast hsub.trans (ZMod.val_lt _).le
          convert h4)
      rwa [ZMod.card] at hb
    calc ∑ x ∈ (Finset.univ : Finset (κ × w.D)), v780494 (fun o => (w882611 x.1 o x.2).val < (X o x.2).val)
        ≤ ∑ _x ∈ (Finset.univ : Finset (κ × w.D)), (q' : ℝ) / q₂ := Finset.sum_le_sum fun x _ => w721131 x
      _ = Fintype.card κ * Fintype.card w.D * (q' : ℝ) / q₂ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
        push_cast
        ring

end w920300.v476373.w375489
