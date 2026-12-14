import P.M25323
import P.M30439
import P.M27887
set_option autoImplicit false

noncomputable section
namespace w740347.w821864
open IsLocalRing Filter w955610 E291425 w740347.w821864.M
open w740347.w196953 (w398963)
open w740347.w196953.M (v662648 w155066 v509008 w500014 w623221)
theorem M.v713283 {V : ℕ → ValuationSubring w687479} (hV : ∀ p : ℕ, p.Prime → (V p).valuation p < 1) : w759576 V := fun σ _ P i => by
  have := Fintype.ofFinite σ
  obtain ⟨n, n0, h⟩ := w446126 i
  refine (eventually_gt_atTop n).mono fun p l q t e => ?_
  obtain ⟨t', e1, e2⟩ := w104935 (V p) P fun m => by rw [← e, MvPolynomial.coeff_map]; exact (t.coeff m).2
  rw [MvPolynomial.map_injective _ Subtype.val_injective (e.trans e1.symm), e2]
  exact h p q (Nat.not_dvd_of_pos_of_lt n0 l) _ (hV p q)
theorem M.w510753 (k K : Type) [Field k] [Field K] [Algebra k K] [r : w682062 k K] : w879198 k K := ⟨r.fg, r.reg⟩
theorem v144078 {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k] : v824674 k := by
  obtain ⟨_, V, _, _, hV⟩ := w370779 k
  refine ⟨fun K _ _ => w371044 k V K, v662648 (.of_forall fun p q => (w320304 w762808 q (hV p q)).1.lt),
    fun K _ _ _ a => v662648 ((v509008 (w124146 (w510753 k K)).2 a).mono fun p h q => h _ (w320304 (w510753 k K) q (hV p q)).1),
    fun K K' _ _ _ _ _ _ α => v662648 ((w978106 (w510753 k K) (v713283 hV) (w510753 k K') α).mono fun p h q => h q (hV p q)),
    fun K K' ι _ _ _ _ _ _ _ _ _ g hg => v662648 ?_, fun K ι _ _ _ _ z hz => v662648 ?_⟩
  · obtain ⟨f, b⟩ := w124146 (w510753 k K')
    have := Fintype.ofFinite ι
    filter_upwards [w017912 (w510753 k K') (v713283 hV) b (w510753 k K) hg, eventually_all.2 fun i => v509008 b (g i)] with p h m q o
    have G := w320304 (w510753 k K') q (hV p q)
    lift g to ι → w371044 k V K' p using fun i => m i _ G.1
    exact Fintype.linearIndependent_iff.2 fun c e => w623221 o.w221899.1 (β := o.β) (fun a k => ((congrArg o.β (w155066 _ a)).symm.trans
      (o.w221899.2 a)).trans (w155066 _ ⟨_, k⟩)) (fun c _ l i => (h _ G c i).trans_lt l) c ((Finset.sum_congr rfl fun i _ =>
        congrArg (o.β (c i) * ·) (w155066 _ (g i)).symm).trans e)
  · obtain ⟨f, b⟩ := w124146 (w510753 k K)
    filter_upwards [w500014 b (AlgebraicIndependent.restrictScalars (R := ℤ) Int.cast_injective hz)] with p h q o
    replace h := h _ (w320304 (w510753 k K) q (hV p q)).1
    lift z to ι → w371044 k V K p using h.mem
    rw [show (w398963 (w371044 k V K p) ∘ fun i => (z i : K)) = _ from funext fun i => w155066 _ (z i)]
    let _ : Algebra (ResidueField (w371044 k V k p)) (ResidueField (w371044 k V K p)) := o.β.toAlgebra
    exact w993765 h _
end w740347.w821864
