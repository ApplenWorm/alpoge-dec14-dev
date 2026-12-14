import P.M97399
import P.M28617
import P.M50659
set_option autoImplicit false

noncomputable section
namespace w740347.w196953
open MvPolynomial Filter IsLocalRing w955610 E291425 M
theorem M.v713283 : w759576 := w292663 fun σ _ P i => by
  have := Fintype.ofFinite σ
  refine (w446126 i).imp fun n h => ⟨h.1, fun p q l V v => (congrArg Irreducible ?_).mp (h.2 p q l V v)⟩
  rw [w296764, support_map_of_injective _ (Int.castRingHom w687479).injective_int]
  conv_rhs => rw [P.as_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_monomial, coeff_map]
  exact congrArg _ ((dif_pos (intCast_mem V _)).trans (map_intCast (residue V) _))
theorem M.w510753 (K : Type) [Field K] [r : w682062 K] : w065719 K := w055819 r.fg r.reg
theorem M.w155066 {K : Type} [Field K] (O : ValuationSubring K) (a : O) : w398963 O a = residue O a := dif_pos a.2
theorem M.v662648 {P : ℕ → Prop} (h : ∀ᶠ p in atTop, p.Prime → P p) : ∀ᶠ p in w727035, P p := eventually_inf_principal.2 h
theorem v144078 : v824674 := by
  refine ⟨@W, v662648 (.of_forall fun p q => (w648733 w506339 q).lt), fun K _ _ a => v662648 ((v509008 (w718644 (w510753 K)).2 a).mono fun p h q => h _ (w648733 (w510753 K) q)),
    fun K K' _ _ _ _ α => v662648 (w215020 (w510753 K) v713283 (w510753 K') α), fun K K' ι _ _ _ _ _ _ g hg => v662648 ?_, fun K ι _ _ _ z hz => v662648 ?_⟩
  · obtain ⟨f, b⟩ := w718644 (w510753 K')
    have := Fintype.ofFinite ι
    filter_upwards [v777704 (w510753 K') v713283 b (w510753 K) hg, eventually_all.2 fun i => v509008 b (g i)] with p h m q o
    lift g to ι → W K' p using fun i => m i _ (w648733 (w510753 K') q)
    exact Fintype.linearIndependent_iff.2 fun c e => w623221 o.w221899.1 (β := o.β) (fun a k => ((congrArg o.β (w155066 _ a)).symm.trans
      (o.w221899.2 a)).trans (w155066 _ ⟨_, k⟩)) (h _ (w648733 (w510753 K') q)) c ((Finset.sum_congr rfl fun i _ =>
        congrArg (o.β (c i) * ·) (w155066 _ (g i)).symm).trans e)
  · obtain ⟨f, b⟩ := w718644 (w510753 K)
    filter_upwards [w500014 b (AlgebraicIndependent.restrictScalars (R := ℤ) Int.cast_injective hz)] with p h q o
    replace h := h _ (w648733 (w510753 K) q)
    lift z to ι → W K p using h.mem
    rw [show (w398963 (W K p) ∘ fun i => (z i : K)) = _ from funext fun i => w155066 _ (z i)]
    exact @w413139.v163401 _ _ _ _ _ _ h _ (w648733 w506339 q).w532367 o.β.toAlgebra
end w740347.w196953
