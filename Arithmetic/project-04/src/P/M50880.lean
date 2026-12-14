import P.M63038
import P.M67452
set_option autoImplicit false
namespace w258468.w758792.S
open MvPolynomial

theorem v939934 (w701802 : w258468.S.w195832) (w853816 : w258468.w273120) : w258468.S.w007594 := by
  intro k _ _ _ ι _ δ T d
  have e : ∀ g : MvPolynomial ι k, aeval (algebraMap _ (FractionRing (MvPolynomial ι k)) ∘ X) g = algebraMap _ _ g := fun g =>
    (aeval_algebraMap_apply _ X g).trans (congrArg _ (aeval_X_left_apply g))
  refine v379607 fun P h => v044035 (K := FractionRing (MvPolynomial ι k)) (fun g a b => ?_) (fun T => (w853816 k _ T fun t => algebraMap _ _ t.1).imp fun _ a => a.2.imp fun _ b =>
    ⟨b.1, b.2.1, b.2.2.2⟩) d P fun x m => h m
  have := w701802 k _ ι (algebraMap _ (FractionRing (MvPolynomial ι k)) ∘ X) g δ (eq_top_iff.2 fun z _ => by
    obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial ι k) z
    exact (IntermediateField.mem_adjoin_range_iff _ _ _).2 ⟨p, q, by rw [e, e]⟩) a
  rw [funext fun i => e (g i)] at this
  exact this b
end w258468.w758792.S
