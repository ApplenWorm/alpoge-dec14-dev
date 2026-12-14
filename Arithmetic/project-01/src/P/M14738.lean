import P.M92620

open scoped ENNReal
noncomputable section
namespace w439130.w906888.v602443.w961244
open w357961 NumberField w439130.w906888 w439130.w906888.w682013 w439130.w906888.v602443

namespace w267140

theorem w169230 {a b c e : ℝ≥0∞} (h : a ≤ b + c + e) (hb : b ≠ ∞) (hc : c ≠ ∞) (he : e ≠ ∞) :
    a.toReal ≤ b.toReal + c.toReal + e.toReal := by
  rw [← ENNReal.toReal_add hb hc]
  exact ENNReal.toReal_le_add h (ENNReal.add_ne_top.2 ⟨hb, hc⟩) he

theorem w964517 {A₀ : v746865} {F : Type} [Field F] [NumberField F] (B : w585747 A₀ F)
    (ℓ : Nat.Primes) {a : 𝓞 F} (ha : a ≠ 0) (U V : B.M.Sub Unit) :
    (B.pl ℓ).T.rel (B.w199037 ℓ U) (B.w199037 ℓ V ⊔ B.op ℓ (Matrix.of fun _ _ : Unit => a) (B.pl ℓ).T.o) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (w289466.w895721 _ _ le_sup_right)
  rw [B.w455992 ℓ a U ha]
  exact ENNReal.ofReal_ne_top

end w267140

open w267140 in
theorem w981744 : w497794 → w267140 := by
  intro h A ℓ a U U' V ha hU hU'
  unfold w585747.w928336 w585747.w640768
  exact w169230 (w927660.w859709 _ _ _ _)
    (w964517 A.B ℓ ha U V) (w964517 A.B ℓ ha U' V) ((h A U U' hU hU').1 ℓ)

end w439130.w906888.v602443.w961244
