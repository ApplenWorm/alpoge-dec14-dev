import P.M35333

open scoped BigOperators
noncomputable section
namespace w439130.w906888.v602443
open w357961 NumberField w439130.w906888 w439130.w906888.w682013

variable {A₀ : v746865} {F : Type} [Field F] [NumberField F] (B : w585747 A₀ F)

private theorem w964517 (ℓ : Nat.Primes) {a : 𝓞 F} (ha : a ≠ 0)
    (U U' : B.M.Sub Unit) :
    (B.pl ℓ).T.rel (B.w199037 ℓ U) (B.w199037 ℓ U' ⊔ B.op ℓ (Matrix.of fun _ _ : Unit => a)
        (B.pl ℓ).T.o) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (w289466.w895721 _ _ le_sup_right)
  rw [B.w455992 ℓ a U ha]
  exact ENNReal.ofReal_ne_top

private theorem w912751 (ℓ : Nat.Primes) {a : 𝓞 F} (ha : a ≠ 0) (U U' w070701 : B.M.Sub Unit) :
    B.w928336 ℓ a U w070701 ≤ B.w928336 ℓ a U U' + B.w928336 ℓ a U' w070701 := by
  unfold w585747.w928336
  set o := B.op ℓ (Matrix.of fun _ _ : Unit => a) (B.pl ℓ).T.o
  have hsup : (B.pl ℓ).T.rel (B.w199037 ℓ U' ⊔ o) (B.w199037 ℓ w070701 ⊔ o) ≤
      (B.pl ℓ).T.rel (B.w199037 ℓ U') (B.w199037 ℓ w070701 ⊔ o) := by
    have h := w289466.w650781 (B.pl ℓ).T.tow924590 (B.w199037 ℓ U') (B.w199037 ℓ w070701 ⊔ o) o
    rwa [sup_assoc, sup_idem] at h
  have hle : (B.pl ℓ).T.rel (B.w199037 ℓ U) (B.w199037 ℓ w070701 ⊔ o) ≤
      (B.pl ℓ).T.rel (B.w199037 ℓ U) (B.w199037 ℓ U' ⊔ o) + (B.pl ℓ).T.rel (B.w199037 ℓ U') (B.w199037 ℓ w070701 ⊔ o) :=
    (w289466.w668624 _ _ (B.w199037 ℓ U' ⊔ o) _).trans (add_le_add le_rfl hsup)
  rw [← ENNReal.toReal_add (w964517 B ℓ ha U U')
      (w964517 B ℓ ha U' w070701)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨w964517 B ℓ ha U U', w964517 B ℓ ha U' w070701⟩) hle

theorem w235917 : w970708 := by
  intro A q a U U' w070701 ha
  unfold w585747.w955899
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (w912751 A.B ℓ ha U U' w070701) (Real.log_natCast_nonneg _)

end w439130.w906888.v602443
