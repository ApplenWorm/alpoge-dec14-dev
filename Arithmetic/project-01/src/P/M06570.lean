import P.M16985
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w901613.w546555
open MvPolynomial IntermediateField E291425
open w955610 (v343061)
variable {κ : Type} [Field κ]

theorem w528413 (w311436 : ∀ {κ : Type} [Field κ] {f : v838904 κ 2} {Y : Set (w248617 → κ)}, w050903 f → w007618 Y → w693383 f Y → False) : w335358 := fun w057009 mem w674253 w850621 w513163 κ Ω _ _ _ _ _ _ f d2 P p φ e N Z₂ O kt Y nu w942729 cl w807418 tt fx => by
  have w951349 := fun h => w311436 h w807418 fx
  have w544947 := fun h => (w513163 κ f d2 kt Y cl h w807418 tt).resolve_right w951349
  have fj := (w042895.w647353 f.w854214 f.w258796).1
  by_cases h : w440473 f f.v511422
  · exact w544947 ((w057009 κ f d2 h).resolve_right w951349)
  obtain ⟨E, hE, w544493, w652317⟩ : ∃ E, Prime E ∧ E ∣ f.v511422 ∧ ¬ w440473 f E := by
    by_contra! c
    exact h ⟨fj, fun E a b => (c E a b).2 E a dvd_rfl⟩
  by_cases v : ∀ j, N j {a | aeval (p j a) E = 0}
  swap
  · obtain ⟨j, v⟩ := not_forall.1 v
    obtain ⟨b, hb⟩ := w850621 κ Ω f d2 P p φ e N Z₂ E j nu hE w544493 w652317 v
    exact w544947 ((mem κ f d2 b E hb).resolve_left w652317)
  have k : ∀ i j, N j {a | aeval (p j a) ((f.pow i).pull E) = 0} := fun i => by
    induction i with
    | zero => rwa [v838904.w297655, v838904.w264874]
    | succ i ih =>
      refine fun j => nu.mono j _ _ (fun a ha => ?_) ((nu.pre j _).1 (ih (j + 1)))
      obtain ⟨c, hc⟩ := nu.app j a
      rw [add_comm i 1, w469834, f.v400021] at ha
      exact (congrArg (aeval · _) hc).trans ((w399216 ((f.pow i).w295335 (fj.v873494 w544493).2) c _).trans
        (mul_eq_zero_of_right _ ((f.w506261 _ _).symm.trans ha)))
  have k' : ∀ u j, N j {a | aeval (p j a) (∏ i ∈ Finset.range u, (f.pow i).pull E) = 0} := fun u j => by
    induction u with
    | zero => exact nu.mono j _ _ (fun a ha => absurd ((map_one _).symm.trans ha) one_ne_zero) (v j)
    | succ u ih =>
      rw [Finset.prod_range_succ]
      exact nu.mono j _ _ (fun a ha => mul_eq_zero.1 ((map_mul _ _ _).symm.trans ha)) (nu.union j _ _ ih (k u j))
  exact (w951349 (w674253 κ f d2 _ O E w942729 hE (fj.v873494 w544493) w652317 fun A n u ⟨w, hw⟩ j => nu.mono j _ _ (fun a ha => eq_zero_of_pow_eq_zero
    (n := n) ((map_pow _ _ _).symm.trans ((congrArg _ hw).trans ((map_mul _ _ _).trans (mul_eq_zero_of_left ha _))))) (k' u j))).elim


end w901613.w546555
