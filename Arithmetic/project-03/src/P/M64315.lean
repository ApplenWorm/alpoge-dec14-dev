module
public import P.M03344
public import P.M06258

@[expose] public section

noncomputable section
namespace w439130.v262029.w988133.v645707.v734797
open MvPolynomial w351061 w439130.V.w618655
open Fintype (card)

namespace w587513

def w826246 {γ : Type} (p : MvPolynomial (γ ⊕ Unit) ℤ) : Polynomial (MvPolynomial γ ℤ) :=
  optionEquivLeft ℤ γ (rename (Sum.elim some fun _ => none) p)

theorem w463472 {γ A B : Type} [CommRing A] {_ : Algebra ℤ A} [CommRing B] {_ : Algebra ℤ B} (ψ : A →+* B) (c : γ → A) (t : B)
    (p : MvPolynomial (γ ⊕ Unit) ℤ) :
    aeval (Sum.elim (ψ ∘ c) fun _ => t) p = (((w826246 p).map (aeval c).toRingHom).map ψ).eval t := by
  suffices h : (aeval (R := ℤ) (Sum.elim (ψ ∘ c) fun _ => t)).toRingHom =
      ((Polynomial.evalRingHom t).comp (Polynomial.mapRingHom ψ)).comp
        ((Polynomial.mapRingHom (aeval c).toRingHom).comp
          ((optionEquivLeft ℤ γ : MvPolynomial (Option γ) ℤ →+* Polynomial (MvPolynomial γ ℤ)).comp
            (rename (R := ℤ) (Sum.elim some fun _ => none)).toRingHom)) from RingHom.congr_fun h p
  apply MvPolynomial.ringHom_ext
  · intro r
    simp
  · rintro (j | u) <;> simp

theorem w097572 {F : Type} [Field F] (q : Polynomial F)
    (h : (q.map (algebraMap F (AlgebraicClosure (RatFunc F)))).eval
      (algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F)) RatFunc.X) = 0) : q = 0 := by
  rw [Polynomial.eval_map_algebraMap, Polynomial.aeval_algebraMap_apply, RatFunc.aeval_X_left_eq_algebraMap,
    map_eq_zero_iff _ (algebraMap (RatFunc F) _).injective,
    map_eq_zero_iff _ (IsFractionRing.injective (Polynomial F) (RatFunc F))] at h
  exact h

end w587513

open w587513 in
theorem w067684 : w587513 := by
  intro w990074 γ ι κ F _ _ _ _ _ M g Y c hcard hY
  classical
  have w179842 : card ι ≤ M := by
    rw [Fintype.card_option] at hcard
    omega
  have hbounded : ∀ i, v992012 g (rename w323767 (Y i)) := fun i => w450958.w903527 (hY i) _
  obtain ⟨μ, R, hμ, w104093, hR, w050337⟩ := w990074 (γ ⊕ Unit) ι κ (AlgebraicClosure (RatFunc F)) M g
    (fun i => rename w323767 (Y i))
    (Sum.elim (algebraMap F (AlgebraicClosure (RatFunc F)) ∘ c)
      fun _ => algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F)) RatFunc.X) w179842 hbounded
  have w374607 : (w826246 μ).map (aeval c).toRingHom ≠ 0 := by
    intro h0
    apply w104093
    rw [w463472, h0]
    simp
  have w090005 : ∀ r ∈ R, (w826246 r).map (aeval c).toRingHom = 0 := by
    intro r hr
    have hr0 := (hR r hr).2
    rw [w463472] at hr0
    exact w097572 _ hr0
  have w724196 : w596923 (w439130.v734797.w429958 M g - 1) (w826246 μ) :=
    w450958.w670129 (w450958.w903527 hμ _)
  by_cases hS : w439130.v734797.w721449 (fun i => rename w323767 (Y i))
    (Sum.elim (algebraMap F (AlgebraicClosure (RatFunc F)) ∘ c)
      fun _ => algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F)) RatFunc.X)
  · left
    obtain ⟨t, ht⟩ : ∃ t : Fin (w439130.v734797.w429958 M g + 1),
        ((w826246 μ).map (aeval c).toRingHom).eval ((t : ℕ) : F) ≠ 0 := by
      by_contra hno
      simp only [not_exists, not_not] at hno
      refine w374607 (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
        (f := fun t : Fin (w439130.v734797.w429958 M g + 1) => ((t : ℕ) : F))
        (fun a b hab => Fin.ext (Nat.cast_injective hab)) hno ?_)
      rw [Fintype.card_fin]
      have := (Polynomial.natDegree_map_le (f := (aeval c).toRingHom) (p := w826246 μ)).trans w724196.1
      omega
    refine ⟨t, Nat.lt_succ_iff.mp t.2, ?_⟩
    have w990265 : (algebraMap F (AlgebraicClosure F) ∘ Sum.elim c fun _ : Unit => ((t : ℕ) : F)) =
        Sum.elim (algebraMap F (AlgebraicClosure F) ∘ c) fun _ : Unit => ((t : ℕ) : AlgebraicClosure F) := by
      funext x
      rcases x with j | u <;> simp
    rw [w990265]
    refine (w050337 (AlgebraicClosure F) _ ?_ ?_).2 hS
    · rw [w463472, Polynomial.eval_map_algebraMap,
        ← map_natCast (algebraMap F (AlgebraicClosure F)), Polynomial.aeval_algebraMap_apply,
        Polynomial.coe_aeval_eq_eval]
      exact (map_ne_zero _).2 ht
    · intro r hr
      rw [w463472, w090005 r hr]
      simp
  · right
    refine ⟨w826246 μ, w724196.1.trans (Nat.sub_le _ _),
      fun k => w450958.w586498 (Nat.sub_le _ _) (w724196.2 k), w374607, ?_⟩
    intro y hy
    by_contra w713276
    apply hS
    refine (w050337 (AlgebraicClosure F) (Sum.elim (algebraMap F (AlgebraicClosure F) ∘ c) fun _ => y none)
      ?_ ?_).1 ⟨y ∘ some, fun i => ?_⟩
    · rw [w463472, Polynomial.eval_map_algebraMap]
      exact w713276
    · intro r hr
      rw [w463472, w090005 r hr]
      simp
    · have hcomp : (Sum.elim (Sum.elim (algebraMap F (AlgebraicClosure F) ∘ c) fun _ => y none) (y ∘ some) ∘
          w323767) = Sum.elim (algebraMap F (AlgebraicClosure F) ∘ c) y := by
        funext x
        rcases x with j | _ | l <;> rfl
      have hyi := hy i
      rw [aeval_rename, hcomp]
      simp only [aeval_def, algebraMap_int_eq] at hyi ⊢
      exact hyi

end w439130.v262029.w988133.v645707.v734797
