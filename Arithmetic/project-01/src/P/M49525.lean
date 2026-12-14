import P.M89221
set_option autoImplicit false

noncomputable section

open IntermediateField Cardinal

namespace w341306

namespace w046157

theorem w069986 (up : w308315) {A B : Type} [Field A] [CharZero A] [Field B] (e : A →+* B) (s : Function.Surjective e)
    (h : v452669 A) : v452669 B := by
  let _ := e.toAlgebra
  have : Module.Finite A B := Module.Finite.of_surjective (Algebra.linearMap A B) s
  exact up A B h

def w759782 (K : Type) [Field K] : Prop := v452669 K ∧ Countable K ∧ Nonempty (K →+* ℂ)

theorem v791119 (up : w308315) (st : w097548) (k E : Type) [Field k] [Field E] [Algebra k E] (x : E) (h : w759782 k) :
    w759782 k⟮x⟯ := by
  obtain ⟨w942729, co, ⟨φ⟩⟩ := h
  let _ := φ.toAlgebra
  have : CharZero k := φ.charZero
  have c : Countable k⟮x⟯ := by
    rw [← mk_le_aleph0_iff]
    refine (cardinalMk_adjoin_le k {x}).trans (sup_le (sup_le (mk_le_aleph0_iff.2 co) ?_) le_rfl)
    exact mk_le_aleph0_iff.2 (Set.countable_singleton x)
  by_cases a : IsAlgebraic k x
  · have := adjoin.finiteDimensional a.isIntegral
    exact ⟨up k k⟮x⟯ w942729, c, ⟨(IsAlgClosed.lift : k⟮x⟯ →ₐ[k] ℂ).toRingHom⟩⟩
  · obtain ⟨z, hz⟩ : ∃ z : ℂ, Transcendental k z := by
      by_contra n
      refine not_countable_complex ((Algebraic.countable k ℂ).mono fun z _ => ?_)
      by_contra m
      exact n ⟨z, m⟩
    let e := RatFunc.algEquivOfTranscendental x a
    let f := RatFunc.algEquivOfTranscendental z hz
    exact ⟨w069986 up e.toAlgHom.toRingHom e.surjective (st k w942729), c,
      ⟨(k⟮z⟯.val.comp (f.toAlgHom.comp e.symm.toAlgHom)).toRingHom⟩⟩

end w046157

theorem w594492 : w156412 → w308315 → w097548 → w840555 := by
  intro q up st K _ _ fg
  have h : w046157.w759782 (⊤ : IntermediateField ℚ K) := by
    refine induction_on_adjoin_fg (fun L : IntermediateField ℚ K => w046157.w759782 L) ?_ (fun L x h => w046157.v791119 up st L K x h) ⊤ fg
    let e := (botEquiv ℚ K).symm
    exact ⟨w046157.w069986 up e.toAlgHom.toRingHom e.surjective q, e.surjective.countable,
      ⟨(algebraMap ℚ ℂ).comp e.symm.toAlgHom.toRingHom⟩⟩
  exact w046157.w069986 up (⊤ : IntermediateField ℚ K).val.toRingHom (fun x => ⟨⟨x, trivial⟩, rfl⟩) h.1

end w341306
