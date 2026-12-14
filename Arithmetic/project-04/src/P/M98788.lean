import P.M33989
import P.M81897

set_option autoImplicit false
namespace w258468.w453556.W
open MvPolynomial IntermediateField Set
theorem w059429 (w676138 : w803620.w846000) (w102785 : w803620.w866873) (w420516 : w803620.w494866) (w107538 : w803620.w951829) : w258468.W.w943397 := by
  intro k K _ _ _ _ fg σ _ _ z D w357546 ι _ x top s y i _ rel sub
  have poly := fun (tb : IsTranscendenceBasis k y) θ (m : θ ∈ Submodule.span k (range x)) => (rel (Fintype.card (Option σ)) (by
      choose J w513829 using range_subset_iff.1 sub
      rw [Fintype.card_option]
      exact Nat.succ_le_succ (Fintype.card_le_of_injective J fun a b e => tb.1.injective ((w513829 a).symm.trans ((congrArg x e).trans (w513829 b)))))
    ((fun o : Option σ => o.elim θ y) ∘ (Fintype.equivFin _).symm) (fun j => by
      rw [Function.comp_apply]
      cases (Fintype.equivFin (Option σ)).symm j with
      | none => exact m
      | some a => exact Submodule.subset_span (sub ⟨a, rfl⟩))
    fun q => (AlgebraicIndependent.option_iff.1 ((algebraicIndependent_equiv _).1 q)).2 (tb.isAlgebraic.1 θ)).elim fun A h =>
      opt (A := rename (Fintype.equivFin (Option σ)).symm A) (s := s) (θ := θ) (y := y) ((map_ne_zero_iff _ (rename_injective _ (Equiv.injective _))).2 h.1)
        ((totalDegree_rename_le _ _).trans h.2.1) ((aeval_rename _ _ _).trans h.2.2)
  refine ⟨?_, fun O π d u => ?_⟩
  · rcases eq_empty_or_nonempty {O | w803620.w220459 k O y i} with e | ⟨O, d⟩
    · simp [e]
    obtain ⟨_, l⟩ := dim top d.1 (poly d.1)
    exact (w361913 fun O d => (w420516 k K fg σ O y i d).1.imp fun _ h => h.2).trans (Nat.cast_le.2 l)
  obtain ⟨_, l⟩ := dim top d.1 (poly d.1)
  have w899098 := v498322 d u l
  have w747348 : ∀ p ≠ (0 : MvPolynomial σ k), ∀ n, p.totalDegree ≤ n → O.valuation π ^ (s * n) ≤ O.valuation (aeval y p) := fun p p0 n h => by
    obtain ⟨a, la, e⟩ := v121985 y i _ p p0 (Nat.lt_succ_self _)
    rw [e O d, pow_mul]
    exact (pow_le_pow_left' w899098 n).trans (pow_le_pow_right_of_le_one' d.2.1.le (la.trans h))
  refine ⟨fun p p0 => w747348 p p0 _ le_rfl, fun a a0 => (le_total 1 (O.valuation (x a))).elim (pow_le_one' u.2.1.le _).trans fun q => ?_, fun w hw => ?_⟩
  · obtain ⟨Q, w828684, -, c, e⟩ := poly d.1 _ (Submodule.subset_span ⟨a, rfl⟩)
    obtain ⟨m, n, t, m0, -, t0, -, e⟩ := v224196 O d.1.1 w828684 a0 e
    exact (w747348 _ m0 s (c m)).trans (e.le.trans ((mul_le_of_le_one_left' (w389279 d _)).trans ((pow_le_pow_right_of_le_one' q t0).trans_eq (pow_one _))))
  · obtain ⟨w726233, -, -, up, -⟩ := w102785 k K fg σ O y i d
    obtain ⟨-, D', f', c, w374330⟩ := w069090.w537204 w676138 w107538 w357546 (up π u) (by rwa [Function.update_self])
    have e := w069090.w215508 f'.dual i (y i)
    rw [Function.update_idem, Function.update_eq_self] at e
    have a := (O.valuation_le_one_iff _).2 (w069090.v345744 (D := D') w 1 fun a b => (one_mul (D' a (w b))).symm ▸ w374330 a _ (hw b))
    have b := w069090.drop w726233.2 (w374330 i) u (by simpa using f'.dual i i) ((pow_le_pow_right_of_le_one' u.2.1.le s.le_succ).trans w899098) d.2.1
    simp only [Pi.one_apply, Finset.prod_const_one, one_mul] at a
    rw [c w, c y, e, map_mul, map_mul, map_mul, map_pow, mul_left_comm]
    exact mul_le_mul' le_rfl ((mul_le_of_le_one_right' a).trans b)
end w258468.w453556.W
