import P.M97327
import P.M20665
import P.M26259
set_option autoImplicit false

namespace w675311.K

theorem w979360.ex (o : w914356) {k E : Type} [Field k] [CharZero k] [Field E] [Algebra k E] (A : Subalgebra k E) (fg : A.FG)
    (fr : IsFractionRing A E) : ∃ 𝓛, w979360.w151962 A 𝓛 := by
  have w379032 := o.w580401 k E A fg
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 fg
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : Module.Finite A (integralClosure A E) := w379032
  have : IsNoetherianRing (integralClosure A E) := Algebra.FiniteType.isNoetherianRing A _
  have : IsFractionRing (integralClosure A E) E := integralClosure.isFractionRing_of_finite_extension E E
  refine ⟨{O | w675311.B.w983214.w859874 (integralClosure A E) O}, fun O h => ⟨⟨h.1, (w675311.w653546.v807956 A 0 (fun _ _ => isIntegral_zero) O h.2).1⟩,
    fun a ha => w675311.B.w983214.w859874.v121055 h (algebraMap A (integralClosure A E) ⟨a, ha⟩)⟩, fun f => ?_,
    fun δ hδ O h => (w675311.w653546.v807956 A δ (o.w980631 k E A fg δ hδ) O h.2).2, fun q hq O hO => ?_⟩
  · obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := integralClosure A E) f
    have w277002 := nonZeroDivisors.ne_zero hb
    refine (w675311.B.w983214.fin (K := E) w277002).subset fun O h => ⟨h.1, fun h1 => h.2 ((h.1.2 _).2 ⟨a, b, h1, ?_⟩)⟩
    exact div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective (integralClosure A E) E)).2 w277002)
  · exact w675311.B.w983214.v509008 (R := A) O (fun r => hO r r.2)
      (w675311.w653546.w499379 A fg w379032 q fun _ _ _ => o.w044104 (integralClosure A E) E q fun O' w269440 h => hq O' ⟨w269440, h⟩)

theorem w863257 : w914356 → w647378 → v420879 := fun o _ _ _ _ _ _ _ _ _ _ _ y μ F w059429 => w979360.v044035 o (w979360.ex o) y μ F w059429

end w675311.K
