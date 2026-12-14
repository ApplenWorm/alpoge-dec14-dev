module

public import P.M18542

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961
universe u

namespace v747052
variable {R : Type} [CommRing R] {M : v747052.{u} R} {ι : Type} [Fintype ι]

namespace Sub

def v602622 (U : M.Sub Unit) : Submodule R M.W := U.1.comap (LinearMap.pi fun _ => LinearMap.id)

variable {U V : M.Sub Unit} {w : M.W}
theorem w690527 {x : Unit → M.W} : x ∈ U.1 ↔ x () ∈ U.v602622 := Iff.rfl
theorem w319274 (h : U ≤ V) : U.v602622 ≤ V.v602622 := fun _ hw => h hw
theorem w876561 (h : ∀ w ∈ U.v602622, w ∈ V.v602622) : U ≤ V := fun x hx => h (x ()) hx
theorem w362631 : w ∈ (U ⊓ V).v602622 ↔ w ∈ U.v602622 ∧ w ∈ V.v602622 := Iff.rfl
theorem w039789 : w ∈ (U ⊔ V).v602622 ↔ ∃ a ∈ U.v602622, ∃ b ∈ V.v602622, a + b = w :=
  v041526.trans ⟨fun ⟨a, ha, b, hb, e⟩ => ⟨a (), ha, b (), hb, congrFun e ()⟩,
    fun ⟨a, ha, b, hb, e⟩ => ⟨fun _ => a, ha, fun _ => b, hb, funext fun _ => e⟩⟩
theorem w688056 : w ∈ (U ⊔ V).v602622 ↔ ∃ a ∈ U.v602622, w - a ∈ V.v602622 :=
  w039789.trans ⟨fun ⟨a, ha, b, hb, e⟩ => ⟨a, ha, by rwa [← e, add_sub_cancel_left]⟩,
    fun ⟨a, ha, hb⟩ => ⟨a, ha, _, hb, add_sub_cancel a w⟩⟩
theorem w425913 (w : M.W) : w ∈ (⊤ : M.Sub Unit).v602622 := trivial
theorem w680132 : w ∈ (⊥ : M.Sub Unit).v602622 ↔ w = 0 :=
  v860310.trans ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩
theorem w677084 {t : Matrix Unit ι R} {A : M.Sub ι} :
    w ∈ (A.map t).v602622 ↔ ∃ x ∈ A.1, v089970 M.W t x () = w :=
  ⟨fun ⟨x, hx, e⟩ => ⟨x, hx, congrFun e ()⟩, fun ⟨x, hx, e⟩ => ⟨x, hx, funext fun _ => e⟩⟩
theorem w872898 {f : M.w775052} : w ∈ (U.v945542 f).v602622 ↔ ∃ v ∈ U.v602622, f.1 v = w :=
  ⟨fun ⟨x, hx, e⟩ => ⟨x (), hx, congrFun e ()⟩, fun ⟨v, w573381, e⟩ => ⟨fun _ => v, w573381, funext fun _ => e⟩⟩
theorem w478419 {f : M.w775052} : w ∈ (U.w884235 f).v602622 ↔ f.1 w ∈ U.v602622 := Iff.rfl
end Sub
end v747052

end w357961
