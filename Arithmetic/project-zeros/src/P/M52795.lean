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

private theorem w117269 : w ∈ U.v602622 ↔ (fun _ : Unit => w) ∈ U.1 := Iff.rfl

theorem w690527 {x : Unit → M.W} : x ∈ U.1 ↔ x () ∈ U.v602622 := Iff.rfl

theorem w319274 (h : U ≤ V) : U.v602622 ≤ V.v602622 := fun _ hw => Sub.v186788.mp h hw

theorem w876561 (h : ∀ w ∈ U.v602622, w ∈ V.v602622) : U ≤ V :=
  Sub.v186788.mpr fun _ hx => w690527.mpr (h _ (w690527.mp hx))

theorem w362631 : w ∈ (U ⊓ V).v602622 ↔ w ∈ U.v602622 ∧ w ∈ V.v602622 := by
  rw [w117269, Sub.v105341, Submodule.mem_inf]; rfl

theorem w039789 : w ∈ (U ⊔ V).v602622 ↔ ∃ a ∈ U.v602622, ∃ b ∈ V.v602622, a + b = w := by
  rw [w117269, Sub.v836936, Submodule.mem_sup]
  exact ⟨fun ⟨y, hy, z, hz, e⟩ => ⟨_, hy, _, hz, congrFun e ()⟩,
    fun ⟨a, ha, b, hb, e⟩ => ⟨_, ha, _, hb, funext fun _ => e⟩⟩

theorem w688056 : w ∈ (U ⊔ V).v602622 ↔ ∃ a ∈ U.v602622, w - a ∈ V.v602622 := by
  simp [w039789, ← eq_sub_iff_add_eq']

theorem w425913 (w : M.W) : w ∈ (⊤ : M.Sub Unit).v602622 := by
  simp [w117269]

theorem w680132 : w ∈ (⊥ : M.Sub Unit).v602622 ↔ w = 0 := by
  simp [w117269, funext_iff]

theorem w677084 {t : Matrix Unit ι R} {A : M.Sub ι} :
    w ∈ (A.map t).v602622 ↔ ∃ x ∈ A.1, v089970 M.W t x () = w := by
  simp [w117269, funext_iff, Unique.forall_iff]

theorem w872898 {f : M.w775052} : w ∈ (U.v945542 f).v602622 ↔ ∃ v ∈ U.v602622, f.1 v = w := by
  rw [w117269, Sub.w046610]
  exact ⟨fun ⟨x, hx, e⟩ => ⟨_, hx, congrFun e ()⟩, fun ⟨v, w573381, e⟩ => ⟨_, w573381, funext fun _ => e⟩⟩

theorem w478419 {f : M.w775052} : w ∈ (U.w884235 f).v602622 ↔ f.1 w ∈ U.v602622 := Iff.rfl
end Sub
end v747052

end w357961
