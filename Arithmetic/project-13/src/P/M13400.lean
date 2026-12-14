import P.M13222

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w514021
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013 w357961.w904492

namespace w098432
variable {A : v166225} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F}

theorem v187697 (C : A.w569116 k R H N z) {s : A.v129527} (hs : ∀ v, s ≠ N v) : C.E.w932892 ((s : A.F), 1) := by
  refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
  have e : C.E.v957874 v ((s : A.F), 1) = (s : A.F) - (N v : A.F) := by
    simp [w904492.v999155.v957874, C.E.cast v, C.w858857 v, w837720, w353126.v272779, sub_eq_add_neg]
  rw [e, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))

theorem fin (C : A.w569116 k R H N z) {s : A.v129527} (hs : ∀ v, s ≠ N v) : A.w152852 (C.v892529 s) := by
  have hp := v187697 C hs
  rw [v166225.w569116.v892529, ← C.E.w775319 hp]
  refine ⟨(C.E.w677824.image (·.v892529 ((s : A.F), 1))).subset
    (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [w904492.v999155.w567093, C.E.w515711 _ hp.1]
  exact v747052.v968609.map _ (C.E.w686196 (fun v => (C.E.fin v).2) _ _).1

theorem w155751 (C : A.w569116 k R H N z) {s : A.v129527} (hs : ∀ v, s ≠ N v) :
    w904492.w327685 (C.v892529 s) (k * R) := by
  have hp := v187697 C hs
  have hR : C.E.w492462 = k * R := by simp [w904492.v999155.w492462, C.range]
  rw [v166225.w569116.v892529, ← C.E.w775319 hp, ← hR]
  exact C.E.w093978 hp.1

end w098432

theorem w913301 : w098432 := fun _ _ _ _ _ _ C _ hs =>
    ⟨w098432.fin C hs, w098432.w155751 C hs⟩

end w439130.w906888.v602443.w514021
