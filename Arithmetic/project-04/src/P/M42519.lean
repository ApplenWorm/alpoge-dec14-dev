import P.M71758
import P.M00845
import P.M22047
import P.M87602
import P.M36876
import P.M93585
import P.M84169

namespace w439130.v518328

open V.w618655 w705092 w705092.Cone w611278.w681870.w894532

theorem w855094 : w767388 const := by
  have eq : const = w126701^[14] V.w214750.w888625 := by
    rw [const, V.w214750.w888625, ← Function.iterate_add_apply]
  rw [eq]
  exact v262029.w374723.w410618.w394067.1.w812168 14

theorem w146687 {G : ℕ → ℕ} (h₀ : w767388 G) : w568348 :=
  have t := w374723.w818269 (h₀.w812168 3) fun _ h => w673938 _ _ ⟨h₀, h⟩
  w038697 (fun B => w739375.w249184 ℚ B) w001090
    (Cone.w652370.divisors Cone.w652370.present
      (w374723.w652370.w504398 t.w269525 t.w205107 t.w816557)
      (w374723.w652370.w614217 t.w205107 t.dual t.ext))

theorem v420462 : v570895 :=
  have w150829 := w685979 v480369 (w601627 v480369) (w582525 v480369)
  w625894 v480369 (w598536 v480369 (w857732 v480369)) (w965022 v480369) w824880
    (w601627 v480369) w150829 (w114950 v480369) (w387298 v480369 w150829) (w146687 w855094)

theorem w993833 : w960750 :=
  have lift : ∀ {G}, w767388 G → Lift G (w126701 G) := fun h => ⟨h, h.w111181 (i := 1) (by norm_num)⟩
  ⟨w109543 _ v940478.1, w772517 v420462 (lift w855094) v940478.2.1,
    w398213 v420462 (lift w855094) v940478.2.2⟩

end w439130.v518328
