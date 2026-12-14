import P.M65686
import P.M05736
import P.M67523

set_option autoImplicit false
namespace w993654
open w399838 w399838.J w494587
theorem v563462 (h : w386345.w632332) {P : Prop} (k : ∀ F, (∀ i ≤ 99, w290201 (w733626^[i] F) ∧ w883958 (w733626^[i] F) ∧ w937554 (w733626^[i] F)) → P) : P :=
  have o : v790910 := ⟨h⟩
  (w801752 (w039236 o)).elim fun S n => use 14 fun F e g l => k (w733626^[900] F) fun i _ => by
    rw [← Function.iterate_add_apply]
    exact ⟨⟨⟨w115076.at g l _ (by decide) (by omega), w157386 e _ (by decide) (by omega)⟩, w039236 o,
      (w861929 o).at g l _ (by decide) (by omega), (w903121 o S n).at g l _ (by decide) (by omega),
      (w378881 o S n).at g l _ (by decide) (by omega)⟩, (w893176 o).at g l _ (by decide) (by omega),
      (w680273 o).at g l _ (by decide) (by omega)⟩
theorem v176675 (h : w386345.w632332) : v274497 := v563462 h fun _ k => w909238.v176675 (w570199 h) _ (k 0 (by decide)).1
theorem w131407 (o : w475972.v790910) : B.w645653 :=
  have v := U.v783589.v888235 o
  B.w891315.w131407 v.n1 (w475972.w217183 o) (w475972.w399431 o) v.w595371 v.p2 v.lv v.w924829 v.w599009 v.al v.w959335 v.w899098 v.ho v.w603763 v.w357546 v.sp v.w925231
theorem v178587 (h : w386345.w632332) : v531393 :=
  have o := w570199 h
  v563462 h fun F k => Q.w151128 (w475972.w730122 o) (w475972.w141179 o) (w475972.w477155 o) (w475972.w857765 o) (w475972.w473316 o)
    (w475972.w077806 o) (w475972.w192680 o) (w475972.w607993 o) (w475972.w707698 o) (w475972.w746918 o) (w131407 o) (w475972.w536811 o)
    (w399838.F.v783589.v657442 o) (w399838.F.v783589.v099498 o) F (k 0 (by decide)).1.w779923.1 (w514551 F ▸ (k 3 (by decide)).2.1) (w532452 F ▸ (k 4 (by decide)).1)
end w993654
