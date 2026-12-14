import P.M60290
import P.M75664

set_option autoImplicit false
noncomputable section
namespace w581521.v405338.w664428
open Set w581521.v568754

theorem v343061 : w198690 := fun v cone w976714 w858088 ⟨S⟩ D Γ M M0 l le => by
  classical
  have m : ∀ N, N ∣ 3 * M → D.w499190 (3 * M) ≤ D.w499190 N := fun N d γ g => ((v.lv D N).1 γ).2 ⟨v905798 v.lv g, fun i j =>
    (Int.natCast_dvd_natCast.2 d).trans ((((v.lv D _).1 γ).1 g).2 i j)⟩
  have p : 0 < 3 * M := Nat.mul_pos three_pos M0
  have f : ∀ H ≤ D.w499190 1, ((D.w499190 (3 * M)).subgroupOf H).FiniteIndex := fun H h => ⟨fun z => ((v.w899098 D).1 _ p).2.1
    (Subgroup.relIndex_eq_zero_of_le_right h z)⟩
  obtain ⟨w, u, G⟩ := v392561 v.lv v.ho v.nu cone w976714 ((S.C D).base 3 three_pos dvd_rfl).1 ((S.C D).base _ p (dvd_mul_right 3 M)).1
    ⟨m 3 (dvd_mul_right 3 M), f _ fun _ g => w648609 v.lv (v905798 v.lv g)⟩ ((m M (dvd_mul_left M 3)).trans l)
    fun y h => ⟨w633310 v.a2 v.w059456 w858088 _ three_pos dvd_rfl h, w633310 v.a2 v.w059456 w858088 _ p (dvd_mul_right 3 M) h⟩
  have := f Γ le
  obtain ⟨N, t, T⟩ := G.norm v.lv v.ho v.nu le fun γ g y => w712161 v.lv v.w924829 v.w599009 v.w059456 (le g)
  obtain ⟨r, t, T⟩ := T.fin
  exact ⟨r, _, t, ⟨fun i => ⟨w807794 v.nu (T.w357546 i).1 (T.w357546 i).2.2, (T.w357546 i).2.1⟩, T.ne, T.sep⟩, fun i => (T.w357546 i).2.2,
    fun y h => (T.alg y h).v964276⟩
end w581521.v405338.w664428
