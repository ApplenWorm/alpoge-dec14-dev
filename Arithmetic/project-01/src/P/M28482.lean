import P.M94610
set_option autoImplicit false

namespace w341306.w776185
open MvPolynomial
variable {ι S : Type} [Fintype ι] [NormedAddCommGroup S] [InnerProductSpace ℂ S] {X X' Y Y' : Module.End ℂ S}
theorem w513889.v078602 {e e' a a' : ι → Module.End ℂ S} (he : ∀ i, v393366 (e i) (e' i)) (ha : ∀ i, v393366 (a i) (a' i)) (c : ∀ i, Commute (e' i) (a' i)) :
    v393366 (∑ i, e i * a i) (∑ i, e' i * a' i) := fun u v => by
  rw [LinearMap.sum_apply, LinearMap.sum_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(c i).eq, Module.End.mul_apply, Module.End.mul_apply, he i, ha i]
theorem w513889.add (h : v393366 X X') (h' : v393366 Y Y') : v393366 (X + Y) (X' + Y') := fun u v => by
  rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, h u v, h' u v]
theorem w513889.v121055 (h : v393366 X X') (h' : v393366 Y Y') : v393366 (X - Y) (X' - Y') := fun u v => by
  rw [LinearMap.sub_apply, LinearMap.sub_apply, inner_sub_left, inner_sub_right, h u v, h' u v]

theorem w107134 : v602443 → v917016 → w383703 := by
  intro l _ n S _ _ M F
  have l := l n S M
  obtain ⟨⟨a1, a2⟩, ⟨w747348, w583709, w462446, w810668⟩, c1, c2, w915672, w905775⟩ := v952115.all (v952115.w072722 l F) (D := M.D F) (D' := M.D' F) (P := M.P F) (P' := M.P' F) rfl rfl rfl rfl rfl
  exact ⟨w513889.v121055 (w513889.v078602 (fun i => M.w133764.adj (.inl i)) (fun i => M.w818296 (pderiv i F)) fun i => (l.em _ _).2.2.2)
      (w513889.v078602 (fun i => M.w133764.adj (.inr i)) (fun i => (l.w521627 i).symm) fun i => (l.f670928 _ _).2.2.1), w747348,
    w513889.add (w513889.v078602 (fun i => M.w133764.adj (.inl i)) l.w521627 fun i => (l.f670928 _ _).2.2.2)
      (w513889.v078602 (fun i => M.w133764.adj (.inr i)) (fun i => (M.w818296 (pderiv i F)).symm) fun i => (l.em _ _).2.2.1), w583709, w462446, w810668, c1, c2, (add_comm _ _).trans w915672, w905775, a2.trans a1.symm⟩
end w341306.w776185
