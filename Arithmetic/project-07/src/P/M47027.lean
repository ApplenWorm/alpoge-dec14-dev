module
public import P.M50596

@[expose] public section

namespace w439130.v648205.w519749
open w439130.v648205.w626428

private theorem w642851 {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ (k : ℝ) * α) (x y : ℕ) :
    (((((x : ℤ) + k * y : ℤ) : ℚ)), (((y : ℤ) : ℚ))) ∈ w165602 α := by
  refine ⟨by positivity, ?_⟩
  push_cast
  have hx : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hy : (0 : ℝ) ≤ y := Nat.cast_nonneg y
  nlinarith [mul_nonneg hα.le hx, mul_le_mul_of_nonneg_right hk hy]

theorem w581111 : w350709 := by
  intro w730398 w415498 w316529 f α hP
  by_contra w795580
  have h3 : 3 ≤ f.totalDegree := by omega
  have hα : 0 < α := hP.1
  have hinj := hP.2.injOn
  obtain ⟨L, n₀, hL⟩ := w316529 f α hP (w415498 f α hP h3)
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / α)
  have w593438 : 1 ≤ (k : ℝ) * α := (div_le_iff₀ hα).1 hk
  choose g w003901 w247319 using fun m : ℕ => hP.2.surjOn (Set.mem_range_self m)
  classical
  obtain ⟨x, y, hxy⟩ := w730398
    (L.image (fun l => (l.1 - Polynomial.C (k : ℚ) * l.2, l.2)) ∪
      (Finset.range n₀).image fun m =>
        (Polynomial.C (((g m).1 : ℚ) - k * (g m).2), Polynomial.C ((g m).2 : ℚ)))
  have w105227 : ((x : ℤ) + k * y, (y : ℤ)) ∈ {z : ℤ × ℤ | ((z.1 : ℚ), (z.2 : ℚ)) ∈ w165602 α} :=
    w642851 hα w593438 x y
  obtain ⟨n, hn⟩ := hP.2.mapsTo w105227
  by_cases hlt : n < n₀
  · have hg : g n = ((x : ℤ) + k * y, (y : ℤ)) :=
      hinj (w003901 n) w105227 (by rw [w247319 n, hn])
    refine hxy _ (Finset.mem_union_right _ (Finset.mem_image.2
      ⟨n, Finset.mem_range.2 hlt, rfl⟩)) 0 ?_
    simp only [Polynomial.eval_C, hg]
    push_cast
    ring_nf
  · obtain ⟨l, hl, z, hz, w107972, w475613⟩ := hL n (not_lt.1 hlt)
    have w042980 : z = ((x : ℤ) + k * y, (y : ℤ)) := hinj hz w105227 (by rw [w107972, hn])
    subst w042980
    simp only [Prod.mk.injEq] at w475613
    refine hxy _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨l, hl, rfl⟩)) n ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, w475613.1, w475613.2]
    push_cast
    ring_nf

end w439130.v648205.w519749
