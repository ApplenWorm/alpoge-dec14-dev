module
public import P.M88718

@[expose] public section

namespace w439130.v648205.w626428

namespace w424243

theorem w717254 {z : ℤ × ℤ} (h : ((z.1 : ℚ), (z.2 : ℚ)) ∈ w483981) :
    ∃ x y : ℕ, z = ((x : ℤ), (y : ℤ)) := by
  have w094685 : (0 : ℚ) ≤ z.1 := h.1
  have w423175 : (0 : ℚ) ≤ z.2 := h.2
  have h1 : 0 ≤ z.1 := by exact_mod_cast w094685
  have h2 : 0 ≤ z.2 := by exact_mod_cast w423175
  exact ⟨z.1.toNat, z.2.toNat, Prod.ext (by simp [h1]) (by simp [h2])⟩

theorem w104133 (x y : ℕ) : ((((x : ℤ) : ℚ)), (((y : ℤ) : ℚ))) ∈ w483981 := by
  simp [w483981]

end w424243

open w424243 in
theorem w835326 : w725853 := by
  intro w668771 w316529 w730398 w185089 w875379 w614938 f ⟨e, he⟩
  by_contra w795580
  have h3 : 3 ≤ f.totalDegree := by omega
  have hinj : Set.InjOn (val f) {z : ℤ × ℤ | ((z.1 : ℚ), (z.2 : ℚ)) ∈ w483981} := by
    intro z hz w hw hzw
    obtain ⟨x, y, rfl⟩ := w717254 hz
    obtain ⟨x', y', rfl⟩ := w717254 hw
    rw [he, he] at hzw
    have hxy : (x, y) = (x', y') := e.injective (by exact_mod_cast hzw)
    simp only [Prod.mk.injEq] at hxy
    rw [hxy.1, hxy.2]
  have hsurj : ∀ n : ℕ, val f (((e.symm n).1 : ℤ), ((e.symm n).2 : ℤ)) = n := by
    intro n
    rw [he]
    simp
  rcases w668771 f h3 with hS | hL | hT | ⟨-, hB⟩
  · obtain ⟨L, n₀, hL⟩ := w316529 f w483981 (Or.inl rfl) hS fun n =>
      ⟨_, w104133 _ _, hsurj n⟩
    classical
    obtain ⟨x, y, hxy⟩ := w730398 (L ∪ (Finset.range n₀).image fun n =>
      (Polynomial.C ((e.symm n).1 : ℚ), Polynomial.C ((e.symm n).2 : ℚ)))
    by_cases hn : e (x, y) < n₀
    · refine hxy _ (Finset.mem_union_right _ (Finset.mem_image.2
        ⟨e (x, y), Finset.mem_range.2 hn, rfl⟩)) 0 ?_
      simp
    · obtain ⟨l, hl, z, hz, w107972, w475613⟩ := hL _ (not_lt.1 hn)
      obtain ⟨x', y', rfl⟩ := w717254 hz
      rw [he] at w107972
      have hxy' : (x', y') = (x, y) := e.injective (by exact_mod_cast w107972)
      simp only [Prod.mk.injEq] at hxy'
      obtain ⟨rfl, rfl⟩ := hxy'
      exact hxy l (Finset.mem_union_left _ hl) _ (by simpa using w475613)
  · exact w185089 f w483981 hL hinj
  · obtain ⟨n, hn⟩ := w614938 f (w875379 f hT)
    exact hn ⟨_, hsurj n⟩
  · refine hB ⟨1, 0, one_pos, fun z hz _ _ => ?_⟩
    obtain ⟨x, y, rfl⟩ := w717254 hz
    rw [he]
    exact_mod_cast Nat.zero_le _

end w439130.v648205.w626428
