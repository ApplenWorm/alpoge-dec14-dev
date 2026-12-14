module
public import P.M88718

@[expose] public section

namespace w439130.v648205.w626428

namespace w403731

theorem v286949 (f : w260135) (z : ℤ × ℤ) : val (-f) z = -val f z := by
  simp [val, ev]

theorem w796962 {f : w260135} {S : Set (ℚ × ℚ)} (h : w731249 f S) : w731249 (-f) S := by
  obtain ⟨H, δ, C, hH, hδ, hb⟩ := h
  refine ⟨H, δ, C, hH, hδ, fun N hN T hT => hb N hN T fun z hz => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hT z hz
  exact ⟨h1, h2, by simpa [v286949] using h3⟩

end w403731

open w403731 in
theorem w945186 : w223471 := by
  intro hW w833363 w415848 w097116 w611706 w762939 w630093 f hf
  obtain ⟨hmaps, hinj, hsurj⟩ := hf
  have hInj : Function.Injective (val f) := fun a b h => hinj (Set.mem_univ a) (Set.mem_univ b) h
  have hpre : ∀ m : ℤ, ∃ z, val f z = m := fun m => by
    obtain ⟨z, -, hz⟩ := hsurj ⟨m, rfl⟩
    exact ⟨z, hz⟩
  rcases hW f with hS | hL | hT | ⟨hQ, -⟩
  · obtain ⟨L, n₀, hL⟩ := w833363 f Set.univ (Or.inr rfl) hS fun n => by
      obtain ⟨z, hz⟩ := hpre n
      exact ⟨z, Set.mem_univ _, by simpa using hz⟩
    obtain ⟨L', n₁, hL'⟩ := w833363 (-f) Set.univ (Or.inr rfl) (w796962 hS) fun n => by
      obtain ⟨z, hz⟩ := hpre (-n)
      exact ⟨z, Set.mem_univ _, by simp [v286949, hz]⟩
    choose pt w167635 using hpre
    obtain ⟨x, y, hxy⟩ := w415848 (L ∪ L' ∪ (Finset.Ioo (-(n₁ : ℤ)) n₀).image
      fun m => (Polynomial.C ((pt m).1 : ℚ), Polynomial.C ((pt m).2 : ℚ)))
    obtain ⟨m, hm⟩ := hmaps (Set.mem_univ ((x : ℤ), (y : ℤ)))
    by_cases h0 : (n₀ : ℤ) ≤ m
    · obtain ⟨l, hl, z, -, hz, w475613⟩ := hL m.toNat (by omega)
      have e : ((m.toNat : ℕ) : ℚ) = m := by
        rw [show ((m.toNat : ℕ) : ℚ) = ((m.toNat : ℤ) : ℚ) by norm_cast,
          Int.toNat_of_nonneg (by omega)]
      have w172296 : z = ((x : ℤ), (y : ℤ)) := hInj (by linarith)
      subst w172296
      exact hxy l (by simp [hl]) _ (by simpa using w475613)
    by_cases h1 : m ≤ -(n₁ : ℤ)
    · obtain ⟨l, hl, z, -, hz, w475613⟩ := hL' (-m).toNat (by omega)
      have e : (((-m).toNat : ℕ) : ℚ) = -m := by
        rw [show (((-m).toNat : ℕ) : ℚ) = (((-m).toNat : ℤ) : ℚ) by norm_cast,
          Int.toNat_of_nonneg (by omega)]
        push_cast
        ring
      rw [v286949] at hz
      have w172296 : z = ((x : ℤ), (y : ℤ)) := hInj (by linarith)
      subst w172296
      exact hxy l (by simp [hl]) _ (by simpa using w475613)
    · have hp : pt m = ((x : ℤ), (y : ℤ)) := hInj (by rw [w167635, hm])
      refine hxy _ (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨m, Finset.mem_Ioo.2 ⟨by omega, by omega⟩, rfl⟩)) 0 ?_
      simp [hp]
  · exact w097116 f Set.univ hL fun a _ b _ h => hInj h
  · obtain ⟨n, hn⟩ := w630093 f (w762939 f hT)
    obtain ⟨z, hz⟩ := hpre n
    exact hn ⟨z, by simpa using hz⟩
  · exact w611706 f hQ hInj

end w439130.v648205.w626428
