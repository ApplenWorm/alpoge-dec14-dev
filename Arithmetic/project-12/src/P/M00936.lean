import P.M03121

noncomputable section

namespace w439130.w559789.Field

open Classical MvPolynomial w439130.w469703 w439130.w057554 w439130.w559789.w451509 IntermediateField NumberField Height Module
open IsDedekindDomain w208215

namespace w172067

variable {E M : Type} [Field E] [Field M] (i : E →+* M)

theorem w504205 (P : MvPolynomial (Fin 2) E) : (map i P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (MvPolynomial.support_map_subset i P)

theorem w383175 (f : Polynomial ℤ) : map i (up f E) = up f M := by
  unfold up
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k a => simp [Polynomial.aeval_monomial]

theorem w541277 (r : Polynomial E) :
    map i (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) E) r) =
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) M) (r.map i) := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, Polynomial.map_add]
  | monomial k a => simp [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]

theorem w678866 (c : Fin 4 → Fin 3 → ℤ) (j : Fin 4) :
    map i (v957874 c 1 (X 0) (X 1) j : MvPolynomial (Fin 2) E) = v957874 c 1 (X 0) (X 1) j := by
  simp [v957874]

theorem w514791 (n : ℕ) (Q : E → Prop) (Q' : M → Prop) (hQ : ∀ q, Q q → Q' (i q))
    {P : MvPolynomial (Fin 2) E} (h : v364617 n E Q P) : v364617 n M Q' (map i P) :=
  ⟨(w504205 i P).trans h.1, fun m => by rw [coeff_map]; exact hQ _ (h.2 m)⟩

theorem w779469 (n : ℕ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) E) (Q : E → Prop)
    (Q' : M → Prop) (hQ : ∀ q, Q q → Q' (i q)) (P : MvPolynomial (Fin 2) E)
    (h : w439130.w559789.Field.w112121 n f Φ Q P) :
    w439130.w559789.Field.w112121 n f (map i Φ) Q' (map i P) := by
  obtain ⟨h0, r, hr, hd⟩ := h
  refine ⟨w514791 i n Q Q' hQ h0, fun j => (r j).map i, fun j => ?_, ?_⟩
  · rw [← w541277]; exact w514791 i n Q Q' hQ (hr j)
  · have := map_dvd (MvPolynomial.map i) hd
    simpa only [map_add, map_sum, map_mul, map_pow, w541277, w383175] using this

end w172067

theorem w172067 : v743419 := by
  intro n c f E M _ _ i Φ Q Q' hQ hc
  obtain ⟨π, g, h, A, U, r, w274090, hW, hE, hA, hU, w795580, w295639, hr, h1, h2, h3, h4⟩ := hc
  refine ⟨map i π, map i g, map i h, map i A, map i U, r.map i,
    fun a b d => map i (w274090 a b d), ?_⟩
  have w383109 := w172067.w779469 i n f Φ Q Q' hQ
  refine ⟨?_, fun a b d => w383109 _ (hE a b d), w172067.w514791 i n Q Q' hQ hA,
    w172067.w514791 i n Q Q' hQ hU,
    lt_of_le_of_lt (Nat.add_le_add_right (w172067.w504205 i A) _) w795580, w295639.map i, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl <;> exact w383109 _ (hW _ (by simp))
  · rw [← w172067.w541277]; exact w172067.w514791 i n Q Q' hQ hr
  · simpa only [map_sub, map_mul, w172067.w541277] using map_dvd (map i) h1
  · simpa only [map_sub, map_mul, map_pow, w172067.w383175] using map_dvd (map i) h2
  · simpa only [map_sub, map_mul, map_pow, map_sum, w172067.w383175] using map_dvd (map i) h3
  · intro j a
    obtain ⟨w799314, w040426⟩ := h4 j a
    refine ⟨fun ha => ⟨?_, ?_⟩, ?_⟩
    · simpa only [map_sub, map_mul, map_pow, w172067.w383175, w172067.w678866]
        using map_dvd (map i) (w799314 ha).1
    · simpa only [map_sub, map_mul, map_pow, map_add, w172067.w383175, w172067.w678866]
        using map_dvd (map i) (w799314 ha).2
    · simpa only [map_sub, map_mul, map_pow, w172067.w383175] using map_dvd (map i) w040426

end w439130.w559789.Field
