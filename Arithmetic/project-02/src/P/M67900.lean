import P.M38215

namespace w630365

namespace w743285

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial w387988.w430892

variable {K : w186652} {A : w864268 K} {r n : ℕ} {c : A.w874488 (r + 1)}
  {ρ : Fin n → MvPolynomial (Fin (r + 1)) K} {ω : w473788 ρ} {G : ω.w606158}
  {f : Additive (A.v294081 (algebraMap K v864631)) ≃+ G.v294081 v864631}

theorem w288385 (hρ : v178736 ρ) (hΛ : ∀ b, ω.Λ b = ∅)
    (hf : ∀ P x, (f (.ofMul P)).v753664 x ↔ c.w806029 P x) (y : Fin (r + 1) → v864631) :
    (∃ P, c.w806029 P y) ↔ v915932 ρ y := by
  constructor
  · rintro ⟨P, hP⟩
    have h := (hf P y).2 hP
    exact ⟨w473788.v294081.v753664.v915263 h, w473788.v294081.v753664.v754373 hρ h⟩
  · rintro ⟨hy, w751302⟩
    obtain ⟨o, ho⟩ := Function.ne_iff.1 hy
    obtain ⟨Q, hQ⟩ := w473788.v294081.w345183 (ω := ω) hρ w751302 ⟨o, hΛ o, ho⟩
    refine ⟨(f.symm Q).toMul, (hf _ y).1 ?_⟩
    have e : f (.ofMul (f.symm Q).toMul) = Q := f.apply_symm_apply Q
    rw [e]
    exact hQ

theorem w887413 (hf : ∀ P x, (f (.ofMul P)).v753664 x ↔ c.w806029 P x)
    (P : A.v294081 (algebraMap K v864631)) : ∃ y, c.w806029 P y :=
  ⟨_, (hf P _).1 (w473788.v294081.w627354 (f (.ofMul P)))⟩

theorem w461533 (w634787 : w698173) (hρ : v178736 ρ) (hΛ : ∀ b, ω.Λ b = ∅)
    (hf : ∀ P x, (f (.ofMul P)).v753664 x ↔ c.w806029 P x) {Y : Set A.X.left} (hY : IsClosed Y)
    (w413901 : IsIrreducible Y) (S : Set (MvPolynomial (Fin (r + 1)) K))
    (w052208 : ∀ P y, c.w806029 P y → (Set.range P.left ⊆ Y ↔ ∀ p ∈ S, aeval y p = 0)) :
    w122875 ρ S v864631 := by
  obtain ⟨w579418, w692779⟩ := w634787 K A r c
  have w167635 : ∀ y : Fin (r + 1) → v864631, w947263 ρ S y → ∃ P, c.w806029 P y ∧ Set.range P.left ⊆ Y := by
    intro y hy
    obtain ⟨P, hP⟩ := (w288385 hρ hΛ hf y).2 hy.1
    exact ⟨P, hP, (w052208 P y hP).2 hy.2⟩
  refine ⟨?_, fun p q a b hp hq hpq => ?_⟩
  · by_contra hno
    push_neg at hno
    obtain ⟨x, hx⟩ := w413901.nonempty
    have := w692779 Y ∅ hY isClosed_empty fun P hP => by
      obtain ⟨y, hy⟩ := w887413 hf P
      exact absurd ⟨(w288385 hρ hΛ hf y).1 ⟨P, hy⟩, (w052208 P y hy).1 hP⟩ (hno y)
    exact this hx
  · obtain ⟨w417379, w253622, hp'⟩ := w579418 p a hp
    obtain ⟨w539048, w921384, hq'⟩ := w579418 q b hq
    have hsub : Y ⊆ w417379 ∪ w539048 := w692779 Y _ hY (w253622.union w921384) fun P hP => by
      obtain ⟨y, hy⟩ := w887413 hf P
      have h0 := hpq y ⟨(w288385 hρ hΛ hf y).1 ⟨P, hy⟩, (w052208 P y hy).1 hP⟩
      rw [map_mul] at h0
      rcases mul_eq_zero.1 h0 with h | h
      · exact ((hp' P y hy).2 h).trans Set.subset_union_left
      · exact ((hq' P y hy).2 h).trans Set.subset_union_right
    rcases isPreirreducible_iff_isClosed_union_isClosed.1 w413901.isPreirreducible w417379 w539048 w253622 w921384 hsub with h | h
    · refine .inl fun y hy => ?_
      obtain ⟨P, hP, w768970⟩ := w167635 y hy
      exact (hp' P y hP).1 (w768970.trans h)
    · refine .inr fun y hy => ?_
      obtain ⟨P, hP, w768970⟩ := w167635 y hy
      exact (hq' P y hP).1 (w768970.trans h)

theorem v874040 (A : w864268 K) : IsIrreducible (Set.univ : Set A.X.left) := by
  haveI := A.integral
  haveI := GeometricallyIrreducible.irreducibleSpace_of_subsingleton A.X.hom
  exact IrreducibleSpace.isIrreducible_univ _

theorem w539528 (w634787 : w698173) (hρ : v178736 ρ) (hΛ : ∀ b, ω.Λ b = ∅)
    (hf : ∀ P x, (f (.ofMul P)).v753664 x ↔ c.w806029 P x) : w122875 ρ ∅ v864631 :=
  w461533 w634787 hρ hΛ hf isClosed_univ (v874040 A) ∅ fun _ _ _ => by simp

end w743285

end w630365
