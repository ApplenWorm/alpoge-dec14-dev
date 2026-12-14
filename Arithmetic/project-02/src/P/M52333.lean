import P.M40020

namespace w439130.w705092.Order

open Equiv

variable {d : ℕ}

private lemma w177463 {π : Perm (Fin d)} {φ φ' : MulAut (v895175 d)} (h : w076961 π φ) (h' : w076961 π φ') :
    φ = φ' := by
  have : φ.toMonoidHom = φ'.toMonoidHom := PresentedGroup.ext fun i => (h i).trans (h' i).symm
  exact MulEquiv.ext fun g => DFunLike.congr_fun this g

private lemma w857986 : w076961 (1 : Perm (Fin d)) 1 := by
  intro p
  have : (Finset.univ.filter fun q => (1 : Perm (Fin d)) p < q ∧ (1 : Perm (Fin d))⁻¹ q < p) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun q _ h => lt_asymm h.1 (by simpa using h.2)
  rw [this]
  simp [v394181, v333374]

private lemma w373728 {a b x y : Fin d} (hab : (b : ℕ) = a + 1) (h : swap a b x < swap a b y)
    (w713276 : ¬(x = b ∧ y = a)) : x < y := by
  rw [swap_apply_def, swap_apply_def] at h
  split_ifs at h <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega

theorem w410850 : w835874 := by
  intro w664639 w806756 w418712 d
  have hex : ∀ π : Perm (Fin d), ∃ φ : MulAut (v895175 d), w076961 π φ ∧ (∀ g, w077945 (φ g) = w077945 g) ∧
      ∀ P : Finset (Fin d), (∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) →
        φ (v394181 P) = v394181 (P.map π.toEmbedding) := by
    refine w418712 d _ ⟨1, w857986, fun g => rfl, fun P _ => ?_⟩ ?_
    · have hP : P.map (1 : Perm (Fin d)).toEmbedding = P := by
        ext x
        simp only [Finset.mem_map_equiv]
        exact Iff.rfl
      rw [hP]
      rfl
    · rintro π a b hab hlt ⟨ψ, hψ, w734630, w615540⟩
      obtain ⟨φ, hφ⟩ := (w664639 d a b).1 hab
      refine ⟨φ * ψ, ((w664639 d a b).2 φ hφ).2 π ψ hlt hψ, fun g => ?_, fun P hP => ?_⟩
      · rw [MulAut.mul_apply, w806756 d a b φ hφ, w734630]
      · have w347292 : ∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p := fun p hp q hq hqp => by
          refine w373728 hab (hP p hp q hq hqp) ?_
          rintro ⟨h1, h2⟩
          have e1 : q = π⁻¹ b := by rw [← h1]; simp
          have e2 : p = π⁻¹ a := by rw [← h2]; simp
          rw [e1, e2] at hqp
          exact lt_asymm hqp hlt
        have hba : b ∈ P.map π.toEmbedding → a ∈ P.map π.toEmbedding := by
          intro hb
          rw [Finset.mem_map_equiv] at hb ⊢
          by_contra ha
          have := hP _ hb _ ha hlt
          simp [Perm.mul_apply] at this
          rw [Fin.lt_def] at this
          omega
        rw [MulAut.mul_apply, w615540 P w347292, ((w664639 d a b).2 φ hφ).1 _ hba, Finset.map_map]
        rfl
  choose lift hlift w214026 w062637 using hex
  refine ⟨lift, ?_, w214026, w062637⟩
  have key : ∀ π' : Perm (Fin d), ∀ π, w557707 π π' → ∀ ψ, w076961 π ψ → w076961 (π' * π) (lift π' * ψ) := by
    refine w418712 d (fun π' => ∀ π, w557707 π π' → ∀ ψ, w076961 π ψ → w076961 (π' * π) (lift π' * ψ)) ?_ ?_
    · intro π _ ψ hψ
      rw [w177463 (hlift 1) w857986]
      simpa using hψ
    · rintro π' a b hab hlt IH π w081924 ψ hψ
      obtain ⟨φ, hφ⟩ := (w664639 d a b).1 hab
      have h1 : lift (swap a b * π') = φ * lift π' :=
        w177463 (hlift _) (((w664639 d a b).2 φ hφ).2 π' _ hlt (hlift π'))
      have w183246 : w557707 π π' := fun p q hpq hinv => by
        refine w373728 hab (by simpa [Perm.mul_apply] using w081924 p q hpq hinv) ?_
        rintro ⟨h1, h2⟩
        have e1 : π q = π'⁻¹ b := by rw [← h1]; simp
        have e2 : π p = π'⁻¹ a := by rw [← h2]; simp
        rw [e1, e2] at hinv
        exact lt_asymm hinv hlt
      have hlt' : (π' * π)⁻¹ a < (π' * π)⁻¹ b := by
        rcases lt_trichotomy ((π' * π)⁻¹ a) ((π' * π)⁻¹ b) with h | h | h
        · exact h
        · have := (π' * π)⁻¹.injective h
          rw [this] at hab
          omega
        · exfalso
          have := w081924 _ _ h (by simpa [mul_inv_rev, Perm.mul_apply] using hlt)
          simp [mul_inv_rev, Perm.mul_apply] at this
          rw [Fin.lt_def] at this
          omega
      rw [h1, mul_assoc, mul_assoc]
      exact ((w664639 d a b).2 φ hφ).2 _ _ hlt' (IH π w183246 ψ hψ)
  intro π π' h
  exact w177463 (hlift _) (key π' π h (lift π) (hlift π))

end w439130.w705092.Order
