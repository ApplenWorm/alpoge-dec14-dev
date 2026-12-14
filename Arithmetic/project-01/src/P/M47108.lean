import P.M74774
import P.M39144

namespace w892023

open w217432 w123946 w242173.K Matrix
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {M : w870640} [NumberField M]
  {E : ℚ → w340002} {θ : w811617 n → w340002} {Φ : v419327 M →* AddMonoid.End (w811617 n ⧸ w123946.w829584 n)} {θ' : w811617 n' → w340002}
  {Φ' : v419327 M →* AddMonoid.End (w811617 n' ⧸ w123946.w829584 n')} {e : w340002 →+* ℂ} {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ}
  {c c' : ℂ}

omit [DecidableEq n] in
theorem w601887 (a b : w811617 n) : w419095 a b = -w419095 b a := by simp [w419095, dotProduct_comm]

theorem w289458 {l : ℕ} (w702372 : l ≠ 0) {Q : AddSubgroup (w811617 n)} (h : w123946.w829584 n ≤ Q) {x : w811617 n}
    (hx : l • x ∈ w123946.w829584 n) (k : ∀ b ∈ w123946.w829584 n, (∀ y ∈ Q, l • y ∈ w123946.w829584 n → ∃ z : ℤ, w419095 b y = z) →
      ∃ z : ℤ, w419095 x b = z) : x ∈ Q := by
  by_contra c
  obtain ⟨χ, hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (mt (QuotientAddGroup.eq_zero_iff x).1 c)
  let f : w811617 n →+ AddCircle (1 : ℚ) := AddMonoidHom.comp χ (QuotientAddGroup.mk' Q)
  choose s hs using fun i => QuotientAddGroup.mk_surjective (f (Pi.single i (l : ℚ)⁻¹, 0))
  choose t ht using fun i => QuotientAddGroup.mk_surjective (f (0, Pi.single i (l : ℚ)⁻¹))
  have l1 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 w702372
  have key : ∀ y : w811617 n, l • y ∈ w123946.w829584 n → (f y = 0 ↔ ∃ z : ℤ, w419095 y (-(l • t), l • s) = z) := fun y hy => by
    obtain ⟨h1, h2⟩ := w938414.v509008.1 hy
    choose u hu using h1
    choose v w573381 using h2
    replace hu : ∀ i, l * y.1 i = u i := fun i => (nsmul_eq_mul _ _).symm.trans (hu i)
    replace w573381 : ∀ i, l * y.2 i = v i := fun i => (nsmul_eq_mul _ _).symm.trans (w573381 i)
    have e : y = ∑ i, u i • ((Pi.single i (l : ℚ)⁻¹, 0) : w811617 n) +
        ∑ i, v i • ((0, Pi.single i (l : ℚ)⁻¹) : w811617 n) := by
      ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, ← hu, ← w573381] <;>
        field_simp
    have e' : w419095 y (-(l • t), l • s) = ∑ i, u i • s i + ∑ i, v i • t i := by
      simp [w419095, dotProduct, ← hu, ← w573381, mul_assoc, mul_left_comm]
    have : f y = (w419095 y (-(l • t), l • s) : ℚ) := by
      rw [e']
      conv_lhs => rw [e]
      simp only [map_add, map_sum, map_zsmul, ← hs, ← ht]
      simp only [← QuotientAddGroup.mk'_apply, map_add, map_sum, map_zsmul]
    rw [this, AddCircle.coe_eq_zero_iff]
    simp [eq_comm]
  have q : ∀ y ∈ Q, l • y ∈ w123946.w829584 n → ∃ z : ℤ, w419095 (-(l • t), l • s) y = z := fun y a b =>
    ((key y b).1 ((congrArg χ ((QuotientAddGroup.eq_zero_iff y).2 a)).trans (map_zero χ))).elim
      fun z e => ⟨-z, by rw [w601887, e, Int.cast_neg]⟩
  exact hχ ((key x hx).2 (k _ (w255456 fun y a => q y (h a) (nsmul_mem a l)) q))

end w892023
