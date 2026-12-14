import P.M20521

set_option autoImplicit false
noncomputable section
namespace w581521.w418758.w999878
open Matrix Complex w260135 w581521.L
open w810138 (v460876 w300491 w613553 w040329 w814766 w499241)
open Lie (w059037)

variable {D : w063846} {g g' : ℕ} {y : w295602 D.n ℝ} {U : w508236 D.n} {ρ : w295602 D.n ℚ →ₗ[ℚ] v460876 g ℚ} {τ : w300491 g} {i : v460876 g ℚ}

theorem w049308 (w924829 : F.w311857) (h : w265173 y U ρ τ i) : w040329 τ ∈ Algebra.adjoin ℝ (w342685 ℝ '' insert i (ρ '' U)) := by
  obtain ⟨a, a1, a2⟩ := (w924829 D U y h.re.1.1).2.2.1
  refine Algebra.adjoin_le ?_ (h.w040329 a a1 a2)
  rintro _ (rfl | rfl)
  · exact w916532 a a1
  · exact Algebra.subset_adjoin ⟨_, .inl rfl, rfl⟩

theorem w628349 (l1 : w810138.v804937) (w924829 : F.w311857) : w590087 := fun D g => ⟨0, fun y U ρ τ i h => by
  have t := h.re.2.1
  have p := ((l1 g).1 _ t).2.2.1
  have w010438 : ∀ b ∈ w413114 U ρ i, w342685 ℝ b * w040329 τ = w040329 τ * w342685 ℝ b ∧ v201174 b ∈ w413114 U ρ i := fun b m =>
    ⟨(w542506 (w049308 w924829 h) (by rintro _ ⟨c, n, rfl⟩; rw [← map_mul, ← map_mul, m c n])).symm, fun c n => by
      have := w145215 (m c n).symm (w870979 h c n) (w870979 h c n)
      rw [mul_neg, neg_mul, neg_inj] at this
      exact this.symm⟩
  refine ⟨?_, w318890 p fun b m => ⟨_, Algebra.subset_adjoin ⟨_, (w010438 b m).2, w762776 ℝ b⟩, w404164 l1 t t (w010438 b m).1⟩, w010438,
    fun m l _ m0 => le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)⟩
  · obtain ⟨π, a, b, c⟩ := w349752 (A := (w138673 U ρ i).toSubmodule) (w318890 p fun x m => by
      obtain ⟨z, w617143, w020316⟩ := w671503 (Q := w814766 τ) (s := w342685 ℝ '' insert i (ρ '' U)) (by
        rintro _ ⟨c, n, rfl⟩
        rcases n with rfl | ⟨x, a, rfl⟩
        · refine ⟨_, ?_, w404164 l1 t t (w010438 _ (w460976 h)).1⟩
          rw [← w762776, w870979 h _ (.inl rfl), map_neg]
          exact neg_mem (Algebra.subset_adjoin ⟨_, .inl rfl, rfl⟩)
        · have := (w380681 l1 D g U ρ y τ h.re _ (w663332 a)).1
          rw [w691505, ← mul_neg] at this
          exact ⟨_, neg_mem (w916532 _ (w310131 h.re.1.1 _ (w663332 a))), this⟩)
        (w636137 (fun x m => Algebra.subset_adjoin (Set.mem_image_of_mem _ m)) m)
      exact ⟨z, w199476 w617143, w020316⟩)
    exact ⟨_, _, w279350 π a b c⟩
  · rintro _ (rfl | ⟨x, a, rfl⟩)
    · exact Algebra.subset_adjoin ⟨_, Algebra.subset_adjoin (.inl rfl), rfl⟩
    · exact Subalgebra.smul_mem _ (w199476 (w916532 x a.1)) _
  · rintro _ ⟨a, n, rfl⟩
    refine w636137 ?_ n
    rintro _ (rfl | ⟨x, a, rfl⟩)
    · exact Algebra.subset_adjoin (.inl rfl)
    · obtain ⟨d, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
      have d0 : ((d : ℤ) : ℚ_[l]) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero d)
      have k : (m : ℚ_[l]) • w541791 ρ ℚ_[l] (fun j => ((((d : ℤ) : ℚ) • x) j : ℚ_[l])) ∈ w413139 U ρ i m l :=
        .inr ⟨_, ⟨w431257 (U.smul_mem _ a), fun j => by
          obtain ⟨z, e⟩ := e j
          have : (((d : ℤ) : ℚ) • x) j = (z : ℚ) := by simpa using e.symm
          simp only [this, Rat.cast_intCast]
          exact intCast_mem _ z⟩, rfl⟩
      have k := Subalgebra.smul_mem _ (Algebra.subset_adjoin (R := ℚ_[l]) k) ((m : ℚ_[l]) * (d : ℤ))⁻¹
      rw [w356792, map_smul, show (((d : ℤ) : ℚ) • ρ x).map Rat.cast = _ from w556455 (K := ℚ_[l]) _ _, smul_smul, smul_smul,
        Rat.cast_intCast, mul_assoc, inv_mul_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.2 m0.ne') d0), one_smul] at k
      exact k⟩

end w581521.w418758.w999878
