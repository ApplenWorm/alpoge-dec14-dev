import P.M88619

set_option autoImplicit false
noncomputable section
namespace w581521.w608183.w123324
open Matrix L
open w692049 (w962158 w277309)
open W (w039537 v699051)
theorem set : w765474 := fun D D₁ F ε q b _ Γ M n R X hn lv hR w838305 w388578 w125775 w162929 => by
  obtain ⟨s, q0, ⟨⟨d, d0, d1, d2⟩, w583709, w462446, w810668, w623347, w355749⟩, -, ce⟩ := b.w910061
  refine ⟨s, hn, lv, w838305, w125775, ?_, _, q, ⟨⟨d, d0, d1.trans q0, d2⟩, w583709, w462446, w810668, w623347, w355749⟩, w388578, fun α h => ?_⟩
  · obtain e | e := (b.v159054 R).card.eq_zero_or_pos
    · rw [e, Nat.cast_zero, Real.log_zero]; exact zero_le_two.trans w838305
    · exact (Real.log_le_log (Nat.cast_pos.2 e) (Nat.cast_le.2 Finset.card_image_le)).trans w162929
  obtain ⟨a, h', rfl⟩ := Finset.mem_image.1 h
  obtain ⟨a1, m, -, A, B, p, p'⟩ := hR a h'
  obtain ⟨u, v⟩ := w306240.1 (inv_mem a1).1
  have w807418 : ∀ i j, ((a⁻¹.1 * w622489 ℚ b.ι) i j).den ∣ M := fun i j => by
    have : (a⁻¹.1 * w622489 ℚ b.ι) i j = Rat.divInt ((B * b.ι) i j) M := by
      have := congrFun₂ ((Matrix.map_mul (f := Int.castRingHom ℚ)).trans ((congrArg (· * w622489 ℚ b.ι) p').trans (Matrix.smul_mul _ _ _))) i j
      rw [Rat.divInt_eq_div, eq_div_iff (by positivity), coe_units_inv, mul_comm]
      exact this.symm
    exact_mod_cast this ▸ Rat.den_dvd _ _
  refine ⟨⟨⟨M, m, le_rfl, w807418⟩, (rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).1 a⁻¹.isUnit)).trans w583709, fun x => ?_,
    fun y c => w528135 _ _ y ▸ w790924 (inv_mem a1) (w810668 y c), w623347, fun x _ => ?_⟩, w807418, fun ω c => ?_, fun x => ?_⟩
  · rw [Matrix.mul_assoc, w462446, ← Matrix.mul_assoc, u, Matrix.mul_assoc, mulVec_mulVec]
  · rw [← one_mulVec x, ← a.inv_mul, ← mulVec_mulVec]
    refine Submodule.mem_comap (f := a⁻¹.1.mulVecLin).1 (Submodule.span_le.2 ?_ (w355749 trivial))
    rintro _ ⟨ω, y, c, rfl⟩
    exact Submodule.subset_span ⟨ω, y, c, by
      rw [mulVecLin_apply, mulVec_mulVec _ _ ω, ← v ω c, ← mulVec_mulVec, mulVec_mulVec _ a⁻¹.1]⟩
  · obtain ⟨ω', c', e⟩ := ce ω c
    exact ⟨ω', c', by rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, ← v ω' c', Matrix.mul_assoc], e⟩
  · have z : ∀ {k k'} (A : Matrix (Fin k) (Fin k') ℤ) x, w684624 (A *ᵥ x) = w622489 ℚ A *ᵥ w684624 x := v337269 (Int.castRingHom ℚ)
    have : (M : ℚ) • w684624 x = a⁻¹.1 *ᵥ w684624 ((∑ i, b.O i * b.ι * b.X i) *ᵥ A *ᵥ x) := by
      rw [b.one.1, one_mulVec, z, show w622489 ℚ A = _ from p, smul_mulVec, mulVec_smul, mulVec_mulVec, a.inv_mul, one_mulVec]
    rw [this, sum_mulVec, show ∀ f : Fin b.m → w295602 D₁.n ℤ, w684624 (∑ i, f i) = ∑ i, w684624 (f i) from
      fun f => funext fun j => by simp [w684624], mulVec_sum]
    refine sum_mem fun i _ => Submodule.subset_span ⟨b.O i, b.X i *ᵥ A *ᵥ x, b.one.2 i, ?_⟩
    have c : w622489 ℚ (b.O i) ∈ w481399 D₁.L ℚ := w639645 (Int.castRingHom ℚ) fun x => w307637 fun u y => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, (b.one.2 i x trivial).2 y trivial]
    rw [← mulVec_mulVec _ _ (b.X i), ← mulVec_mulVec _ (b.O i), z, z, mulVec_mulVec _ a⁻¹.1, ← v _ c, ← mulVec_mulVec _ _ a⁻¹.1,
      mulVec_mulVec _ a⁻¹.1]
    rfl
end w581521.w608183.w123324
