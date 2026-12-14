module

public import P.M46548

@[expose] public section

namespace w387988

open w387988.w007212 WeierstrassCurve

private abbrev w187852 : WeierstrassCurve ℤ := ⟨0, -1, 1, -10, -20⟩

private theorem w732369 (p : ℕ) [Fact p.Prime] :
    (w187852.baseChange ℤ_[p]).Δ = ((-11 ^ 5 : ℤ) : ℤ_[p]) := by
  simp [baseChange, Δ, b₂, b₄, b₆, b₈]
  norm_num

private theorem w192178 (p : ℕ) [Fact p.Prime] :
    (w187852.baseChange ℤ_[p]).c₄ = ((496 : ℤ) : ℤ_[p]) := by
  simp [baseChange, c₄, b₂, b₄]
  norm_num

private theorem w456831 (p : ℕ) [hp : Fact p.Prime] (h : p ≠ 11) :
    w727919 (w187852.baseChange ℤ_[p]) (.w316087 0) := by
  refine ⟨by simp, ?_, Or.inl rfl⟩
  rw [w732369, zero_add, pow_one, ← PadicInt.norm_lt_one_iff_dvd,
    PadicInt.norm_int_lt_one_iff_dvd, dvd_neg]
  intro hd
  exact h ((Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).1
    (hp.out.dvd_of_dvd_pow (n := 5) (by exact_mod_cast hd)))

private theorem w973267 [Fact (Nat.Prime 11)] :
    w727919 (w187852.baseChange ℤ_[11]) (.w316087 5) := by
  refine ⟨?_, ?_, Or.inr ?_⟩
  · rw [w732369, PadicInt.pow_p_dvd_int_iff]
    exact ⟨-1, by norm_num⟩
  · rw [w732369, PadicInt.pow_p_dvd_int_iff]
    norm_num
  · rw [w192178, ← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_int_lt_one_iff_dvd]
    norm_num

private theorem w644072 [Fact (Nat.Prime 11)] :
    (w187852.baseChange ℤ_[11]).baseChange ℚ_[11] = ⟨0, -1, 1, -10, -20⟩ := by
  ext <;> simp [baseChange] <;> rfl

section Points

variable {F : Type*} [Field F] [CharZero F] {W : WeierstrassCurve F}

private theorem w255001 (hW : W = ⟨0, -1, 1, -10, -20⟩) :
    W.toAffine.Nonsingular 5 5 := by
  subst hW
  rw [Affine.nonsingular_iff, Affine.equation_iff]
  norm_num

variable [DecidableEq F]

private theorem w918298 (hW : W = ⟨0, -1, 1, -10, -20⟩) :
    5 • Affine.Point.some 5 5 (w255001 hW) = 0 := by
  subst hW
  have hQ : (⟨0, -1, 1, -10, -20⟩ : WeierstrassCurve F).toAffine.Nonsingular 16 (-61) := by
    rw [Affine.nonsingular_iff, Affine.equation_iff]
    norm_num
  have hy₁ : (5 : F) ≠ (⟨0, -1, 1, -10, -20⟩ : WeierstrassCurve F).toAffine.negY 5 5 := by
    simp [Affine.negY]
    norm_num
  have hy₂ : (-61 : F) ≠ (⟨0, -1, 1, -10, -20⟩ : WeierstrassCurve F).toAffine.negY 16 (-61) := by
    simp [Affine.negY]
    norm_num
  have h₂ : Affine.Point.some 5 5 (w255001 rfl) +
      Affine.Point.some 5 5 (w255001 rfl) = Affine.Point.some 16 (-61) hQ := by
    rw [Affine.Point.add_self_of_Y_ne hy₁, Affine.Point.some.injEq,
      Affine.slope_of_Y_ne rfl hy₁]
    simp [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY]
    norm_num
  have h₄ : Affine.Point.some 16 (-61) hQ + .some 16 (-61) hQ =
      -Affine.Point.some 5 5 (w255001 rfl) := by
    rw [Affine.Point.add_self_of_Y_ne hy₂, Affine.Point.neg_some, Affine.Point.some.injEq,
      Affine.slope_of_Y_ne rfl hy₂]
    simp [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY]
    norm_num
  set P := Affine.Point.some 5 5 (w255001 (F := F) rfl)
  have h₅ : 5 • P = (P + P) + (P + P) + P := by abel
  rw [h₅, h₂, h₄, neg_add_cancel]

end Points

private theorem w092579 [Fact (Nat.Prime 11)] :
    w432404 (w187852.baseChange ℤ_[11]) 5 5 := by
  have hdvd (n : ℕ) (h : 11 ∣ n) : ‖(n : ℚ_[11])‖ < 1 := Padic.norm_natCast_lt_one_iff.2 h
  have w754179 : ((10 : ℤ_[11]) : ℚ_[11]) = 10 := PadicInt.coe_natCast 10
  refine ⟨by simpa using Padic.norm_int_le_one (p := 11) 5, ?_, ?_⟩
  · convert hdvd 11 dvd_rfl using 2
    simp [baseChange]
    norm_num
  · rw [← norm_neg]
    convert hdvd 55 (by norm_num) using 2
    simp [baseChange, w754179]
    norm_num

private theorem w698115 [Fact (Nat.Prime 11)] (hclosed : w140895)
    (w925635 : w026289) : w111975 (w187852.baseChange ℤ_[11]) = 5 := by
  classical
  obtain ⟨h₁, h₅⟩ := w925635 11 _ 5 w973267
  set W := w187852.baseChange ℤ_[11]
  set H := AddSubgroup.closure (w311478 W)
  have hΔ : W.Δ ≠ 0 := by simp [W, w732369]
  set P := Affine.Point.some 5 5 (w255001 w644072)
  have hP : P ∉ H := by
    rw [← SetLike.mem_coe, hclosed 11 W hΔ,
      w156266 W (w255001 w644072)]
    exact not_not.2 w092579
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have w472461 : addOrderOf (P : _ ⧸ H) = 5 := by
    apply addOrderOf_eq_prime
    · rw [← QuotientAddGroup.mk_nsmul, w918298 w644072,
        QuotientAddGroup.mk_zero]
    · rwa [Ne, QuotientAddGroup.eq_zero_iff]
  have hdvd : 5 ∣ w111975 W := w472461 ▸ addOrderOf_dvd_natCard _
  have := Nat.le_of_dvd h₁ hdvd
  simp only [le_max_iff] at h₅
  omega

theorem w299721 : w829095 := by
  intro hclosed w925635
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have w713276 (p : ℕ) [Fact p.Prime] (h : p ≠ 11) :
      w111975 (w187852.baseChange ℤ_[p]) = 1 := by
    have := w925635 p _ 0 (w456831 p h)
    simp only [le_max_iff] at this
    omega
  unfold w038033 w283458
  rw [finprod_eq_single _ ⟨11, by norm_num⟩]
  · exact w698115 hclosed w925635
  · rintro ⟨q, hq⟩ w212892
    have : Fact q.Prime := ⟨hq⟩
    exact w713276 q fun h => w212892 (Subtype.ext h)

end w387988
