module
public import P.M98314

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type} [Field L]
  [NumberField L]

private lemma w755259 (w : HeightOneSpectrum (𝓞 L)) {x : L} {n : ℕ}
    (hn : n ≠ 0) (hx : x ^ n = 1) : w.valuation L x ≤ 1 := by
  refine not_lt.1 fun h => ?_
  have h1 := one_lt_pow' h hn
  rw [← map_pow, hx, map_one] at h1
  exact lt_irrefl _ h1

private lemma w825369 (w : HeightOneSpectrum (𝓞 L)) (hw : w698702 w (p : L) = 0)
    {η : L} (hη : IsPrimitiveRoot η p) : w.valuation L (1 - η) = 1 := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hpne : w.valuation L (p : L) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hp0.ne')
  have hvp : w.valuation L (p : L) = 1 := by
    unfold w698702 at hw
    rw [← WithZero.exp_log hpne, neg_eq_zero.1 hw, WithZero.exp_zero]
  have w728137 : ∏ μ ∈ primitiveRoots p L, (1 - μ) = (p : L) := by
    have h := congrArg (Polynomial.eval 1) (Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hη)
    rw [Polynomial.eval_one_cyclotomic_prime, Polynomial.eval_prod] at h
    simpa using h.symm
  have hle : ∀ μ ∈ primitiveRoots p L, w.valuation L (1 - μ) ≤ 1 := fun μ hμ =>
    (Valuation.map_sub _ _ _).trans (max_le (by simp) (w755259 w hp0.ne'
      ((mem_primitiveRoots hp0).1 hμ).pow_eq_one))
  have hmem : η ∈ primitiveRoots p L := (mem_primitiveRoots hp0).2 hη
  have h2 := congrArg (w.valuation L) w728137
  rw [← Finset.mul_prod_erase _ _ hmem, map_mul, hvp] at h2
  have w220781 : w.valuation L (∏ μ ∈ (primitiveRoots p L).erase η, (1 - μ)) ≤ 1 := by
    rw [map_prod]
    exact Finset.prod_le_one fun μ hμ => hle μ (Finset.mem_of_mem_erase hμ)
  exact le_antisymm (hle η hmem) (h2 ▸ mul_le_of_le_one_right' w220781)

theorem w217445 (f : Frame W p L) (w : HeightOneSpectrum (𝓞 L))
    (hw : w698702 w (p : L) = 0) (s : L ≃ₐ[ℚ] L) (a : F →+* L)
    (hs : ∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) : (f.S s a).det = 1 := by
  have hp := (Fact.out : p.Prime)
  have hζ := f.root
  set m := (f.S s a).det.val with hm
  have w045549 : w.valuation L f.ζ ≤ 1 := w755259 w hp.ne_zero hζ.pow_eq_one
  have hlt : w.valuation L (f.ζ ^ m - f.ζ) < 1 := by
    have h := hs f.ζ w045549
    rwa [f.det s a] at h
  have hη : f.ζ ^ (m + (p - 1)) - 1 = f.ζ ^ (p - 1) * (f.ζ ^ m - f.ζ) := by
    have h1 : f.ζ ^ (p - 1) * f.ζ = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel hp.one_le, hζ.pow_eq_one]
    rw [mul_sub, h1, ← pow_add, add_comm]
  have w110318 : w.valuation L (f.ζ ^ (m + (p - 1)) - 1) < 1 := by
    rw [hη, map_mul, map_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one' w045549 _)) hlt
  have hdvd : p ∣ m + (p - 1) := by
    by_contra hnd
    have hcop : (m + (p - 1)).Coprime p :=
      Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hnd)
    have h1 := w825369 w hw (hζ.pow_of_coprime _ hcop)
    rw [Valuation.map_sub_swap] at h1
    rw [h1] at w110318
    exact lt_irrefl _ w110318
  have hmp : m < p := ZMod.val_lt _
  have hp2 := hp.two_le
  have he : m + (p - 1) = p := Nat.eq_of_dvd_of_lt_two_mul (by omega) hdvd (by omega)
  have hm1 : m = 1 := by omega
  exact (ZMod.val_eq_one hp.one_lt _).1 hm1

end w387988.v622112
