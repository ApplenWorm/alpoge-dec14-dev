module
public import P.M72242

@[expose] public section

namespace w387988

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime]

private theorem w350737 : IsPrimitiveRoot (w996617 p) p := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h := ZMod.stdAddChar_coe (N := p) 1
  simp only [Int.cast_one] at h
  rw [w996617, h]
  convert Complex.isPrimitiveRoot_exp p hp using 2
  ring

private theorem w584905 : w996617 p ∈ w012249 p := by
  unfold w012249 w996617
  exact Subring.subset_closure rfl

private theorem w662043 {μ : ℂ} (hμ : IsPrimitiveRoot μ p) :
    μ ∈ w012249 p := by
  obtain ⟨i, -, rfl⟩ := w350737.eq_pow_of_pow_eq_one hμ.pow_eq_one
  exact Subring.pow_mem _ w584905 i

private theorem w022748 (m : ℕ) : (w996617 p ^ m)⁻¹ ∈ w012249 p := by
  have hle : m ≤ p * m := Nat.le_mul_of_pos_left m (Fact.out : p.Prime).pos
  rw [inv_eq_of_mul_eq_one_right (b := w996617 p ^ (p * m - m))]
  · exact Subring.pow_mem _ w584905 _
  · rw [pow_mul_pow_sub _ hle, pow_mul, w350737.pow_eq_one, one_pow]

private theorem w755159 {v : Fin 2 → ZMod p} (w573381 : v ≠ 0) (h1 : (v 1).val = 0) :
    IsPrimitiveRoot (w996617 p ^ (v 0).val)⁻¹ p := by
  have hp := (Fact.out : p.Prime)
  have h0 : v 0 ≠ 0 := by
    intro h0
    apply w573381
    funext i
    fin_cases i
    · simpa using h0
    · simpa using (ZMod.val_eq_zero _).1 h1
  have hm : (v 0).val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
  have hcop : (v 0).val.Coprime p := Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2
    fun hd => hm (Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt _)))
  exact (w350737.pow_of_coprime _ hcop).inv

private theorem w156849 {w : ℂ} (hw : IsPrimitiveRoot w p) (hp2 : p ≠ 2) :
    (p : ℂ) * (w / (1 - w) ^ 2) ∈ w012249 p := by
  have hp := (Fact.out : p.Prime)
  have hpos := hp.pos
  have hw1 : 1 - w ≠ 0 := sub_ne_zero.2 (hw.ne_one hp.one_lt).symm
  have w503105 : IsPrimitiveRoot (w ^ 2) p :=
    hw.pow_of_coprime 2 ((Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2))
  have w713276 : w ^ 2 ≠ w := by
    intro h
    exact hw.ne_one hp.one_lt (mul_left_cancel₀ (hw.ne_zero hp.ne_zero) (by rw [← sq, h, mul_one]))
  have w728137 : ∏ μ ∈ primitiveRoots p ℂ, (1 - μ) = p := by
    have h := Polynomial.eval_one_cyclotomic_prime (R := ℂ) (p := p)
    rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hw] at h
    simpa [Polynomial.eval_prod] using h
  have w945463 : w ∈ primitiveRoots p ℂ := (mem_primitiveRoots hpos).2 hw
  have w626498 : w ^ 2 ∈ (primitiveRoots p ℂ).erase w :=
    Finset.mem_erase.2 ⟨w713276, (mem_primitiveRoots hpos).2 w503105⟩
  have hsplit : (p : ℂ) = (1 - w) * ((1 - w ^ 2) *
      ∏ μ ∈ ((primitiveRoots p ℂ).erase w).erase (w ^ 2), (1 - μ)) := by
    rw [← w728137, ← Finset.mul_prod_erase (primitiveRoots p ℂ) (fun μ => 1 - μ) w945463,
      ← Finset.mul_prod_erase ((primitiveRoots p ℂ).erase w) (fun μ => 1 - μ) w626498]
  have heq : (p : ℂ) * (w / (1 - w) ^ 2) =
      w * (1 + w) * ∏ μ ∈ ((primitiveRoots p ℂ).erase w).erase (w ^ 2), (1 - μ) := by
    rw [hsplit]
    field_simp
    ring
  rw [heq]
  refine Subring.mul_mem _ (Subring.mul_mem _ (w662043 hw)
    (Subring.add_mem _ (Subring.one_mem _) (w662043 hw))) ?_
  refine Subring.prod_mem _ fun μ hμ => Subring.sub_mem _ (Subring.one_mem _) ?_
  exact w662043
    ((mem_primitiveRoots hpos).1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hμ)))

private theorem w819568 {w : ℂ} (hw : IsPrimitiveRoot w p) :
    (2 * p : ℂ) * (w / (1 - w) ^ 2) ∈ w012249 p := by
  by_cases hp2 : p = 2
  · subst hp2
    rw [hw.eq_neg_one_of_two_right]
    have e : (2 * ((2 : ℕ) : ℂ)) * (-1 / (1 - -1) ^ 2) = -1 := by norm_num
    rw [e]
    exact Subring.neg_mem _ (Subring.one_mem _)
  · rw [mul_assoc]
    exact Subring.mul_mem _ (by exact_mod_cast natCast_mem (w012249 p) 2)
      (w156849 hw hp2)

private theorem w052237 {w : ℂ} (hw : IsPrimitiveRoot w p) :
    (p : ℂ) ^ 2 * (w / (1 - w) ^ 2) ∈ w012249 p := by
  by_cases hp2 : p = 2
  · subst hp2
    rw [hw.eq_neg_one_of_two_right]
    have e : ((2 : ℕ) : ℂ) ^ 2 * (-1 / (1 - -1) ^ 2) = -1 := by norm_num
    rw [e]
    exact Subring.neg_mem _ (Subring.one_mem _)
  · rw [sq, mul_assoc]
    exact Subring.mul_mem _ (natCast_mem (w012249 p) p) (w156849 hw hp2)

omit [Fact p.Prime] in
private theorem w441232 {R : Subring ℂ} (a N : ℕ) {w : ℂ} (hw : w ∈ R)
    (hw' : w⁻¹ ∈ R) :
    PowerSeries.coeff N (w619015 p a w) -
      (if N = 0 then 1 / 12 + (if a = 0 then w / (1 - w) ^ 2 else 0) else 0) ∈ R := by
  simp only [w619015, PowerSeries.coeff_mk]
  rw [add_assoc, add_sub_cancel_left]
  refine R.add_mem ?_ (R.sum_mem fun n _ => R.sum_mem fun k _ => R.mul_mem (natCast_mem R k) ?_)
  · split_ifs
    · exact R.mul_mem (natCast_mem R _) (R.pow_mem hw _)
    · exact R.zero_mem
  · have h2 : (2 : ℂ) ∈ R := by exact_mod_cast natCast_mem R 2
    refine R.sub_mem (R.add_mem ?_ ?_) ?_ <;> split_ifs <;>
      first | exact R.pow_mem hw _ | exact R.pow_mem hw' _ | exact h2 | exact R.zero_mem

private theorem w640776 (m : ℕ) : (w996617 p ^ m)⁻¹⁻¹ ∈ w012249 p := by
  rw [inv_inv]
  exact Subring.pow_mem _ w584905 _

private theorem w168956 {R : Subring ℂ} {k x c : ℂ} (hk : k ∈ R) (hx : x - c ∈ R)
    (hc : k * c ∈ R) : k * x ∈ R := by
  have e : k * x = k * (x - c) + k * c := by ring
  rw [e]
  exact R.add_mem (R.mul_mem hk hx) hc

theorem w485018 (p : ℕ) [Fact p.Prime] (v : Fin 2 → ZMod p) (w573381 : v ≠ 0)
    (N : ℕ) : (12 * p : ℂ) * PowerSeries.coeff N (w265690 p v) ∈ w012249 p := by
  unfold w265690
  have hk : (12 * p : ℂ) ∈ w012249 p := by
    exact_mod_cast natCast_mem (w012249 p) (12 * p)
  refine w168956 hk
    (w441232 (v 1).val N (w022748 (v 0).val) (w640776 (v 0).val)) ?_
  split_ifs with hN ha
  · have e : (12 * p : ℂ) * (1 / 12 + (w996617 p ^ (v 0).val)⁻¹ /
        (1 - (w996617 p ^ (v 0).val)⁻¹) ^ 2) = p + 6 * ((2 * p : ℂ) *
        ((w996617 p ^ (v 0).val)⁻¹ / (1 - (w996617 p ^ (v 0).val)⁻¹) ^ 2)) := by ring
    rw [e]
    exact Subring.add_mem _ (natCast_mem (w012249 p) p) (Subring.mul_mem _
      (by exact_mod_cast natCast_mem (w012249 p) 6)
      (w819568 (w755159 w573381 ha)))
  · have e : (12 * p : ℂ) * (1 / 12 + 0) = p := by ring
    rw [e]
    exact natCast_mem (w012249 p) p
  · rw [mul_zero]
    exact Subring.zero_mem _

private theorem w357766 {k : ℂ} (hk : k ∈ w012249 p)
    (w937357 : ∀ w : ℂ, IsPrimitiveRoot w p → k * (w / (1 - w) ^ 2) ∈ w012249 p)
    (a b : Fin 2 → ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) (N : ℕ) :
    k * PowerSeries.coeff N (w265690 p a - w265690 p b) ∈ w012249 p := by
  have key : ∀ v : Fin 2 → ZMod p, v ≠ 0 → k * (PowerSeries.coeff N (w265690 p v) -
      (if N = 0 then 1 / 12 else 0)) ∈ w012249 p := by
    intro v w573381
    unfold w265690
    have e : k * (PowerSeries.coeff N (w619015 p (v 1).val (w996617 p ^ (v 0).val)⁻¹) -
        (if N = 0 then 1 / 12 else 0)) =
        k * (PowerSeries.coeff N (w619015 p (v 1).val (w996617 p ^ (v 0).val)⁻¹) -
          (if N = 0 then 1 / 12 + (if (v 1).val = 0 then (w996617 p ^ (v 0).val)⁻¹ /
            (1 - (w996617 p ^ (v 0).val)⁻¹) ^ 2 else 0) else 0)) +
        k * ((if N = 0 then 1 / 12 + (if (v 1).val = 0 then (w996617 p ^ (v 0).val)⁻¹ /
            (1 - (w996617 p ^ (v 0).val)⁻¹) ^ 2 else 0) else 0) -
          (if N = 0 then 1 / 12 else 0)) := by ring
    rw [e]
    refine Subring.add_mem _ (Subring.mul_mem _ hk
      (w441232 (v 1).val N (w022748 (v 0).val) (w640776 (v 0).val))) ?_
    split_ifs with hN h1
    · rw [add_sub_cancel_left]
      exact w937357 _ (w755159 w573381 h1)
    · rw [add_zero, sub_self, mul_zero]
      exact Subring.zero_mem _
    · rw [sub_self, mul_zero]
      exact Subring.zero_mem _
  have e : k * PowerSeries.coeff N (w265690 p a - w265690 p b) =
      k * (PowerSeries.coeff N (w265690 p a) - (if N = 0 then 1 / 12 else 0)) -
        k * (PowerSeries.coeff N (w265690 p b) - (if N = 0 then 1 / 12 else 0)) := by
    rw [map_sub]
    ring
  rw [e]
  exact Subring.sub_mem _ (key a ha) (key b hb)

theorem w294435 (p : ℕ) [Fact p.Prime] (a b : Fin 2 → ZMod p) (ha : a ≠ 0)
    (hb : b ≠ 0) (N : ℕ) :
    (p : ℂ) ^ 2 * PowerSeries.coeff N (w265690 p a - w265690 p b) ∈
      w012249 p :=
  w357766 (Subring.pow_mem _ (natCast_mem (w012249 p) p) 2)
    (fun _ hw => w052237 hw) a b ha hb N

end w387988
