module
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Ideal.Basic
public import Mathlib.Algebra.CharZero.Defs

@[expose] public section

namespace w729997

open MvPolynomial

private theorem w568709 {ι : Type*} (m : ι →₀ ℕ) (i : ι) :
    ((m + Finsupp.single i 1).sum fun _ e => e) = (m.sum fun _ e => e) + 1 := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

private theorem w861601 {k ι : Type*} [Field k] (p : MvPolynomial ι k) (i : ι)
    (hp : pderiv i p ≠ 0) : (pderiv i p).totalDegree < p.totalDegree := by
  have key : ∀ m ∈ (pderiv i p).support, (m.sum fun _ e => e) < p.totalDegree := by
    intro m hm
    have hc : p.coeff (m + Finsupp.single i 1) ≠ 0 := by
      intro h
      rw [mem_support_iff, coeff_pderiv, h, zero_mul] at hm
      exact hm rfl
    have := le_totalDegree (mem_support_iff.mpr hc)
    rw [w568709] at this
    omega
  obtain ⟨m, hm⟩ := (support_nonempty (p := pderiv i p)).mpr hp
  have hpos : 0 < p.totalDegree := lt_of_le_of_lt (Nat.zero_le _) (key m hm)
  exact (Finset.sup_lt_iff (α := ℕ) hpos).mpr key

theorem w627929 {k ι : Type*} [Field k] [CharZero k] (J : Ideal (MvPolynomial ι k))
    (w513829 : ∀ i, ∀ p ∈ J, MvPolynomial.pderiv i p ∈ J) (h0 : J ≠ ⊥) : J = ⊤ := by
  classical
  obtain ⟨p, w943276, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  suffices H : ∀ n, ∀ p ∈ J, p ≠ 0 → p.totalDegree = n → J = ⊤ from H _ p w943276 hp0 rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p w943276 hp0 hn
  by_cases hd : p.totalDegree = 0
  · rw [totalDegree_eq_zero_iff_eq_C] at hd
    have hc : p.coeff 0 ≠ 0 := fun h => hp0 (by rw [hd, h, map_zero])
    rw [hd] at w943276
    exact Ideal.eq_top_of_isUnit_mem _ w943276 (hc.isUnit.map C)
  · obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup p.support
      ((support_nonempty (p := p)).mpr hp0) fun s => s.sum fun _ e => e
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact hd (by rw [totalDegree, hmax, Finsupp.sum_zero_index])
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hm0
    have hle : Finsupp.single i 1 ≤ m :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
    have hd' : pderiv i p ≠ 0 := by
      intro h
      have := congrArg (fun q => q.coeff (m - Finsupp.single i 1)) h
      rw [coeff_pderiv, tsub_add_cancel_of_le hle] at this
      exact mul_ne_zero (mem_support_iff.mp hm) (Nat.cast_add_one_ne_zero _) (this.trans (by simp))
    exact ih _ (hn ▸ w861601 p i hd') _ (w513829 i p w943276) hd' rfl

end w729997
