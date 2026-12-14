import P.M83051
import P.M50120

namespace w439130.w902588

open scoped Classical IntermediateField IntermediateField.algebraAdjoinAdjoin
open Polynomial

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F] (P : w877358 k F)

private theorem w624677 (hM : w458836) (hA : w290944) (hC : w620385)
    {a : F} (ha : P.v494659 0 a) (s : Multiset k)
    (h : P.v494659 1 (s.map fun r => a - algebraMap k F r).prod) :
    ∃ r ∈ s, P.v494659 1 (a - algebraMap k F r) := by
  induction s using Multiset.induction_on with
  | empty =>
    exfalso
    simp only [Multiset.map_zero, Multiset.prod_zero] at h
    rcases h with h | h
    · exact one_ne_zero h
    · rw [P.v976526 hM] at h
      omega
  | cons r s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons] at h
    by_cases hr : P.v494659 1 (a - algebraMap k F r)
    · exact ⟨r, Multiset.mem_cons_self r s, hr⟩
    obtain ⟨r', w825644, hr'⟩ := ih (by
      set Q := (s.map fun r => a - algebraMap k F r).prod
      have h0 : a - algebraMap k F r ≠ 0 := fun h0 => hr (Or.inl h0)
      have w472461 : P.v121985 (a - algebraMap k F r) = 0 := by
        have h1 : P.v494659 0 (a - algebraMap k F r) := P.w305260 hM hA ha (P.w133803 hC r)
        rw [P.w428718 h0] at h1
        have h2 : ¬ (1 ≤ P.v121985 (a - algebraMap k F r)) := fun h2 => hr (Or.inr h2)
        omega
      by_cases hQ : Q = 0
      · exact Or.inl hQ
      rcases h with h | h
      · exact absurd h (mul_ne_zero h0 hQ)
      · rw [hM k F P _ _ h0 hQ, w472461, zero_add] at h
        exact Or.inr h)
    exact ⟨r', Multiset.mem_cons_of_mem w825644, hr'⟩

private theorem w388471 (hN : w470032) (hM : w458836) (hA : w290944) (hC : w620385)
    (hR : w420554) {a : F} (ha : P.v494659 0 a) : ∃ c : k, P.v494659 1 (a - algebraMap k F c) := by
  by_cases hconst : ∃ c : k, a = algebraMap k F c
  · obtain ⟨c, rfl⟩ := hconst
    exact ⟨c, Or.inl (sub_self _)⟩
  push Not at hconst
  have hk : IsAlgClosed k := (inferInstance : w030724 k F).w026728
  have : FiniteDimensional k⟮a⟯ F := (hN k F a hconst).2
  obtain ⟨b, hb⟩ : ∃ b : F, b ∉ P.R := by
    by_contra w264725
    push Not at w264725
    exact P.ne_top (eq_top_iff.mpr fun x _ => w264725 x)
  have w055743 : b ≠ 0 := fun h => hb (h ▸ P.R.zero_mem)
  have w476445 : P.v121985 b < 0 := by
    have h1 : ¬ P.v494659 0 b := fun h1 => hb ((hR k F P b).mpr h1)
    rw [P.w428718 w055743] at h1
    omega
  set t := b⁻¹ with ht
  have w846707 : t ≠ 0 := inv_ne_zero w055743
  have w743137 : 1 ≤ P.v121985 t := by
    rw [P.w926864 hM w055743]
    omega
  have w802162 : t * b = 1 := inv_mul_cancel₀ w055743
  let S := Algebra.adjoin k ({a} : Set F)
  let w916794 : Subalgebra k F := { P.R.toSubring.toSubsemiring with algebraMap_mem' := P.w329091 }
  have hSR : S ≤ w916794 := Algebra.adjoin_le (Set.singleton_subset_iff.mpr ((hR k F P a).mpr ha))
  have w228254 : ∀ s : S, P.v494659 0 (s : F) := fun s => (hR k F P s).mp (hSR s.2)
  have w931273 : IsAlgebraic S b :=
    (IsFractionRing.isAlgebraic_iff S k⟮a⟯ F).mpr (Algebra.IsAlgebraic.isAlgebraic b)
  obtain ⟨p, hp0, hpb⟩ := w931273
  set n := p.natDegree
  have hsum : aeval b p = ∑ i ∈ Finset.range (n + 1), (p.coeff i : F) * b ^ i := by
    rw [aeval_eq_sum_range]
    rfl
  have w036682 : (p.leadingCoeff : F) =
      -∑ i ∈ Finset.range n, (p.coeff i : F) * t ^ (n - i) := by
    have h0 : t ^ n * aeval b p = 0 := by rw [hpb, mul_zero]
    rw [hsum, Finset.mul_sum, Finset.sum_range_succ] at h0
    have w220495 : ∀ i ∈ Finset.range n,
        t ^ n * ((p.coeff i : F) * b ^ i) = (p.coeff i : F) * t ^ (n - i) := by
      intro i hi
      have w660186 : i ≤ n := (Finset.mem_range.mp hi).le
      have : t ^ n = t ^ (n - i) * t ^ i := by rw [← pow_add, Nat.sub_add_cancel w660186]
      rw [this]
      calc t ^ (n - i) * t ^ i * ((p.coeff i : F) * b ^ i)
          = (p.coeff i : F) * t ^ (n - i) * (t * b) ^ i := by ring
        _ = (p.coeff i : F) * t ^ (n - i) := by rw [w802162, one_pow, mul_one]
    rw [Finset.sum_congr rfl w220495] at h0
    have hlast : t ^ n * ((p.coeff n : F) * b ^ n) = (p.leadingCoeff : F) := by
      calc t ^ n * ((p.coeff n : F) * b ^ n) = (p.coeff n : F) * (t * b) ^ n := by ring
        _ = (p.leadingCoeff : F) := by rw [w802162, one_pow, mul_one]; rfl
    rw [hlast] at h0
    linear_combination h0
  have hlc : P.v494659 1 (p.leadingCoeff : F) := by
    rw [w036682]
    refine P.w621548 hM (P.w479887 hA _ 1 _ fun i hi => ?_)
    have w660186 : 1 ≤ n - i := by have := Finset.mem_range.mp hi; omega
    have htp : P.v494659 1 (t ^ (n - i)) := by
      refine Or.inr ?_
      rw [P.v182947 hM w846707]
      have : (1 : ℤ) ≤ (n - i : ℕ) := by exact_mod_cast w660186
      nlinarith
    simpa using P.w058150 hM (w228254 (p.coeff i)) htp
  have w214873 : (p.leadingCoeff : F) ∈ (aeval (R := k) a).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]
    exact p.leadingCoeff.2
  obtain ⟨g, hg⟩ := w214873
  have w262404 : (p.leadingCoeff : F) ≠ 0 := by
    intro h
    exact hp0 (leadingCoeff_eq_zero.mp (Subtype.ext h))
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact w262404 (by rw [← hg]; simp)
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := g))
  have hga : aeval a g = algebraMap k F g.leadingCoeff *
      (g.roots.map fun r => a - algebraMap k F r).prod := by
    conv_lhs => rw [← hfac]
    rw [map_mul, aeval_C, map_multiset_prod, Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl fun r _ => ?_
    simp
  have w728137 : P.v494659 1 (g.roots.map fun r => a - algebraMap k F r).prod := by
    have h1 : P.v494659 1 (aeval a g) := by
      rw [show (aeval a g : F) = (p.leadingCoeff : F) from hg]
      exact hlc
    rw [hga] at h1
    set Q := (g.roots.map fun r => a - algebraMap k F r).prod
    by_cases hQ : Q = 0
    · exact Or.inl hQ
    rcases h1 with h1 | h1
    · exact absurd h1 (mul_ne_zero ((_root_.map_ne_zero _).mpr (leadingCoeff_ne_zero.mpr hg0)) hQ)
    · rw [P.w107207 hM hC (leadingCoeff_ne_zero.mpr hg0)] at h1
      exact Or.inr h1
  obtain ⟨r, -, hr⟩ := w624677 P hM hA hC ha _ w728137
  exact ⟨r, hr⟩

theorem w453374 : w544702 := by
  intro _ hN hM hA hC hR k F _ _ _ _ P a ha
  have h : ∃ c : k, P.v494659 1 (a - algebraMap k F c) := w388471 P hN hM hA hC hR ha
  simp only [w877358.val, h, dite_true]
  exact Classical.choose_spec h

end w439130.w902588
