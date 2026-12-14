module
public import P.M95733

@[expose] public section

namespace w439130.V.w121505

private lemma w384644 (S : Finset Nat.Primes) (m : ℕ) :
    ∑ q ∈ S, (padicValNat q m : ℝ) * Real.log (q : ℕ) ≤ Real.log m := by
  classical
  let e : Nat.Primes ↪ ℕ := ⟨(↑), Subtype.val_injective⟩
  have hnn : ∀ p : ℕ, 0 ≤ (m.factorization p : ℝ) * Real.log p := fun p =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
  calc ∑ q ∈ S, (padicValNat q m : ℝ) * Real.log (q : ℕ)
      = ∑ p ∈ S.map e, (m.factorization p : ℝ) * Real.log p := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun q _ => ?_
        change (padicValNat q m : ℝ) * _ = (m.factorization q : ℝ) * _
        rw [Nat.factorization_def m q.prop]
        rfl
    _ ≤ ∑ p ∈ S.map e ∪ m.factorization.support, (m.factorization p : ℝ) * Real.log p :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun p _ _ => hnn p
    _ = ∑ p ∈ m.factorization.support, (m.factorization p : ℝ) * Real.log p := by
        refine (Finset.sum_subset Finset.subset_union_right fun p _ hp => ?_).symm
        rw [Finsupp.mem_support_iff, not_not] at hp
        simp [hp]

private lemma w133329 (q : ℕ) (x : ℚ) :
    |padicValRat q x| ≤ (padicValNat q x.num.natAbs : ℤ) + padicValNat q x.den := by
  unfold padicValRat padicValInt
  exact abs_le.mpr ⟨by omega, by omega⟩

private lemma w282085 (S : Finset Nat.Primes) (x : ℚ) :
    ∑ q ∈ S, ((|padicValRat q x| : ℤ) : ℝ) * Real.log (q : ℕ) ≤ 2 * Height.logHeight₁ x := by
  have hmax : (1 : ℝ) ≤ (max x.num.natAbs x.den : ℕ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr x.den_nz).trans (le_max_right _ _)
  have hnum : Real.log x.num.natAbs ≤ Real.log (max x.num.natAbs x.den : ℕ) := by
    rcases Nat.eq_zero_or_pos x.num.natAbs with h | h
    · have h0 : (x.num.natAbs : ℝ) = 0 := by exact_mod_cast h
      rw [h0, Real.log_zero]
      exact Real.log_nonneg hmax
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast le_max_left _ _)
  have hden : Real.log x.den ≤ Real.log (max x.num.natAbs x.den : ℕ) :=
    Real.log_le_log (by exact_mod_cast x.den_pos) (by exact_mod_cast le_max_right _ _)
  calc ∑ q ∈ S, ((|padicValRat q x| : ℤ) : ℝ) * Real.log (q : ℕ)
      ≤ ∑ q ∈ S, ((padicValNat q x.num.natAbs : ℝ) * Real.log (q : ℕ)
          + (padicValNat q x.den : ℝ) * Real.log (q : ℕ)) := by
        refine Finset.sum_le_sum fun q _ => ?_
        rw [← add_mul]
        refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
        have h := Int.cast_le (R := ℝ) |>.mpr (w133329 q x)
        simp only [Int.cast_abs, Int.cast_add, Int.cast_natCast] at h ⊢
        exact h
    _ ≤ Real.log x.num.natAbs + Real.log x.den := by
        rw [Finset.sum_add_distrib]
        exact add_le_add (w384644 S _) (w384644 S _)
    _ ≤ 2 * Height.logHeight₁ x := by
        rw [Rat.logHeight₁_eq_log_max]
        linarith

private lemma w606869 {q : ℕ} {x : ℚ} (h : padicValRat q x ≠ 0) :
    q ≤ x.num.natAbs + x.den := by
  unfold padicValRat padicValInt at h
  by_cases h1 : padicValNat q x.num.natAbs = 0
  · have h2 : padicValNat q x.den ≠ 0 := fun h2 => h (by rw [h1, h2]; rfl)
    have := Nat.le_of_dvd x.den_pos (dvd_of_one_le_padicValNat (Nat.one_le_iff_ne_zero.mpr h2))
    omega
  · have hn : x.num.natAbs ≠ 0 := fun h0 => h1 (by rw [h0]; exact padicValNat_zero_right q)
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (dvd_of_one_le_padicValNat (Nat.one_le_iff_ne_zero.mpr h1))
    omega

theorem w658437 : w586832 := by
  intro ι _ x R
  have hfin : {q : Nat.Primes | ∃ l, (R : ℤ) < |padicValRat q (x l)|}.Finite := by
    refine ((Set.finite_Iic (∑ l, ((x l).num.natAbs + (x l).den))).preimage
      Subtype.val_injective.injOn).subset ?_
    rintro q ⟨l, hl⟩
    have w713276 : padicValRat q (x l) ≠ 0 := by
      intro h
      rw [h, abs_zero] at hl
      omega
    exact (w606869 w713276).trans (Finset.single_le_sum
      (f := fun l => (x l).num.natAbs + (x l).den) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
  refine ⟨hfin.toFinset, fun q hq l => ?_, ?_⟩
  · rw [Set.Finite.mem_toFinset] at hq
    by_contra h
    exact hq ⟨l, not_le.mp h⟩
  · calc (R : ℝ) * ∑ q ∈ hfin.toFinset, Real.log (q : ℕ)
        = ∑ q ∈ hfin.toFinset, (R : ℝ) * Real.log (q : ℕ) := Finset.mul_sum _ _ _
      _ ≤ ∑ q ∈ hfin.toFinset, ∑ l, ((|padicValRat q (x l)| : ℤ) : ℝ) * Real.log (q : ℕ) := by
          refine Finset.sum_le_sum fun q hq => ?_
          obtain ⟨l, hl⟩ := (Set.Finite.mem_toFinset _).mp hq
          have w463900 : 0 ≤ Real.log (q : ℕ) := Real.log_natCast_nonneg _
          have hR : (R : ℝ) ≤ ((|padicValRat q (x l)| : ℤ) : ℝ) := by exact_mod_cast hl.le
          calc (R : ℝ) * Real.log (q : ℕ) ≤ ((|padicValRat q (x l)| : ℤ) : ℝ) * Real.log (q : ℕ) :=
                mul_le_mul_of_nonneg_right hR w463900
            _ ≤ ∑ l, ((|padicValRat q (x l)| : ℤ) : ℝ) * Real.log (q : ℕ) :=
                Finset.single_le_sum (f := fun l => ((|padicValRat q (x l)| : ℤ) : ℝ) * Real.log (q : ℕ))
                  (fun _ _ => mul_nonneg (by positivity) w463900) (Finset.mem_univ l)
      _ = ∑ l, ∑ q ∈ hfin.toFinset, ((|padicValRat q (x l)| : ℤ) : ℝ) * Real.log (q : ℕ) := Finset.sum_comm
      _ ≤ ∑ l, 2 * Height.logHeight₁ (x l) :=
          Finset.sum_le_sum fun l _ => w282085 _ (x l)
      _ = 2 * ∑ l, Height.logHeight₁ (x l) := (Finset.mul_sum _ _ _).symm

end w439130.V.w121505
