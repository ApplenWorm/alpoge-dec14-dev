import Mathlib
import P.M28223
import P.M62824
import P.M45796
import P.M81519
import P.M44476
import P.M11158
import P.M68368
import P.M85954
import P.M36858

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.F.w423566

open w733392 w733392.F w733392.G NumberField IsDedekindDomain

theorem w928598 (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (M : ℕ) (hM : ∀ p ∈ P, p ≤ M) :
    ∑ p ∈ P, Real.log p ≤ 2 * (M : ℝ) := by
  have hsub : P ⊆ (Finset.range (M + 1)).filter Nat.Prime := by
    intro p hp
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (hM p hp)), hP p hp⟩
  have h1 : ∑ p ∈ P, Real.log p ≤ ∑ p ∈ (Finset.range (M + 1)).filter Nat.Prime, Real.log p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => Real.log_nonneg (by
      exact_mod_cast (Finset.mem_filter.1 hp).2.one_le))
  have h2 : ∑ p ∈ (Finset.range (M + 1)).filter Nat.Prime, Real.log p = Real.log (primorial M : ℝ) := by
    unfold primorial
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (Finset.mem_filter.1 hp).2.ne_zero
  have h3 : (primorial M : ℝ) ≤ (4 : ℝ) ^ M := by exact_mod_cast primorial_le_four_pow M
  have h4 : (0 : ℝ) < (primorial M : ℝ) := by exact_mod_cast primorial_pos M
  have h5 : Real.log (primorial M : ℝ) ≤ M * Real.log 4 := by
    rw [← Real.log_pow]; exact Real.log_le_log h4 h3
  have w911673 : Real.log 4 ≤ 2 := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast
    linarith
  have h7 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  nlinarith

theorem w105560 (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (n : ℕ) (hn : 0 < n) (hd : ∀ p ∈ P, p ∣ n) :
    ∑ p ∈ P, Real.log p ≤ Real.log n := by
  have h1 : ∏ p ∈ P, p ∣ n := Finset.prod_primes_dvd n (fun p hp => (hP p hp).prime) hd
  have h2 : ∏ p ∈ P, p ≤ n := Nat.le_of_dvd hn h1
  have h3 : ∑ p ∈ P, Real.log p = Real.log ((∏ p ∈ P, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (hP p hp).ne_zero
  rw [h3]
  apply Real.log_le_log
  · exact_mod_cast Finset.prod_pos (fun p hp => (hP p hp).pos)
  · exact_mod_cast h2

theorem w096271 : w049841 := by
  intro w359813 w392273 w620509 w489504 w914168 K _ _ W _ N T w978939 fr w496529 w284538
  classical
  have w128625 := w978939.1
  have hM1 : 1 ≤ Core.w229605 w496529 := Nat.one_le_pow _ _ (by omega)
  by_cases w443466 : 5 ≤ N
  swap
  · right; left
    have h4 : (N : ℝ) ≤ 4 := by exact_mod_cast (by omega : N ≤ 4)
    have hM : (1 : ℝ) ≤ (Core.w229605 w496529 : ℝ) := by exact_mod_cast hM1
    have : (1 : ℝ) ≤ (Core.w229605 w496529 : ℝ) ^ 9 := one_le_pow₀ hM
    linarith
  rcases w359813 K W N T w978939 w443466 fr w496529 w284538 with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  right; right
  obtain ⟨w581550, w779677, hsub, -⟩ := w620509 K W N T w978939 fr
  have hK0 : fr.w467429 ≠ 0 := fun h => w233516.w467682 fr (congrArg Subtype.val h)
  have hK1 : fr.w467429 ≠ 1 := fun h => w233516.w105065 fr (congrArg Subtype.val h)
  obtain ⟨w221876, S, hS, hRS⟩ := w489504 (w646443 W) fr.w467429 hK0 hK1
  let ι : w646443 W →+* w925012 fr T :=
    (algebraMap (w646443 W) (AlgebraicClosure K)).codRestrict (w925012 fr T) (fun a => hsub a a.2)
  have hD := (w392273 (w646443 W) fr.w467429 (w925012 fr T) ι).2
  have w143865 : 1 ≤ Module.finrank ℚ (w064696 fr.w467429) := Module.finrank_pos
  have w614734 : Module.finrank ℚ (w064696 fr.w467429) ≤ Module.finrank ℚ (w646443 W) :=
    LinearMap.finrank_le_finrank_of_injective (f := (w064696 fr.w467429).val.toLinearMap) Subtype.val_injective
  have w579870 : (0 : ℝ) < (Module.finrank ℚ (w646443 W) : ℝ) := by exact_mod_cast Module.finrank_pos
  have w956764 : ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) =
      (Module.finrank ℚ (w646443 W) : ℝ) * w475315 (w646443 W) fr.w467429 := by
    rw [hRS]; field_simp
  generalize Core.w229605 w496529 = M at *
  set P := (discr (w064696 fr.w467429)).natAbs.primeFactors with w799076
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  let w757149 : ℕ → Prop := fun p => ∃ v : HeightOneSpectrum (𝓞 (w646443 W)), (p : 𝓞 (w646443 W)) ∈ v.asIdeal ∧
    ¬ (v.valuation (w646443 W) fr.w467429 = 1 ∧ v.valuation (w646443 W) (1 - fr.w467429) = 1)
  have e1 := Finset.sum_filter_add_sum_filter_not P (fun p => p ≤ M) (fun p => Real.log p)
  have e2 := Finset.sum_filter_add_sum_filter_not (P.filter (fun p => ¬ p ≤ M)) (fun p => p ∣ 6 * N)
    (fun p => Real.log p)
  have w694113 := Finset.sum_filter_add_sum_filter_not
    ((P.filter (fun p => ¬ p ≤ M)).filter (fun p => ¬ p ∣ 6 * N)) w757149 (fun p => Real.log p)
  have w747348 : ∑ p ∈ P.filter (fun p => p ≤ M), Real.log p ≤ 2 * (M : ℝ) :=
    w928598 _ (fun p hp => hPp p (Finset.mem_filter.1 hp).1) M (fun p hp => (Finset.mem_filter.1 hp).2)
  have w583709 : ∑ p ∈ (P.filter (fun p => ¬ p ≤ M)).filter (fun p => p ∣ 6 * N), Real.log p ≤
      Real.log (6 * N) := by
    have := w105560 ((P.filter (fun p => ¬ p ≤ M)).filter (fun p => p ∣ 6 * N))
      (fun p hp => hPp p (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).1) (6 * N) (by omega)
      (fun p hp => (Finset.mem_filter.1 hp).2)
    simpa using this
  have w462446 : ∑ p ∈ ((P.filter (fun p => ¬ p ≤ M)).filter (fun p => ¬ p ∣ 6 * N)).filter w757149, Real.log p ≤
      ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
    set w534748 := ((P.filter (fun p => ¬ p ≤ M)).filter (fun p => ¬ p ∣ 6 * N)).filter w757149 with w234689
    have w001992 : ∀ p ∈ w534748, p.Prime := fun p hp =>
      hPp p (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).1).1
    have hch : ∀ p ∈ w534748, ∃ v ∈ S, (p : 𝓞 (w646443 W)) ∈ v.asIdeal := by
      intro p hp
      obtain ⟨v, w573381, hb⟩ := (Finset.mem_filter.1 hp).2
      refine ⟨v, (hS v).2 ?_, w573381⟩
      by_contra hcon
      push Not at hcon
      exact hb hcon
    choose v0 w471290 w800833 using hch
    have hinj : ∀ x ∈ w534748.attach, ∀ y ∈ w534748.attach, v0 x.1 x.2 = v0 y.1 y.2 → x = y := by
      intro x _ y _ hxy
      have hy := w800833 y.1 y.2
      rw [← hxy] at hy
      have h5 := ((w914168 (w646443 W) (v0 x.1 x.2)).2.2.2.2.1 x.1 (w001992 x.1 x.2) (w800833 x.1 x.2)).2 (y.1 : ℤ)
      have w911673 : ((x.1 : ℕ) : ℤ) ∣ ((y.1 : ℕ) : ℤ) := h5.1 (by simpa using hy)
      have h7 : x.1 ∣ y.1 := by exact_mod_cast w911673
      exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq (w001992 x.1 x.2) (w001992 y.1 y.2)).1 h7)
    calc ∑ p ∈ w534748, Real.log p = ∑ x ∈ w534748.attach, Real.log (x.1 : ℝ) :=
          (Finset.sum_attach w534748 (fun p => Real.log (p : ℝ))).symm
      _ ≤ ∑ x ∈ w534748.attach, Real.log (Ideal.absNorm (v0 x.1 x.2).asIdeal : ℝ) := by
          apply Finset.sum_le_sum
          intro x _
          apply Real.log_le_log
          · exact_mod_cast (w001992 x.1 x.2).pos
          · exact ((w914168 (w646443 W) (v0 x.1 x.2)).2.2.2.2.1 x.1 (w001992 x.1 x.2) (w800833 x.1 x.2)).1
      _ = ∑ v ∈ w534748.attach.image (fun x => v0 x.1 x.2), Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
          (Finset.sum_image (f := fun v : HeightOneSpectrum (𝓞 (w646443 W)) => Real.log (Ideal.absNorm v.asIdeal : ℝ)) hinj).symm
      _ ≤ ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro v w573381
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 w573381
            exact w471290 x.1 x.2
          · intro v _ _
            apply Real.log_nonneg
            exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le
  have w810668 := h (((P.filter (fun p => ¬ p ≤ M)).filter (fun p => ¬ p ∣ 6 * N)).filter (fun p => ¬ w757149 p)) (by
    intro p hp
    obtain ⟨hp1, hnb⟩ := Finset.mem_filter.1 hp
    obtain ⟨hp2, w727210⟩ := Finset.mem_filter.1 hp1
    obtain ⟨hp3, w715728⟩ := Finset.mem_filter.1 hp2
    refine ⟨hPp p hp3, by omega, w727210, Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors hp3), ?_⟩
    intro v w573381
    by_contra hcon
    exact hnb ⟨v, w573381, hcon⟩)
  have hSig : ∑ p ∈ P, Real.log p ≤ 2 * (M : ℝ) + Real.log (6 * N) +
      (Module.finrank ℚ (w646443 W) : ℝ) * w475315 (w646443 W) fr.w467429 +
      (Module.finrank ℚ (w646443 W) : ℝ) ^ 3 * ((10 * fr.H + 50 * Real.log (6 * N)) / w496529 + (M : ℝ)) := by
    rw [w956764] at w462446
    linarith
  have w163222 : 0 ≤ ∑ p ∈ P, Real.log p :=
    Finset.sum_nonneg (fun p hp => Real.log_nonneg (by exact_mod_cast (hPp p hp).one_le))
  have w160907 : (1 : ℝ) ≤ (Module.finrank ℚ (w064696 fr.w467429) : ℝ) := by exact_mod_cast w143865
  have w059541 : (Module.finrank ℚ (w064696 fr.w467429) : ℝ) ≤ (Module.finrank ℚ (w646443 W) : ℝ) := by exact_mod_cast w614734
  have hrd : w280798 (w064696 fr.w467429) ≤ (Module.finrank ℚ (w064696 fr.w467429) : ℝ) * ∑ p ∈ P, Real.log p := by
    unfold w280798
    have hpos : (0 : ℝ) < (Module.finrank ℚ (w064696 fr.w467429) : ℝ) := by linarith
    rw [div_le_iff₀ hpos]
    have e : (Module.finrank ℚ (w064696 fr.w467429) : ℝ) ^ 2 * (∑ p ∈ P, Real.log p) =
        (Module.finrank ℚ (w064696 fr.w467429) : ℝ) * (∑ p ∈ P, Real.log p) * (Module.finrank ℚ (w064696 fr.w467429) : ℝ) := by ring
    linarith
  calc w280798 (w064696 fr.w467429) ≤ (Module.finrank ℚ (w064696 fr.w467429) : ℝ) * ∑ p ∈ P, Real.log p := hrd
    _ ≤ (Module.finrank ℚ (w646443 W) : ℝ) * ∑ p ∈ P, Real.log p := mul_le_mul_of_nonneg_right w059541 w163222
    _ ≤ _ := mul_le_mul_of_nonneg_left hSig w579870.le



end w733392.F.w423566

namespace w733392.F

theorem w468979 : w049841 := w423566.w096271

end w733392.F
